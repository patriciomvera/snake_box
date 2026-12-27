import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s24620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314860) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 8265105201110486532124) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956933029675162) (lf 134148203773960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980484317)) (node (node (lf 3020136461) (lf 1117005970372755534) (lf 3020136461) (lf 3020136461)) (node (lf 133603213631667) (lf 1116992771199516716) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876163) (lf 8707854071681992327180) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 954846693886673028) (lf 954842291477250064) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6778691653) (lf 9298239993616737894484) (lf 6778691653) (lf 6778691653)) (node (lf 1135039063399416036) (lf 801730898323456036) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145)) (node (node (lf 188431) (lf 7600842268271616311320) (lf 188431) (lf 188431)) (node (lf 8929188018558074372242) (lf 129749620613188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 97863514751026) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878287699444989976))) (node (node (node (lf 1335443) (lf 136350381572140) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 6862972514117985091624) (lf 1400875) (lf 1400875)) (node (lf 53332555767837) (lf 666609717644263436) (lf 53332555767837) (lf 53332555767837)) (lf 2056439)) (node (node (lf 9731956871) (lf 1080983770423492698) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1117010363385823276) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 81368424251412) (lf 7047258149) (lf 7047258149)) (lf 3326265)) (node (node (lf 7896026202252887867526) (lf 7822257235954015617040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1053955576127045770) (lf 120952655151112) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 9003074047650059616292) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 2214797329) (lf 8855364980474223640600) (lf 2214797329) (lf 2214797329)) (node (lf 14832804051) (lf 120953259155548) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 990907372917112900) (lf 16577781943) (lf 16577781943)) (lf 1080971123154092056))) (node (node (node (lf 11074183301) (lf 878304194132918326) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 7896161319033439420456) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709890928797) (lf 765688907030675468) (lf 123709890928797) (lf 123709890928797)) (lf 17249018097)) (node (node (lf 10035244966473436872712) (lf 6420151563962208682000) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 991273) (lf 8265096203806836424750) (lf 991273) (lf 991273)) (node (lf 66528037642343) (lf 1062930883168206868) (lf 66528037642343) (lf 66528037642343)) (lf 3293511)) (node (node (lf 12550643867) (lf 6198808653873847435288) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 738671709124853780) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 1062942977796128810) (lf 16175194349) (lf 16175194349)) (lf 3473791)) (node (node (lf 1368227) (lf 6420223628153316507676) (lf 1368227) (lf 1368227)) (node (lf 1761493) (lf 738671705165299720) (lf 1761493) (lf 1761493)) (node (lf 8255135803) (lf 9003002010946742485066) (lf 8255135803) (lf 8255135803)) (lf 963877533110681628))) (node (node (node (lf 9597722763) (lf 981886984287633466) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 9298275998224501112872) (lf 130853629116558) (lf 130853629116558)) (node (lf 1827023) (lf 9002812825677532119052) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 14161436819) (lf 8855139796094808195088) (lf 14161436819) (lf 14161436819)) (node (lf 2072763) (lf 8265123229802647207990) (lf 2072763) (lf 2072763)) (node (lf 16846250187) (lf 9003074038853966594068) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 88521223348365) (lf 8855193843688383250456) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728595) (lf 1098968476817285156) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 115454224416816) (lf 68727597867093) (lf 68727597867093)) (lf 878304191582781456)) (node (node (lf 100617059377319) (lf 981870486713892892) (lf 100617059377319) (lf 100617059377319)) (node (lf 51133398278219) (lf 91264028819464) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025499227553884) (lf 878301994170105896)))) (node (node (node (node (lf 1106053) (lf 113260637044780) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 9150666010240467468316) (lf 2751766537) (lf 2751766537)) (node (lf 53332555817045) (lf 129749620686856) (lf 53332555817045) (lf 53332555817045)) (lf 1056863)) (node (node (lf 702640716170477700) (lf 981901280086278228) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 963883575726948396) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892547) (lf 6272631656766815633428) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 3691192343) (lf 1116971880478507024) (lf 3691192343) (lf 3691192343)) (node (lf 12027664488512300269574) (lf 9298167937122211463254) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 945846087204765732) (lf 138554371817700) (lf 138554371817700)) (lf 3195235)) (node (node (lf 1319063) (lf 9150368770466037219352) (lf 1319063) (lf 1319063)) (node (lf 51132995625029) (lf 120952655151174) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 9002956961756329164850) (lf 8121147495) (lf 8121147495)) (lf 83567380365336))) (node (node (node (lf 872488965) (lf 819750800632234030) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 9150368779262130241576) (lf 102816082649227) (lf 102816082649227)) (node (lf 8389369941) (lf 738667307924226060) (lf 8389369941) (lf 8389369941)) (lf 1153058960071049438)) (node (node (lf 13892706443) (lf 1080987066810892384) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1080987063388209196) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 1062930883168043028) (lf 7852564549) (lf 7852564549)) (lf 3522875)) (node (node (lf 10268893333) (lf 7896161305839299887120) (lf 10268893333) (lf 10268893333)) (node (lf 5033730061) (lf 666609717040283660) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 1062940778772693030) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 10805813393) (lf 8855392002071987912728) (lf 10805813393) (lf 10805813393)) (node (lf 121510330785941) (lf 1099008059235991647) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147497) (lf 1098999263142838340) (lf 8121147497) (lf 8121147497)) (lf 878294296783290396))) (node (node (node (lf 11208351879) (lf 981891933365026870) (lf 11208351879) (lf 11208351879)) (node (lf 11068532859376786292748) (lf 9298113868637915480104) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008927827197329564) (lf 9002776796880513089548) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2105569)) (node (node (lf 87970662170764) (lf 7822104113566684741648) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 13282196222757368004648) (lf 7748542319452104507412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359055)) (node (node (lf 14698373275) (lf 7822122132363240767512) (lf 14698373275) (lf 14698373275)) (node (lf 13893197967) (lf 81370236370964) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 1062942977796407338) (lf 7718199347) (lf 7718199347)) (lf 117660831105059)) (node (node (lf 3020234789) (lf 7895963154052764991516) (lf 3020234789) (lf 3020234789)) (node (lf 15101255833) (lf 990873288056143880) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 8707854110164899299410) (lf 16980598971) (lf 16980598971)) (lf 1008913529384468508))) (node (node (node (lf 11476787339) (lf 1080966176089964602) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 954858784151683116) (lf 62125695688749) (lf 62125695688749)) (node (lf 12987084341976450695200) (lf 1062926485121695756) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 46731190542357) (lf 6715371526736136437776) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 9150666026733141884986) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 765702101170208804) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 121506840682637) (lf 819738698689380376) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033483997203) (lf 115455096930352) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389566549) (lf 990902974870536240) (lf 8389566549) (lf 8389566549)) (lf 963877532305375248)) (node (node (lf 127005875364007) (lf 1134992876326191132) (lf 127005875364007) (lf 127005875364007)) (node (lf 104575551798932480008470554) (lf 4563795976) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139105067245789) (lf 927848736896958504)))) (node (node (node (node (lf 1597573) (lf 117660831105068) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 927833887449907240) (lf 7046832169) (lf 7046832169)) (node (lf 6241869909) (lf 6124985642184786214924) (lf 6241869909) (lf 6241869909)) (lf 1007679)) (node (node (lf 85771571798148) (lf 1135023667417153620) (lf 85771571798148) (lf 85771571798148)) (node (lf 958515) (lf 963886874261880876) (lf 958515) (lf 958515)) (node (lf 1925283) (lf 7748371182666264117268) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 10268893331) (lf 7822203192758487072784) (lf 10268893331) (lf 10268893331)) (node (lf 6107553867) (lf 9298240000213807661152) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 1098968476817063972) (lf 7584211047) (lf 7584211047)) (lf 3211625)) (node (node (lf 1269903) (lf 8855256894083166552088) (lf 1269903) (lf 1269903)) (node (lf 46734814781461) (lf 945866978798223434) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1098976173398753330) (lf 7986667575) (lf 7986667575)) (lf 878297595049787416))) (node (node (node (lf 1409392645) (lf 954870335063883822) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 9150404808059149271080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 105181121531399715726983196) (lf 738667311682322444) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658067553)) (node (node (lf 7600842263877932630150) (lf 1135030264486920288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252212498582) (lf 1135039055815114796) (lf 135252212498582) (lf 135252212498582)) (node (lf 16443547813) (lf 7748434233061047418900) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 1946378259) (lf 9298113855443775946768) (lf 1946378259) (lf 1946378259)) (node (lf 7315628101) (lf 76972189843468) (lf 7315628101) (lf 7315628101)) (node (lf 62129856913457) (lf 9003074048749571244070) (lf 62129856913457) (lf 62129856913457)) (lf 3391869)) (node (node (lf 1319057) (lf 8855419023669752184856) (lf 1319057) (lf 1319057)) (node (lf 16443416725) (lf 765688905285599240) (lf 16443416725) (lf 16443416725)) (node (lf 17249018101) (lf 111057654333510) (lf 17249018101) (lf 17249018101)) (lf 107212853051420))) (node (node (node (lf 9739988966106397196292) (lf 1080971125167358006) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122137102) (lf 8855419032465845207080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1135030266232471708) (lf 909804095509233676) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3285391)) (node (node (lf 10134659219) (lf 9150269686876188377104) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 9150666020136072118318) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315742763) (lf 9002920916466635718676) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 10478164982626875818004) (lf 9150287705672744402968) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695889) (lf 81370840555540) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1098976173398310960) (lf 16443662515) (lf 16443662515)) (lf 878287698908119056)) (node (node (lf 125355601207458) (lf 9150341751067296202780) (lf 125355601207458) (lf 125355601207458)) (node (lf 1843413) (lf 747687700647411720) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 1099008059235991656) (lf 16846250171) (lf 16846250171)) (lf 1134996726765027356))) (node (node (node (lf 13624500363) (lf 1135014320964337722) (lf 13624500363) (lf 13624500363)) (node (lf 26941055115281) (lf 1116988373152940076) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843361) (lf 7748542315054057996300) (lf 1843361) (lf 1843361)) (lf 3375389)) (node (node (lf 86321931657363) (lf 8264898028930557345808) (lf 86321931657363) (lf 86321931657363)) (node (lf 2097312) (lf 8265123242996786741326) (lf 2097312) (lf 2097312)) (node (lf 7584194661) (lf 9002776810074652622884) (lf 7584194661) (lf 7584194661)) (lf 3490139)) (node (node (lf 14832345229) (lf 963853888912719896) (lf 14832345229) (lf 14832345229)) (node (lf 102158438020455122562727954) (lf 97862910771250) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 990907372917112880) (lf 139104933028069) (lf 139104933028069)) (lf 1008913528579162128)) (node (node (lf 8486322021408760414342) (lf 9150368772665060474908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 138003542139091) (lf 134148203610120) (lf 138003542139091) (lf 138003542139091)) (lf 141304224719069) (lf 1008898686447255592)))) (node (node (node (node (lf 1597575) (lf 123158389325868) (lf 1597575) (lf 1597575)) (node (lf 11342758052) (lf 1008898681950535720) (lf 11342758052) (lf 11342758052)) (node (lf 6241869853) (lf 666609715362562060) (lf 6241869853) (lf 6241869853)) (lf 2105595)) (node (node (lf 3154255887) (lf 1117010368419266646) (lf 3154255887) (lf 3154255887)) (node (lf 303125) (lf 1117009263874179116) (lf 303125) (lf 303125)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069)) (lf 3506479)) (node (node (lf 14429642899) (lf 9297942718657935556624) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 90166329114632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 8117513238520078680100) (lf 16175194347) (lf 16175194347)) (lf 3408241)) (node (node (lf 1318945) (lf 8855274908481676066840) (lf 1318945) (lf 1318945)) (node (lf 64327672045589) (lf 990907373118521426) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 990902974870536260) (lf 16712130743) (lf 16712130743)) (lf 981891931351760920))) (node (node (node (lf 4630683653) (lf 1080971124630487086) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 9150422822457658785832) (lf 59926672416811) (lf 59926672416811)) (node (lf 139103053766869) (lf 747674510937079820) (lf 139103053766869) (lf 139103053766869)) (lf 17249050873)) (node (node (lf 26939175837705) (lf 1135043458626453624) (lf 26939175837705) (lf 26939175837705)) (node (lf 991287) (lf 7822257252446690033710) (lf 991287) (lf 991287)) (node (lf 7986798663) (lf 909808493555908628) (lf 7986798663) (lf 7986798663)) (lf 3162439)) (node (node (lf 3959644179) (lf 9298167898639304491024) (lf 3959644179) (lf 3959644179)) (node (lf 1495245658788495372) (lf 990868890211549196) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 13577312605488510992432) (lf 93465468076074) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325)) (node (node (lf 319523) (lf 9150666008041444212760) (lf 319523) (lf 319523)) (node (lf 12618104422856248573974) (lf 990868890009567240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 8707809069770579001418) (lf 8389615723) (lf 8389615723)) (lf 878304192388087836))) (node (node (node (lf 9740061028098951421956) (lf 927848738104918074) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403384971407) (lf 9150593959243499175976) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 1062926485121531916) (lf 778319) (lf 778319)) (lf 3482023)) (node (node (lf 12013723795) (lf 6420169578360718196752) (lf 12013723795) (lf 12013723795)) (node (lf 12550758555) (lf 8265069186607118663734) (lf 12550758555) (lf 12550758555)) (node (lf 15906726091) (lf 8707854076080038838292) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 86322065875085) (lf 6715371531134182948888) (lf 86322065875085) (lf 86322065875085)) (node (lf 1843345) (lf 945846088077295652) (lf 1843345) (lf 1843345)) (node (lf 16846315699) (lf 120952453627952) (lf 16846315699) (lf 16846315699)) (lf 107212047745040)) (node (node (lf 1368103) (lf 837755296490553372) (lf 1368103) (lf 1368103)) (node (lf 2040033) (lf 90164517175304) (lf 2040033) (lf 2040033)) (lf 68727329366109) (lf 92363473387560))) (node (node (node (lf 24740957921293) (lf 1008919577168183374) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795126824) (lf 963870381587218476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 106994141370981130044981282) (lf 9002920912068589207564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 117108525670533) (lf 783705503087034384) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 8855446078252865290324) (lf 614467) (lf 614467)) (node (lf 68726792429613) (lf 90166933192740) (lf 68726792429613) (lf 68726792429613)) (lf 3375457)) (node (node (lf 270351) (lf 1116976278525018136) (lf 270351) (lf 270351)) (node (lf 120410819158163) (lf 111057050353732) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 1098999263142838320) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1134996725959720976)) (node (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 138003407855819) (lf 111055641018376) (lf 138003407855819) (lf 138003407855819)) (lf 17249050845) (lf 1134999476013858856))))) (node (node (node (node (node (lf 155653) (lf 107214597963820) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 8265123215508996046876) (lf 3288670245) (lf 3288670245)) (node (lf 9224371956933029609626) (lf 111057654333448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345131228)) (node (node (lf 86321394720907) (lf 1135020366734786638) (lf 86321394720907) (lf 86321394720907)) (node (lf 837769598262853778) (lf 1135007169977434156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876131) (lf 1062926485121990668) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 954848892909928580) (lf 981863889644126224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5704818693) (lf 9298276022413756923988) (lf 5704818693) (lf 5704818693)) (node (lf 1135039063399416036) (lf 801730900605157412) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795)) (node (node (lf 778255) (lf 7822203197156533583896) (lf 778255) (lf 778255)) (node (lf 8929206032956583854226) (lf 134148203995204) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 1098976173398458418) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 756694357796782104))) (node (node (node (lf 1597587) (lf 136352529055788) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 7822203205952626606120) (lf 32438747504683) (lf 32438747504683)) (node (lf 8389402717) (lf 8707529812508821061644) (lf 8389402717) (lf 8389402717)) (lf 2056431)) (node (node (lf 11745239183) (lf 1117012567442522202) (lf 11745239183) (lf 11745239183)) (node (lf 3691405351) (lf 1008926169741606956) (lf 3691405351) (lf 3691405351)) (node (lf 7852630117) (lf 945837291111579668) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 1253401) (lf 9150422809263519252496) (lf 1253401) (lf 1253401)) (node (lf 1053962173196812426) (lf 6980100104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 765703199339659302) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 6509830169) (lf 9150512885654113337368) (lf 6509830169) (lf 6509830169)) (node (lf 16443416787) (lf 1062970465587028060) (lf 16443416787) (lf 16443416787)) (node (lf 16577650871) (lf 1098993765584617540) (lf 16577650871) (lf 16577650871)) (lf 1116999920173121560))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 8265096200508301541416) (lf 59926672416805) (lf 59926672416805)) (node (lf 139103322218653) (lf 7453250294686092181516) (lf 139103322218653) (lf 139103322218653)) (lf 2105593)) (node (node (lf 10035244966473436856328) (lf 6715299469142098378768) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 991257) (lf 8855392014166615818286) (lf 991257) (lf 991257)) (node (lf 66528037642341) (lf 1098959680724041748) (lf 66528037642341) (lf 66528037642341)) (lf 3342663)) (node (node (lf 14698127515) (lf 702645107706527768) (lf 14698127515) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 81370236190740) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 8707773023381373927466) (lf 17248952557) (lf 17248952557)) (lf 3506559)) (node (node (lf 1400995) (lf 6715371533333206204444) (lf 1400995) (lf 1400995)) (node (lf 16711868629) (lf 81367081844744) (lf 16711868629) (lf 16711868629)) (node (lf 16980599027) (lf 1062960569982451786) (lf 16980599027) (lf 16980599027)) (lf 981874339434151964))) (node (node (node (lf 10403029131) (lf 981891933633462330) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 819750793317302316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843297) (lf 909804095509397516) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 1220629) (lf 9150287701274697891856) (lf 1220629) (lf 1220629)) (node (lf 16980074653) (lf 9150666024534118629430) (lf 16980074653) (lf 16980074653)) (node (lf 16846250155) (lf 6567788577942053109796) (lf 16846250155) (lf 16846250155)) (lf 3408215)) (node (node (lf 10805813397) (lf 9150341748868272947224) (lf 10805813397) (lf 10805813397)) (node (lf 50033618231379) (lf 93464864260138) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599349) (lf 120952453644336) (lf 8389599349) (lf 8389599349)) (lf 927831143100301328)) (node (node (lf 127005338443943) (lf 1008892084880769052) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033349713947) (lf 91266444738568) (lf 50033349713947) (lf 50033349713947)) (lf 14020088513050675347548) (lf 837761900606865448)))) (node (node (node (node (lf 1138821) (lf 113262784528428) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 783718697226567720) (lf 7046766629) (lf 7046766629)) (node (lf 6510321755) (lf 134148204068872) (lf 6510321755) (lf 6510321755)) (lf 1007735)) (node (node (lf 79174300680324) (lf 1008922877850550356) (lf 79174300680324) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 981897974504865836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 738671705970737172) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 5838675991) (lf 1134986279256424464) (lf 5838675991) (lf 5838675991)) (node (lf 12027736546106338197510) (lf 8855446081551400173658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 990882084149559332) (lf 138554573168868) (lf 138554573168868)) (lf 3228003)) (node (node (lf 1319055) (lf 9297942723055982067736) (lf 1319055) (lf 1319055)) (node (lf 64327672045651) (lf 6980100166) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 8707854092572713254962) (lf 8121147479) (lf 8121147479)) (lf 107212584615960))) (node (node (node (lf 1409359877) (lf 878301994572759086) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 9297942731852075089960) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820701) (lf 6567779557548658819084) (lf 6241820701) (lf 6241820701)) (lf 2105473)) (node (node (lf 11745222791) (lf 1080987068958376032) (lf 11745222791) (lf 11745222791)) (node (lf 100617260679318) (lf 1117015860944044076) (lf 100617260679318) (lf 100617260679318)) (node (lf 6778560549) (lf 1098959680723877908) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 10805780629) (lf 8265096187314162008080) (lf 10805780629) (lf 10805780629)) (node (lf 7315628107) (lf 738667311078342668) (lf 7315628107) (lf 7315628107)) (node (lf 8855513644349823500462) (lf 91266444984358) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)) (node (node (lf 1319069) (lf 9150539907251877609496) (lf 1319069) (lf 1319069)) (node (lf 134704470319253) (lf 666609712007053320) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131113) (lf 129749620686916) (lf 8121131113) (lf 8121131113)) (lf 85764860043292))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 9298167940976811344028) (lf 801717702841729036) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3162371)) (node (node (lf 1204243) (lf 8043465042451602014224) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 9150566940944269787182) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13282196226605860044840) (lf 8117477200926966628372) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408207)) (node (node (lf 1286173) (lf 8043483061248158040088) (lf 1286173) (lf 1286173)) (node (lf 1071978770998050958) (lf 909808494965243924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 9003074050948594499626) (lf 16577896691) (lf 16577896691)) (lf 734170311808974864)) (node (node (lf 88255274378863047984037892) (lf 8043537106642709839900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2040023) (lf 81370839941128) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 9003002015344788996178) (lf 16846315739) (lf 16846315739)) (lf 1080953531236483100))) (node (node (node (lf 13624270987) (lf 1080971125435793466) (lf 13624270987) (lf 13624270987)) (node (lf 26941189333009) (lf 981880382318559276) (lf 26941189333009) (lf 26941189333009)) (node (lf 12987084341976450695200) (lf 1098955282677530636) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065)) (node (node (lf 5704458261) (lf 6862945479326081286160) (lf 5704458261) (lf 5704458261)) (node (lf 516151) (lf 8265096221399022469198) (lf 516151) (lf 516151)) (node (lf 7584194667) (lf 8117333094534983532580) (lf 7584194667) (lf 7584194667)) (lf 3391835)) (node (node (lf 10537312397) (lf 837753097467297816) (lf 10537312397) (lf 10537312397)) (node (lf 63228026183699) (lf 120952655151152) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 111057654333488) (lf 139104933028083) (lf 139104933028083)) (lf 981874338628845584)) (node (node (lf 6715398561535624495238) (lf 7822203199355556839452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 104576584825608357357961242) (lf 120952453464072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599029) (lf 954855490918711336)))) (node (node (node (node (lf 1138823) (lf 119857706909740) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 954855485616783400) (lf 57727649128457) (lf 57727649128457)) (node (lf 68725718605909) (lf 6272559594774731063308) (lf 68725718605909) (lf 68725718605909)) (lf 974959)) (node (node (lf 1171471) (lf 981902379597906006) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 981901273039798316) (lf 3422855189) (lf 3422855189)) (node (lf 1990851) (lf 8117306064141126238228) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 10268893319) (lf 8264925050528321617936) (lf 10268893319) (lf 10268893319)) (node (lf 5302214667) (lf 9298276037806919712880) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 1098968476817080356) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 1826971) (lf 9150404799263056248856) (lf 1826971) (lf 1826971)) (node (lf 64327135158293) (lf 990902975072010314) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 9003074055346641010738) (lf 16712130803) (lf 16712130803)) (lf 927848735823216664))) (node (node (node (lf 2483134469) (lf 963877534318641198) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 9297978760649094119464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709890978005) (lf 8707601870102859120652) (lf 123709890978005) (lf 123709890978005)) (lf 8658034801)) (node (node (lf 1187857) (lf 1117024662070427760) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 1135043453861691436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134156258156708) (lf 801722104512135188) (lf 134156258156708) (lf 134156258156708)) (lf 3260741)) (node (node (lf 1946378251) (lf 8265105194513416765456) (lf 1946378251) (lf 1946378251)) (node (lf 6241689613) (lf 76972189859852) (lf 6241689613) (lf 6241689613)) (node (lf 62129722695729) (lf 801734195516145706) (lf 62129722695729) (lf 62129722695729)) (lf 3416479)) (node (node (lf 15100813457) (lf 9150566928849641881624) (lf 15100813457) (lf 15100813457)) (node (lf 134705007206549) (lf 76969035268104) (lf 134705007206549) (lf 134705007206549)) (node (lf 140754200477940) (lf 1098999263142838342) (lf 140754200477940) (lf 140754200477940)) (lf 878297595318222876))) (node (node (node (lf 9740061023700435124228) (lf 1116999922186387510) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91277957943849737030778894) (lf 9150566937645734903848) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794719) (lf 945832893065068556) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 10403094675) (lf 9297843639466133225488) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 9298239972726016966702) (lf 12550824107) (lf 12550824107)) (node (lf 7181262891) (lf 8117513229723985657876) (lf 7181262891) (lf 7181262891)) (lf 3539279)) (node (node (lf 10478164982626875817996) (lf 9297861658262689251352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16175079631) (lf 1062930883168428052) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 4698177584) (lf 16577880275) (lf 16577880275)) (lf 756694357259911184)) (node (node (lf 1026913085091496068) (lf 9297915703657241051164) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16711950549) (lf 765702099425329160) (lf 16711950549) (lf 16711950549)) (lf 16846119099) (lf 1135014318951071772))) (node (node (node (lf 1155085) (lf 954876383787122766) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1135002771930857516) (lf 62125695672361) (lf 62125695672361)) (node (lf 843877) (lf 8117477196528920117260) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 117108525670547) (lf 8855193839290336739344) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 9150593980134220103758) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 801730896981262372) (lf 8389533805) (lf 8389533805)) (lf 3178845)) (node (node (lf 8117288054694580748428) (lf 981868287690637336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102158438020456222074355730) (lf 990889780932476978) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 1098993765584617520) (lf 139104933028053) (lf 139104933028053)) (lf 1080953530431176720)) (node (node (lf 8486322024707295297670) (lf 7822239228152575868956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733439131) (lf 97861098684424) (lf 121510733439131) (lf 121510733439131)) (lf 17249050869) (lf 1080956280485314600)))) (node (node (node (node (lf 1204363) (lf 131952334995500) (lf 1204363) (lf 1204363)) (node (lf 11342758052) (lf 1080956277062205480) (lf 11342758052) (lf 11342758052)) (node (lf 68725718605853) (lf 7453151215494289850380) (lf 68725718605853) (lf 68725718605853)) (lf 2105591)) (node (node (lf 5301739535) (lf 1135024766928781398) (lf 5301739535) (lf 5301739535)) (node (lf 958501) (lf 1135023662652096556) (lf 958501) (lf 958501)) (node (lf 7315726437) (lf 765693303735009300) (lf 7315726437) (lf 7315726437)) (lf 3178801)) (node (node (lf 12282159239) (lf 7822239221555506102288) (lf 12282159239) (lf 12282159239)) (node (lf 129207314800843) (lf 6375899144) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 8707854084876131860516) (lf 16175194343) (lf 16175194343)) (lf 3441009)) (node (node (lf 2214830105) (lf 9150422813661565763608) (lf 2214830105) (lf 2214830105)) (node (lf 64327135043605) (lf 115455701016658) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 111057654333508) (lf 16577880279) (lf 16577880279)) (lf 1008895936929988632))) (node (node (node (lf 4630814725) (lf 1116988376039227438) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7822347321140702724136) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733455517) (lf 8707610877302113878028) (lf 121510733455517) (lf 121510733455517)) (lf 17249050865)) (node (node (lf 10035172900632860393480) (lf 5756068777307456864272) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3691323417) (lf 9150422825756193669166) (lf 3691323417) (lf 3691323417)) (node (lf 6912794663) (lf 945837291111743508) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 6107389979) (lf 9150666003643397701648) (lf 6107389979) (lf 6107389979)) (node (lf 1495254454881517580) (lf 76972794044428) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 13577380161132323242032) (lf 1062942977795948586) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3359103)) (node (node (lf 352291) (lf 9298239960631389061144) (lf 352291) (lf 352291)) (node (lf 16577650899) (lf 76972793364488) (lf 16577650899) (lf 16577650899)) (node (lf 8389615707) (lf 9002956974950468698186) (lf 8389615707) (lf 8389615707)) (lf 927831143905607708))) (node (node (node (lf 2885787659) (lf 954865386523361338) (lf 2885787659) (lf 2885787659)) (node (lf 96218677297294) (lf 9298167911833444024360) (lf 96218677297294) (lf 96218677297294)) (node (lf 1843423) (lf 1098955282677366796) (lf 1843423) (lf 1843423)) (lf 3383707)) (node (node (lf 14161207443) (lf 6715317483540607893520) (lf 14161207443) (lf 14161207443)) (node (lf 16845856939) (lf 7896161326730020814902) (lf 16845856939) (lf 16845856939)) (node (lf 15906726059) (lf 9003001981259928535060) (lf 15906726059) (lf 15906726059)) (lf 3277139)) (node (node (lf 10537361557) (lf 6862945483724127797272) (lf 10537361557) (lf 10537361557)) (node (lf 1974417) (lf 990882084351082532) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 6979878960) (lf 16309182643) (lf 16309182643)) (lf 878297594512916496)) (node (node (lf 30239724216359) (lf 927827290380140572) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843353) (lf 90166933094408) (lf 1843353) (lf 1843353)) (lf 114852675792889672658419804) (lf 107213658357800))) (node (node (node (lf 1946296333) (lf 1008919579315667022) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 981884780365135916) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 8117513225325939146764) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 702645114753925252) (lf 819734300642869264) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 1062939679261065252) (lf 8389500973) (lf 8389500973)) (lf 3408225)) (node (node (lf 778273) (lf 1134990677302935576) (lf 778273) (lf 778273)) (node (lf 133605361377491) (lf 115455096930372) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 129749620686896) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135014318145765392)) (node (node (lf 57727649128487) (lf 8855392004271011168284) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410684874907) (lf 120952453627912) (lf 120410684874907) (lf 120410684874907)) (lf 139104664527069) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155655) (lf 102265520603180) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 9150593952646429409308) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224371956382669815962) (lf 1062960569982205960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056891)) (node (node (lf 86321394720901) (lf 1135020368882270286) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 1080966172666970156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925351) (lf 1098955282677825548) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 954848893111279748) (lf 1008885487811002384) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11953940565910645915652) (lf 8265123247394833252438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957302051044) (lf 9002812838871671652388) (lf 131957302051044) (lf 131957302051044)) (lf 3539297)) (node (node (lf 86441664369572614215221262) (lf 8264925054926368129048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206034056095482002) (lf 111057050353734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1098976173398474802) (lf 2023543) (lf 2023543)) (lf 83565836787736))) (node (node (node (lf 7158066364012550996100) (lf 138549404860460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8264925063722461151272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510321693) (lf 9002677717688710758412) (lf 6510321693) (lf 6510321693)) (lf 2023663)) (node (node (lf 13892722831) (lf 1135026963804553306) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730988573316399126) (lf 1080983764853276716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7315693637) (lf 990873288056373268) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 1677893641) (lf 8265069165716397735952) (lf 1677893641) (lf 1677893641)) (node (lf 6241738821) (lf 129749620613128) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 8707628905994274553894) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 6509830161) (lf 8043735262827291246616) (lf 6509830161) (lf 6509830161)) (node (lf 14295916693) (lf 1098999263142862940) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 120953259130948) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014318682636312))) (node (node (node (lf 4764803079) (lf 954870335600754742) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 8855392010868080934952) (lf 59926672416781) (lf 59926672416781)) (node (lf 139103053717661) (lf 765688909446594572) (lf 139103053717661) (lf 139103053717661)) (lf 17248952545)) (node (node (lf 9731956877) (lf 6862873421732043227152) (lf 9731956877) (lf 9731956877)) (node (lf 8120508441) (lf 9150539919346505515054) (lf 8120508441) (lf 8120508441)) (node (lf 66528037642281) (lf 1062930883168223252) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 14698111123) (lf 6420169582758764707864) (lf 14698111123) (lf 14698111123)) (node (lf 12322920488879339913230) (lf 801722103908155412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 8707854088174666743850) (lf 140753663541484) (lf 140753663541484)) (lf 89619861889040)) (node (node (lf 1466531) (lf 7600815248872875294748) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 801722100888010760) (lf 14430150809) (lf 14430150809)) (node (lf 16980599019) (lf 1098989367538286666) (lf 16980599019) (lf 16980599019)) (lf 981891931620196380))) (node (node (node (lf 11476770955) (lf 1008908582051905594) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 837765192095219756) (lf 26941189365801) (lf 26941189365801)) (node (lf 1585337444088922204) (lf 990868890010025996) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375377)) (node (node (lf 1946329107) (lf 756683905188560912) (lf 1946329107) (lf 1946329107)) (node (lf 2072733) (lf 8265096210403906191418) (lf 2072733) (lf 2072733)) (node (lf 15772246187) (lf 747687705076613156) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 121506840682645) (lf 9297915701458217795608) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834460741651) (lf 6375899184) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121131093) (lf 129749620408368) (lf 8121131093) (lf 8121131093)) (lf 927848735286345744)) (node (node (lf 127005875314855) (lf 1080949679992438812) (lf 127005875314855) (lf 127005875314855)) (node (lf 67626072629275) (lf 1062940778772611080) (lf 67626072629275) (lf 67626072629275)) (lf 14020102025498824900700) (lf 878304193193394216)))) (node (node (node (node (lf 1204357) (lf 116559171977260) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 819747494782402600) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725987057755) (lf 1099008059235991560) (lf 68725987057755) (lf 68725987057755)) (lf 1007727)) (node (node (lf 85771571798154) (lf 1080980471888609364) (lf 85771571798154) (lf 85771571798154)) (node (lf 417829) (lf 1008919572671741996) (lf 417829) (lf 417829)) (node (lf 1990891) (lf 738671707312914452) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 3691175955) (lf 6715398548333900709904) (lf 3691175955) (lf 3691175955)) (node (lf 12027736550504384708614) (lf 9150593986731289870426) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 90166933356580) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 1826977) (lf 6863008534118911098904) (lf 1826977) (lf 1826977)) (node (lf 51132995624981) (lf 129749620613190) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 9003001997752602951730) (lf 8121147447) (lf 8121147447)) (lf 783709901133471768))) (node (node (node (lf 2483101701) (lf 878304193596047406) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 8264961092519480180776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718556701) (lf 738667309266403340) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 13892706439) (lf 1117015865977405536) (lf 13892706439) (lf 13892706439)) (node (lf 135252212596902) (lf 1135030259721961516) (lf 135252212596902) (lf 135252212596902)) (node (lf 16443613413) (lf 801722102096216084) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 87971199107220) (lf 8855391997673941401616) (lf 87971199107220) (lf 87971199107220)) (node (lf 6241738765) (lf 76972189679628) (lf 6241738765) (lf 6241738765)) (node (lf 1974385) (lf 9003001991155533185062) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 10805780625) (lf 9298113859841822457880) (lf 10805780625) (lf 10805780625)) (node (lf 16443482325) (lf 738667307118723080) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515496) (lf 134148204068932) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 89620667007004))) (node (node (node (lf 13745036271621) (lf 1008913531129298998) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941189349415) (lf 8855401018067335692328) (lf 26941189349415) (lf 26941189349415)) (node (lf 1135030266232520860) (lf 76970377740300) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3187075)) (node (node (lf 5570207763) (lf 8264825971336519286800) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909034) (lf 8855446057362144362542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282196226605860028456) (lf 909808495569223700) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440975)) (node (node (lf 10477894764999764770828) (lf 8264843990133075312664) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1843407) (lf 945837291984273428) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 97861098684464) (lf 16846332147) (lf 16846332147)) (lf 878285499884830736)) (node (node (lf 125905424130181) (lf 8264898035527627112476) (lf 125905424130181) (lf 125905424130181)) (node (lf 1761433) (lf 1062930883167813640) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 1062970465587101788) (lf 16846315707) (lf 16846315707)) (lf 1080971123422527516))) (node (node (node (lf 11476885643) (lf 1116999922454822970) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1008901980485435436) (lf 62125695688745) (lf 62125695688745)) (node (lf 1585337444088922144) (lf 990868890010042380) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522833)) (node (node (lf 1946329093) (lf 7600815242275805528080) (lf 1946329093) (lf 1946329093)) (node (lf 516143) (lf 8043744299713359953998) (lf 516143) (lf 516143)) (node (lf 8389501035) (lf 765702103586127908) (lf 8389501035) (lf 8389501035)) (lf 3440987)) (node (node (lf 121506572181645) (lf 927825091356885016) (lf 121506572181645) (lf 121506572181645)) (node (lf 102158438020456222141603906) (lf 129749620613168) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 1062960569982206000) (lf 136905641320661) (lf 136905641320661)) (lf 981891930814890000)) (node (node (lf 8486322024707362447522) (lf 8264925057125391384604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 104576584825608357357895706) (lf 6979715080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067180253) (lf 963862690173468712)))) (node (node (node (node (lf 1204359) (lf 119859854393388) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 963862685005742120) (lf 7046766601) (lf 7046766601)) (node (lf 51133398294557) (lf 666609713886167052) (lf 51133398294557) (lf 51133398294557)) (lf 909407)) (node (node (lf 1140973579) (lf 1008923977362178134) (lf 1140973579) (lf 1140973579)) (node (lf 7852154917) (lf 1008922871206674476) (lf 7852154917) (lf 7852154917)) (node (lf 1990819) (lf 738671709728833556) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 12282175639) (lf 8855220860888101011472) (lf 12282175639) (lf 12282175639)) (node (lf 7181393995) (lf 76972189384712) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 8117477209723059650596) (lf 7584210991) (lf 7584210991)) (lf 3342697)) (node (node (lf 1237135) (lf 9297978751853001097240) (lf 1237135) (lf 1237135)) (node (lf 64327672045637) (lf 1062960569982378058) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 111055641034820) (lf 16712130791) (lf 16712130791)) (lf 954852741401444376))) (node (node (node (lf 4630618117) (lf 981891932828155950) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8264979106917989695528) (lf 26941055131685) (lf 26941055131685)) (node (lf 139103322218715) (lf 9002749775282748817420) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 9346855575561) (lf 1135039058432458864) (lf 9346855575561) (lf 9346855575561)) (node (lf 450601) (lf 8855256906177794457646) (lf 450601) (lf 450601)) (node (lf 7047274567) (lf 9002812830075578630164) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 3959660571) (lf 8265123208911926280208) (lf 3959660571) (lf 3959660571)) (node (lf 7315431437) (lf 909804096918732812) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132323242088) (lf 93463052156970) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473789)) (node (node (lf 1843361) (lf 8855446045267516456984) (lf 1843361) (lf 1843361)) (node (lf 1098999269653364884) (lf 76970377445384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 8117513259410799607882) (lf 2056315) (lf 2056315)) (lf 878301993364799516))) (node (node (node (lf 9740061028098481635332) (lf 1135014320695902262) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96218744414351) (lf 9298140890235679752232) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 990868890009862156) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 12013707411) (lf 6198808649475800924176) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 9298276001523035996206) (lf 12550824091) (lf 12550824091)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 10478164980977407000588) (lf 756688303235072024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15101190289) (lf 90166329376804) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 111055641018416) (lf 16577880243) (lf 16577880243)) (lf 878294295977984016)) (node (node (lf 1026913085091496068) (lf 783712100156801052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 2040021) (lf 90163174998024) (lf 2040021) (lf 2040021)) (lf 2072701) (lf 92361929850915))) (node (node (node (lf 1140957195) (lf 963883583041880142) (lf 1140957195) (lf 1140957195)) (node (lf 62125695672337) (lf 927841584031383596) (lf 62125695672337) (lf 62125695672337)) (node (lf 942181) (lf 909804097522712588) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 86321931657349) (lf 9150341744470226436112) (lf 86321931657349) (lf 86321931657349)) (node (lf 565315) (lf 8265105231896812109908) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 90164517273636) (lf 68727060930605) (lf 68727060930605)) (lf 3244381)) (node (node (lf 270363) (lf 1008889885857513496) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 1062947375842844722) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 120953259130928) (lf 136905641205973) (lf 136905641205973)) (lf 1080971122617221136)) (node (node (lf 1384489) (lf 8265069172313467502620) (lf 1384489) (lf 1384489)) (node (lf 138003542139083) (lf 97863514603528) (lf 138003542139083) (lf 138003542139083)) (lf 141304224653533) (lf 1080971124227833896)))) (node (node (node (node (lf 1335435) (lf 131954482479148) (lf 1335435) (lf 1335435)) (node (lf 1384614) (lf 1116985074618040360) (lf 1384614) (lf 1384614)) (node (lf 6510321749) (lf 7748299120674179547148) (lf 6510321749) (lf 6510321749)) (lf 2105583)) (node (node (lf 5301985295) (lf 1008926174237950042) (lf 5301985295) (lf 5301985295)) (node (lf 958485) (lf 1008923970718318636) (lf 958485) (lf 958485)) (node (lf 7852597349) (lf 8707628896098669903892) (lf 7852597349) (lf 7852597349)) (lf 3326257)) (node (node (lf 14429642887) (lf 8855256889685120040976) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173398212802) (lf 6375915528) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1062939679261524004) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 2214830097) (lf 7822347312344609701912) (lf 2214830097) (lf 2214830097)) (node (lf 12544308438262509879316) (lf 1062964968028889170) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 1062960569982206020) (lf 16577880247) (lf 16577880247)) (lf 1008913529116033048))) (node (node (node (lf 10000375941) (lf 1116999921649516590) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 8265069178910537269288) (lf 59926403964965) (lf 59926403964965)) (node (lf 139103053766813) (lf 9002758782482003574796) (lf 139103053766813) (lf 139103053766813)) (lf 17249050849)) (node (node (lf 10035244958226898321416) (lf 6198790635077291409424) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120623129) (lf 7822347324439237607470) (lf 8120623129) (lf 8120623129)) (node (lf 16040911015) (lf 990873288056537108) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 10537361555) (lf 9298239956233342550032) (lf 10537361555) (lf 10537361555)) (node (lf 1495254456089526284) (lf 1062926485121916940) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323209264) (lf 1098971775351783466) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3383707)) (node (node (lf 417827) (lf 9298275989428408090648) (lf 417827) (lf 417827)) (node (lf 14430134423) (lf 1062926485121237000) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 990902975675990090) (lf 8389615675) (lf 8389615675)) (lf 927848736091652124))) (node (node (node (lf 2885902347) (lf 954870335869190202) (lf 2885902347) (lf 2885902347)) (node (lf 130853629149350) (lf 9150666016837537234984) (lf 130853629149350) (lf 130853629149350)) (node (lf 1827035) (lf 8117369110137863028748) (lf 1827035) (lf 1827035)) (lf 3178761)) (node (node (lf 12013756563) (lf 7822122127965194256400) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 8265096208204882935862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040943819) (lf 1062930883168501780) (lf 16040943819) (lf 16040943819)) (lf 3391829)) (node (node (lf 121506572230805) (lf 7822176175558769311768) (lf 121506572230805) (lf 121506572230805)) (node (lf 16175079569) (lf 90166933577764) (lf 16175079569) (lf 16175079569)) (node (lf 2007157) (lf 129749620391984) (lf 2007157) (lf 2007157)) (lf 878301992559493136)) (node (node (lf 88859811084653856798556166) (lf 954848888547016732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2039961) (lf 1062939679260966920) (lf 2039961) (lf 2039961)) (lf 14020102025499227619436) (lf 783718705078321192))) (node (node (node (lf 3020038157) (lf 1080977171206242382) (lf 3020038157) (lf 3020038157)) (node (lf 3959873587) (lf 1008906378532012076) (lf 3959873587) (lf 3959873587)) (node (lf 1925349) (lf 9002956940865608237068) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 7822122132367603810436) (lf 837748699420786704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 1098968476816900132) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 221207) (lf 6715398552731947221016) (lf 221207) (lf 221207)) (node (lf 8929206034056162730178) (lf 120952655151172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 1099008059235991600) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 702645107102547992)) (node (node (lf 2751782921) (lf 9150539909450900865052) (lf 2751782921) (lf 2751782921)) (node (lf 9224371956933029675210) (lf 6979878920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980549869) (lf 95668450738220))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 9298167905236374257692) (lf 57727649128485) (lf 57727649128485)) (node (lf 1810525) (lf 1062970465587003400) (lf 1810525) (lf 1810525)) (lf 1056879)) (node (node (lf 702640716170477700) (lf 963886881576763476) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 1116994970222805036) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990887) (lf 9003074034455920082956) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 1237015) (lf 1080943082922672144) (lf 1237015) (lf 1237015)) (node (lf 12027736550504854511682) (lf 8855446079352376918102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168874) (lf 909817289648930852) (lf 138554573168874) (lf 138554573168874)) (lf 3162467)) (node (node (lf 1319067) (lf 8855220865286147522584) (lf 1319067) (lf 1319067)) (node (lf 1744981) (lf 115455096930374) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 9002920932959310135346) (lf 8121147507) (lf 8121147507)) (lf 89620398571544))) (node (node (node (lf 1089541) (lf 138551552344108) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 8855220874082240544808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68725987057693) (lf 6272631652368769122316) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 11745222795) (lf 1135026965952036954) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1117012562409111596) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 81370840170516) (lf 7315693605) (lf 7315693605)) (lf 3506491)) (node (node (lf 10330320810210796666888) (lf 9150512881256066826256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315480645) (lf 134148203995144) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 91264028901414) (lf 16040911023) (lf 16040911023)) (lf 3424633)) (node (node (lf 10805813401) (lf 8265096191712208519192) (lf 10805813401) (lf 10805813401)) (node (lf 134705007206611) (lf 129749620686943) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 1062970465587003460) (lf 2039929) (lf 2039929)) (lf 756694358065217564))) (node (node (node (lf 4765048839) (lf 963877534855512118) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 9150539916047970631720) (lf 59926403915789) (lf 59926403915789)) (node (lf 1135030266232520916) (lf 8707628891700623392780) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105585)) (node (node (lf 10805715085) (lf 7600743184681767469072) (lf 10805715085) (lf 10805715085)) (node (lf 1405189058061467672) (lf 9298113871936450363438) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 13282160193960349040680) (lf 1098959680724058132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391821)) (node (node (lf 14698111115) (lf 6715317487938654404632) (lf 14698111115) (lf 14698111115)) (node (lf 16040714443) (lf 81370236354580) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 9003001993354556440618) (lf 7852679251) (lf 7852679251)) (lf 10939293740)) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 1843415) (lf 81368424022024) (lf 1843415) (lf 1843415)) (node (lf 16980599003) (lf 9003074068540780544074) (lf 16980599003) (lf 16980599003)) (lf 1008895937198424092))) (node (node (node (lf 13624254603) (lf 1008913531397734458) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 927837185984806956) (lf 26941189365777) (lf 26941189365777)) (node (lf 1585320401457348640) (lf 76972793823244) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408145)) (node (node (lf 1946361877) (lf 6420223621556246741008) (lf 1946361877) (lf 1946361877)) (node (lf 16912957596) (lf 8855392020763685584954) (lf 16912957596) (lf 16912957596)) (node (lf 9224444023324234301610) (lf 765702099828031524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135)) (node (node (lf 10805813389) (lf 783709901133545496) (lf 10805813389) (lf 10805813389)) (node (lf 63228026200147) (lf 111057050353712) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389566565) (lf 134148203790384) (lf 8389566565) (lf 8389566565)) (lf 954870333050617872)) (node (node (lf 100617059360903) (lf 1116978477548273692) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357961290) (lf 1062942977795899400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139105067245805) (lf 927833893154439208)))) (node (node (node (node (lf 1335429) (lf 116561319460908) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 837761893560320040) (lf 3288670217) (lf 3288670217)) (node (lf 53332555816989) (lf 6051198665889813790732) (lf 53332555816989) (lf 53332555816989)) (lf 1007711)) (node (node (lf 85771370446980) (lf 1117009268907638868) (lf 85771370446980) (lf 85771370446980)) (node (lf 417813) (lf 1117005965339246636) (lf 417813) (lf 417813)) (node (lf 1925315) (lf 738671707447132180) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 5838921751) (lf 6862972500923845558288) (lf 5838921751) (lf 5838921751)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1062939679261229092) (lf 7584211051) (lf 7584211051)) (lf 3178857)) (node (node (lf 1269911) (lf 7822239225953552613400) (lf 1269911) (lf 1269911)) (node (lf 64327135158341) (lf 134148203995206) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 1062947375842918450) (lf 7986896951) (lf 7986896951)) (lf 783709902542848024))) (node (node (node (lf 4630585349) (lf 927848737299611694) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 8855256902879259574312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8389369885) (lf 8117306059743079727116) (lf 8389369885) (lf 8389369885)) (lf 8658067569)) (node (node (lf 13892968591) (lf 1135030262339436640) (lf 13892968591) (lf 13892968591)) (node (lf 135252212596886) (lf 1117024657037197356) (lf 135252212596886) (lf 135252212596886)) (node (lf 15906676901) (lf 801722102230433812) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 1269787) (lf 9150539902853831098384) (lf 1269787) (lf 1269787)) (node (lf 7315480589) (lf 801717705861644300) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946281) (lf 1062940778773151782) (lf 62129856946281) (lf 62129856946281)) (lf 3375485)) (node (node (lf 1319065) (lf 8265123213309972791320) (lf 1319065) (lf 1319065)) (node (lf 14832803989) (lf 747674506507681800) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 1099008059235991620) (lf 16712130805) (lf 16712130805)) (lf 85766403620892))) (node (node (node (lf 22541666230281) (lf 1080963977066709046) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 8265123222106065813544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1135028616763703452) (lf 76970511958028) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3219847)) (node (node (lf 5570453523) (lf 8855121781696298680336) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909018) (lf 9150593962542034059310) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315742795) (lf 8707773011286746021908) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 85837127537679366701088780) (lf 8855139800492854706200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1974479) (lf 990873288258060308) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 1062947375842476080) (lf 16443662547) (lf 16443662547)) (lf 734172510832263184)) (node (node (lf 92370051022980) (lf 8855193845887406506012) (lf 92370051022980) (lf 92370051022980)) (node (lf 16711868569) (lf 1098959680723648520) (lf 16711868569) (lf 16711868569)) (node (lf 16846250203) (lf 9003074078436385194076) (lf 16846250203) (lf 16846250203)) (lf 1116999920441557020))) (node (node (node (lf 13624369291) (lf 1135009371618508858) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 1080959575597105196) (lf 62125695688721) (lf 62125695688721)) (node (lf 1843421) (lf 1062926485121712140) (lf 1843421) (lf 1843421)) (lf 3424537)) (node (node (lf 5704491029) (lf 7822176171160722800656) (lf 5704491029) (lf 5704491029)) (node (lf 2105505) (lf 8265105228598277226574) (lf 2105505) (lf 2105505)) (node (lf 68726792478765) (lf 8707628904894762926116) (lf 68726792478765) (lf 68726792478765)) (lf 3473755)) (node (node (lf 14832345237) (lf 954846689523761176) (lf 14832345237) (lf 14832345237)) (node (lf 102157552558725185994768402) (lf 134148203995184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 1098989367538040880) (lf 139104664576213) (lf 139104664576213)) (lf 1008895936393117712)) (node (node (lf 8486285992611741450374) (lf 8855220867485170778140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510733439179) (lf 129749620228104) (lf 121510733439179) (lf 121510733439179)) (lf 16980599021) (lf 981877088682983464)))) (node (node (node (node (lf 1335431) (lf 123156241842220) (lf 1335431) (lf 1335431)) (node (lf 11342758052) (lf 981877083783659560) (lf 11342758052) (lf 11342758052)) (node (lf 8389369947) (lf 666609715228344332) (lf 8389369947) (lf 8389369947)) (lf 115457138689183988937637950)) (node (node (lf 1140973575) (lf 1080981571400237142) (lf 1140973575) (lf 1140973575)) (node (lf 7852154901) (lf 1080980466318344236) (lf 7852154901) (lf 7852154901)) (node (lf 8929278100447367282850) (lf 8707601874500905631764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 12282159251) (lf 9150368766067990708240) (lf 12282159251) (lf 12282159251)) (node (lf 50033081278475) (lf 81370235961352) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 8707773020082839044132) (lf 7449731119) (lf 7449731119)) (lf 3375473)) (node (node (lf 999887088542466190) (lf 7822257240352062128152) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132995510293) (lf 1098989367538212938) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 945866977925742660) (lf 16712130775) (lf 16712130775)) (lf 954870333587488792))) (node (node (node (lf 2483200005) (lf 1008913530592428078) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 8855274917277769089064) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709890977949) (lf 747674507178983436) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 26939175854089) (lf 1135039060579942512) (lf 26939175854089) (lf 26939175854089)) (node (lf 450585) (lf 9150404811357684154414) (lf 450585) (lf 450585)) (node (lf 7047274535) (lf 81368558632980) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 6107144219) (lf 9150593946049359642640) (lf 6107144219) (lf 6107144219)) (node (lf 7315628045) (lf 945832893937762316) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991999184944) (lf 990885382684278826) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506557)) (node (node (lf 303139) (lf 9150593950447406153752) (lf 303139) (lf 303139)) (node (lf 12618104422856248672278) (lf 909804095508938760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 945866979402203210) (lf 8389615731) (lf 8389615731)) (lf 837759151358033948))) (node (node (node (lf 9740061028098951421958) (lf 927843788759089210) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 131403384971431) (lf 8855446054063609479208) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 76972793659404) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 14161191059) (lf 702640709660016656) (lf 14161191059) (lf 14161191059)) (node (lf 16845856947) (lf 7822257256844736544822) (lf 16845856947) (lf 16845856947)) (node (lf 16846266603) (lf 990873288862040084) (lf 16846266603) (lf 16846266603)) (lf 3195219)) (node (node (lf 10478164982626875768844) (lf 6420223625954293252120) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1974497) (lf 90166329393188) (lf 1974497) (lf 1974497)) (node (lf 16846315731) (lf 115454224400432) (lf 16846315731) (lf 16846315731)) (lf 89619861700624)) (node (node (lf 125355399856260) (lf 819740897712635932) (lf 125355399856260) (lf 125355399856260)) (node (lf 1745049) (lf 801730896981164040) (lf 1745049) (lf 1745049)) (lf 68727732084845) (lf 92369915838504))) (node (node (node (lf 1946263563) (lf 981897981551394894) (lf 1946263563) (lf 1946263563)) (node (lf 62125695639569) (lf 954863182198259756) (lf 62125695639569) (lf 62125695639569)) (node (lf 942183) (lf 8707773006888699510796) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 117108525703317) (lf 9297915697060171284496) (lf 117108525703317) (lf 117108525703317)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 7584194605) (lf 990882084149395492) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 270359) (lf 1080947480969183256) (lf 270359) (lf 270359)) (node (lf 133605361361107) (lf 6375915588) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 1062970465587003440) (lf 139104664461525) (lf 139104664461525)) (lf 1116999919636250640)) (node (node (lf 2751782949) (lf 8043735265026314502172) (lf 2751782949) (lf 2751782949)) (node (lf 121510733373595) (lf 1098976173398310920) (lf 121510733373595) (lf 121510733373595)) (lf 17249050861) (lf 1116985077504344104)))) (node (node (node (node (lf 1597579) (lf 136347495268387) (lf 1597579) (lf 1597579)) (node (lf 1384612) (lf 1134999473395957800) (lf 1384612) (lf 1384612)) (node (lf 68725987057749) (lf 8117234002149041668108) (lf 68725987057749) (lf 68725987057749)) (lf 2105567)) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 9731956875) (lf 9731956875)) (node (lf 7852040213) (lf 1080981565829988396) (lf 7852040213) (lf 7852040213)) (node (lf 7047258181) (lf 801722100888240148) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 14429905047) (lf 14429905047)) (node (lf 981897982089117834) (lf 115455096930312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1098968476817358884) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 6509830173) (lf 8265069170114444247064) (lf 6509830173) (lf 6509830173)) (node (lf 12544308438262509764628) (lf 1098993765584724050) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 1098989367538040900) (lf 16577781975) (lf 16577781975)) (lf 1080953530968047640))) (node (node (node (lf 11074117765) (lf 1135014320159031342) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 9150512894450206359592) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103322218709) (lf 765688905688498188) (lf 139103322218709) (lf 139103322218709)) (lf 2105597)) (node (node (lf 10035244966473436872716) (lf 684626311150501904) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 335897) (lf 9150512897748741242926) (lf 335897) (lf 335897)) (node (lf 16577781927) (lf 81370840334356) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 10537361547) (lf 9298275985030361579536) (lf 10537361547) (lf 10537361547)) (node (lf 1495254456089477132) (lf 1098955282677751820) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13577380161132188991536) (lf 1062942977796112426) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408255)) (node (node (lf 1351843) (lf 756690502258327580) (lf 1351843) (lf 1351843)) (node (lf 1108007568553951382) (lf 1098955282677071880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 8707854105766852788298) (lf 8255332411) (lf 8255332411)) (lf 954870333855924252))) (node (node (node (lf 5033517067) (lf 963877535123947578) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149326) (lf 9298239969427482083368) (lf 130853629149326) (lf 130853629149326)) (node (lf 1827031) (lf 801717706465624076) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 1532061) (lf 9298113876334496874550) (lf 1532061) (lf 1532061)) (node (lf 16040943787) (lf 1098959680724336660) (lf 16040943787) (lf 16040943787)) (lf 3424597)) (node (node (lf 10537361549) (lf 8264898033328603856920) (lf 10537361549) (lf 10537361549)) (node (lf 131956429406352) (lf 1062939679261450276) (lf 131956429406352) (lf 131956429406352)) (node (lf 8389566579) (lf 134148203774000) (lf 8389566579) (lf 8389566579)) (lf 837759150552727568)) (node (node (lf 88859811120682653817520134) (lf 963856087935975452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1117015867253227672) (lf 1098968476816801800) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 14020102025499227619420) (lf 878297596123529256))) (node (node (node (lf 3020005381) (lf 1080977173353726030) (lf 3020005381) (lf 3020005381)) (node (lf 102816619585683) (lf 1080963973643681836) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990885) (lf 990868890815528972) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 954848893111279762) (lf 927820693310373904) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 801730898189238308) (lf 139104396091621) (lf 139104396091621)) (lf 3473761)) (node (node (lf 221199) (lf 6862972505321892069400) (lf 221199) (lf 221199)) (node (lf 8043744303020015894674) (lf 6980100164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 97861233049650) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 702645109250031640)) (node (node (lf 7046766631) (lf 9298113862040845713436) (lf 7046766631) (lf 7046766631)) (node (lf 8191345281055680184474) (lf 129749620391944) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980549853) (lf 107214061027372))))))
set_option maxRecDepth 524288 in
private def p24620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae381866a800f1aac003469d8d561a72343c6ab0d0d198e35586628ca71bdc329471d8e3e1c72367c71f0d9d1a4e38f86928dbf1ca436f46e58e521b92386c7330e611bae39986ea8dbb1ccc36e46c78e661b1a352c7330d491c1e39e87068cab1cf432a46e98e7a1ba2370c73d0dc11b2639e86c88d471cf435146f58e4a1bd2362c7250d8919f6395867c8c971cac32546d58e561b5230bc7410c2d1c2e39f86168e131d0c30b47078e76185a23cc70b08f119fe38484788cfb1c1c23c467b8e1a11e20c2c67d030919ce33f81848cab19ec0c240078caa001a329c653000d192e325800688d7067c229846b0df61ccc339813502a21cc42de85df0df21cf43518297059d0b2e17482ca859f0ba416742d185d20b421f5c45507d50ede22b83b68773115c1dc434588b20d121b8c2fb06e13a86229846888cb114c232446788a6119a746c45d1d19041622e81049d3f06d463b4e6f85fe39ba722c1bf1c893a760d28e329c330bf470c4dfb838a37ea70ac2e91c29388e17e8e229bc710f46f141cf837e073a0e8c1bf03a10d2e230834a8457070c115422f838608ba116c1c304590ff622e83fc863f0bf418f431d85fa0c722c1c1c50b050df617f837c83e307040f841ed838207b20f9c1c103e508c60e18230850707141414287838a0a1a1c2c2ff07090dfe17f837e83d707040f543bf88be0efa145c1c505150a160e28284851307141444233838608ca190c2fd06410c8e17e832287070bfc1c1440588ba1012200c45d08010ffe22e83fe880711742014e6d85fe39b2730c1c31cc1075625881d49c1b07147064e9b8dfa19be394866e9d3307ac0f884bd04bd3a5e0ad81969d2b00e41824e9387ae15f2373c7030dcd1a7e394869e9d23147c2a24e8f89fa13fc24b4e8d828e0412745c0ab014e0092182c2f506093a26008848101213a1e244801903dd0e0617f83809d0b0e4c6d046e3828e027c0cb41778c6a115c70f83630dd21bac39e87330df21b8c2348177076d3a0e31a84211cf23a060cf870502a219e635686789c3f04ec2e0836307d534260d6812c829f387c0a74c9199223424646838d1a1511b6229846c9cff146c28c84969cfb04541554e7b8dfa1c9e39487269cf3114c0cf842108d131e6193833518f139de66d8da90722372a73ac61b0c42180a1c0c55b070139ce6af8cab072235ca1c0c0e107012816215841d140939c60c3818f025939be06b83829cdb117422f837c9cd712fc25e86289a33069c0964c9385fe035c1c04c919a3232441c48c929a330e5c1c88d189c2718ec7094e6985fe0e02733c4b5008a132402a8e658e26198637b86609cc702641284e6189ca01c41184e5f8c5a158c2ef41d7837e12c40eb4e5d893e132272dc5270a46125a72cc1bb00b6089a72bc9511cab234403c897898ef19241784c6398c631dc6328327190131de6318c77064a31a2729c49f060939460df82af03e531de1958c6398ee31cc1988c629c9f010407d4c39842607e461c4be597ca2fbc0fd8c089c9b18bc2ef4d279a4e08046ad4e4b8a9a154416e4e49865a0ca46d34e43837e390a35ac6f70d69391e258857a9c8b00fc0e74e43807e075a720c4ad0bfa15ea71fc5ff075a15f271ec33106662ef271dc0ef02a138e628a82ed04de02641274e378e621ccc38c4e358a2a13d429d4e3388a618dc2354e319c4a18e4314422580be0892717c4f709e62ab20eac1bf0082075232fc65f0d6138b601f80908d2b1cf434a4e2b88a611ac0a78e298df6389e39986728d731ae43644e258b8a170c24b41d389ba14aa048c1bf03a50236046800b012107be0e081ee9c47019c1904e218c860bc270fc17f017d387609b83ec9c371454136853c9c33019c19147018e061c0270bc03d0db6009270ac5c102760b3a709c5190c51384622e85d30c51383e0da82f09c1b156c07082869c17028c0d880c88e5b014c341865f8e5a197a704c6af0e1e0c142b284c89c0f05c40474e058c76180a701c20d036d380632686ae9bff18042834dfd8b46047c1574dfb8ab2174c1444df9876203fa6fbc18b0312098431282b09beb147c13041058b8e100207fc105001a03fa6f9cdf3048609045de4df3975a09145ee4def80ca021a6f5c2fd09ca01c419046db81a603440cb46899bd61a2205bc0b7016637bc36d4df188c214a41a54ddb838a376a360c6f70d8137be017802b1942009c0b580908d731cf438b464d8c9a1ae26f6c6b91bd71cac387468d8e561a32350c32b1ab1195e32b86a08db702dc6f546518ca21b6a388c4b50615193e32787108d77193c35d4deb805e00a4626468b8e5a1a2a6f4c72b0d111a4639286909bcf06fc0eb46698186142e37f811d8e3e19a208cc119023a0092283c50b08fa141a08bc11b022e00926f2c113022200926f1c5c7028610026f0c4fb00fa0cf232dc6a30e7a1cba32cc5150c6e115404c81a508d61be437f865b0cb21ba4334871d07da02fc197853a8b070354143457d8b0611fc2be4d3b988e30fc1238d3a988f090c1208235188d339e6148cfb047e339a6efcd2119fa091461a4ddd848e090c62d4ddb81aa154414341cb8382006424481f2836f06dc0e54dd98382121c14081f29baf187c6eac0490096065a6e9c03d020500de01b8dd3005200b46074dd3806e2f040198baa806f00ac01880371759) (q (ReplayFast.packedGroup 6 0x1040eb4fd782da374a186c4b5008a0c327eac0d702013f4e2a78e6e9ecb14547b24fd185d216f43834fcf8386070412e4fcd8c8e38227e5c363062210446da45598c8215122aac5590aa93f262de85e08cb309bc32c4fc780f606740a94f15813a3c527e2c61b0c4a15127e1c40d0b761d06318819f1ea21d027adc1a501363d6c2364fc18292174c2004f538c623d4a7dfc09f014200927dec0770266054a7ddc631081a3a827dcc61d1bae0982795c1a51e553ede0d88e209f6b0b7c77e4fb384463c127d8c42702a53ebe085858b076d1ce621787389f5b1a943854fab9af630241028d1c9f53082467c4fa789560c127d2ce490bc9385e03281c31c2d38be032808e96232c447178aa89f47067c09b840f1d753e8615e8a7e9f3f3e7c123824519f13e7e62b824318613e7668e8d7b0482320a588ce2f09f62c427cdc4f50bc93e6608f83be9f2f16ec7314dbf98c61c0c6cc83351b7d037e06f80db032d3e562de8ed09f2713cc50f4f9189ee13cc5594f8f92f613cc4bb4f8d89f613dc4dd4f8b848a346a7c4c423084a254a4ffc423084a10744ff4f1f8012004c0474e4d8b76104c72641418282065a6eccdd91e3d3e1e31b84f50b7610342f04f8582c61b6a7c1c0651f03136c1174f7f84e201e46144f7d826e105471d4f498b823d2239dc42f09e618bc0cf87410e76398a7bdc19d0c5e01ec7924f7780f63dda7bcc09b1eef06747bac7411ee7142c05f4f298c6e06947944f718156079c1304ef3834a3bcc0604e1d88a6042c70e846c9ebf3d7c0a282829edf12b42bd41df8086077a7a5c5291e953d7e7068f5f0509138e27182309edb0d7c75480af0a5239841a54f6b81ce066c0a84f69833e1d027b3c5bb0bc13d96137853a9ec73a940ab446b8c6211aa7b0c2891bf6156c2004f5f8ab210027aec6211bf60aba7adc3431eb31b3c37f4f57883e068c7a94f5584ee09d450e4f539d423d4672485de9e9f026c04c8abe9cc718c47314f4d85fe0bf41ff4f4b815e09827a4c2231c723d0c1684f478ad203bc66d4f4585e2186c30e8f3a9e871a9434b4739826a16f439c81529ca713d413a86311d3a394c39dc6ff0c1a1cea7a0c6790bbd11ae213846a9e7f0ba43518655059e041c13d82ae9e7b193c33f4f3b83c209840ca82b09d5302bc754413181ca04c279cc64f0d613cde7248ea09e6b11f4246857e9e6712c40e84f3188fa08ba797c6e50df93ab675683429e5b1bac37d4f2b813602fa77acef506093ca62898f2781361c8a792c4f31e151b8637086f908d93c8e3808ea0827b04f409f80249e43076410e4f1f854e0a1a78ec6eb0d953c4628a80990df21bfc34a811d0e3a38e478880be9e373154626832518a13c661948d5c8b37166c3144f1786223c5628b83428aab15543144f138a2e093a788c23f0a753c3e0208de69e1b3c34199832d1aa93c366ac83291ad13c2e04c85150e453ab675680be9e13047437f84669e0f18c47504e1b8dfe1c7408e86f90d2a09dc04c85151c361bc410080c09e0b04d42de82d09e0703d407880249e03088c1684eff8c92382229fc09302fe14fa729c6371ca63a72778c0791de13bf612d82610a4608c277dc1351df3054c77bce270df6119a77ac6870d6d3bce285846c9de309d404c8223017e38e4777c6950cc93bb60d68edf1dd706540964ee98b820c441f64ee7813a0d12772c4271d853b8e2e98404826304c40a84ec3833e09d403c8e9d1d861bfc0bf811d017d3b862c8810f07713b7e0d680c89dbb04541574ebf8a263afa76dc00d050d3b6601e80889d9313cc317842f026e16ec18885e11d920fb239cc5e10cf319e439c4ed782a63a9405f4ed582760fb2769c11505613b46318842309f6398a767c4af03a13b360a184029d97144c1a14ec98d561cda761c19f1d853ad60d380f702e53ace75a853a8c0f16f438f851504461c5c34a86a31d66093a29fc2d10442097a29cc53f0c0e14e2763c19f1d413b16051825e9d873a7471481529d83028c7554ebf81360d0a75ec067011d3aee0a98eb99c523a8275bc5c708053ad6757846c9d6705fc1684eb18a123a42757c7010e413ab636486649d57147c12f4ea98a52097a753c51704a13a9608e86749d4719443594e999c6e1782731cea11ca71784724c70d0df538d674e850b018138ae03c808d1851387e38386f89c3b195437c4e1383560bc2334c1a500fa19a47504e0f8ca619ea704c1af05e11c8e05f853b0cda1c8a69cc5bb0d591d0e04d80c08e8318c42138ea08e7f0e3c650473d98ae35ec11f8d388e771c7429d47338a3e0972354c6a90e090386070855b05111cc6004801502051cae2548e088cb3102c32c472983823a620bbc58b02ed1c960cf8e2a88d318d4234471f8c5e38d2371c45d0dc51c4622a8e1e8e070cbc72446f7805e394a2e2c5c51c251bc61768e62844b134c11246ad88aa3872322c6451c1d0c6617b8710849f0bb412742278376089a17cc2f906310c1e17b8306861b0bdc18641df8372077a0eec1b903b909461768250854b0bac15242cd85d20b32129c2ed04a50c2617b830886170bdc185436d85f60db21b9c2fb06e50dbe17d836e87d311541f443ed88aa0fb21a1c45906850f9e22a83e68ce71ab433946a98d5a1aa2336c6ad0cd9061638181848cef1c0c33b46d18e061b42355c7030de1) (ReplayFast.packedGroup 6 0x43b60af8086a1d711f423d852b06a2439e873826d04ee23e2808c03d202143a64b3826d12a9439e472826f141543962378602a1bf018c0af808ea1af22fc1378966a16b298c13788fa9dfb04d4756420f841e080a6c7c2d900da3bf25fac61d0c4a12c45fa90d69817321405c8c0a97eb363c258847f0c3a18942d98e9f05e2433c0c481af17ea42d416188bf04de43244b350b5a18225e415b90b515012fd60e78e451eaa00340208bf521be0b0447250e3917e09dc4aa50b382de03fa5facc0b1796158c14b90b317ea43861708288a1bf09dc05c8c8518be158c14490db85c2287a7aacf551211317e6428c21052e317a6c7cd8f09621874312853321af16cc86b50b983c23e826c7c4b10c3a189485c85b31b1e435e86b8aaea19b0b14862ce0912ed363e30e90cf09623744312861d0b66436c23f90c519060bc470481891b1e0ac48668c090172437616188be9b1f0a4414e8d8f0b06337286dc1cf00820a7466e50d98db603ea85cd0b90962189430e85b3155e187486bce0921ab0b0c4bb50d3832a0322868ce6500a542e630e90b9219f06c417850b98c3a12c486290b91c123a7c31285b3043a43341af83470b5642a2866d0c112f20784865c2b715014326294835ea173189430e85b3217223941378a0b218f14a474f835ea18b1874861c2f102ce023270fc5c11c3d430648490bf84de29c285eca9b0ac62a62808c16b202203ea85dc171011942e613b84c512112f961098be4a16f047c85ac1e10561345607589dc9a1709dc46b4d079a2a342c1958d069a2b0c9c1988d149cf739ec23650b3943e09dc48550b18146096a857c065011542b62b48565156542ae0c38191019142a66d78dc70652321a830c02f008607748308052a14f286c27d8a5ea14b0f5454b50a38082073a7f3c1a901913e7e009822e8e570bd43954e6d9cda3f9a70ec1a31c393c2e1378f0a9e2309d47884bd789362f5a297c4a50a5d3e5e2068f969bb3012c6ec4f9d9f3e3e727cdc62f1f353ec60cf8fb09eaf18c47ab4f47885a3d1a84dd09d2135064e06e8192a103067c8404f73834a3dca835c40f20d5402e019900aa143127c74a4fe585da3f927dcc0ab1f713c5e04e8f169dd304ec774446988a611a238fc2690e3d427e32382f09c0700b470150218402408280ec03b20391bde17a86f6844b06ec1124fd387563f4a6f1c45d1bc5427613582670fad426e3a982650ead426600780111cfd08462998a1a8407080c1088bdaa12f0fbc19150959dfa08aa849c0412005424636d8102a11f0194030825e868b3a847ac8344a11b18dc2798fa59f4a3da2845c01b001a031c0b48088a113050c20050878b6612c47d4c20f042a3ea2842c1a90142065a657ccaf052a0a4c6634caf995e0a7c6c24cb3a10a364414f8cb2a10b0a541498cde8327064c841c5550511118623080a5032d42062078ea093fb254407589fca0ff06840d18936882b0d8c20a8cd2a0fb148424b4f7384de02647b98e9ca0f713d4317853aa0f301bc1fb8322a0ef019411850758c3a188c30150738c863822838c40b1d3941be0d38eed010a020c836cde5025941ae09b8eaca0d33cb42334ff3833e05427ddc1a51f753ab60cf81528dc318d40d186e11f5d390613b80c08d8312b472085fd1fe51a163608684805700ac756506781aa040a832c16b1db1418e3578304a0c337a432e505f807a05ac07d505d891a11fc284505b80ca08ba82cc16b1ba5415e33186c2a0ab0ebc224505381aa400a736c3a31cd941462b28b00a09f006c07d504d81660d7a79ccf390609077625b804304020772701c4a11c0519f626d823086d7192c1b5867ca097002c1185049893e08342644ef381363bca823c4db0a054116757853aa0871544820c0d5051140fe2fe8580831b187c0c682f0a07b11f41184ff788f63fda81dc4b11c853c4e04e8f12a0733abc29e4f278d6e198c7938feca06f03547274e6d8a9e39b21bfc0d706fd3c9e358864f0d6e198c357864d096a408c02284c700a6144c13a81a11e4d40d62578f0ea003136418e4f1b8c621792786cf0d1e3508660e081bf04313f9e06f900097af084c7f34bc584762f9a5e0cbc5052a0a5c5e04bc5978a0a7c5eb500f89b2403a819c5c707f940c626d8508a05f136c282502d89b20c82815c4e5064540a6223814308a1409e2238451204b050c2025023896a01141854e5989a208fc72c5021896e077a80fc4b509913e662d18f98a03b00cc0168bb4a037006c0474e6f87de39ba80cc01b0115405e25685808d671acc18250158026022a809c00d2023006c044500f8c021422806c4f30e45402e12381b6a01312d426350078a9e39a232fc65f06093bd601d8ef5036d401601783050cbe014a801c16f020540061d18e689fff1b0433d4ffd842a00bc35b86b10cc6193c02a82bd1cb93fee23d8e429ff307cc0048de69fef12142844ff5890a14027f9c48d0a013fc626c8e229fdf12b42fd857886fb0fbc1be4fed808a01527f5c48d0af53fa6004801502013ab6022812500a914be0178335064e14ba330c2750e4514be25a80450d021a14341864d0cc2193c18c805500a6131c0d0809b0a6614bc7564fe78a66131a79ecf3d0991196609d85c10cb13f9622c809d03093f8e00980889fc312d41834fdf87de38627eec55105093f6e2578e429fb3))) (q (ReplayFast.packedGroup 6 0x4c486e8908844b04c4101851f1182093428f82c3121e245a098c22504ce080c126851f096604c448789888263089413382030a3e12cc12681f5017619144c240bb8a3a147c4c0878d0f1e14340d28635026202ec4a2413185be0b944bf8f95131502ee0d2809b00fa10941a28ea10df61bfc713811d1f7a04c405d44b3844a099c126820309660b0c1ab851f121e2b3a3c4c4fb085e055433c85e4896706841128267049a080c1618789096643aa3c4c51f05be0b940d587891c423e5455d44b38342099c28e851f01ce452403c91050f12299c7a784250965452607381a10172454a875c51f121e27c23c4c51f121e2b5234ec63509f6158c21185e48aef18d4236431395322a1c2108576844b0894101824d0d3a0c4c1ab89748f0b006c00a80b08627243c4bc81a50c6a0c4c4a182df05ca25ac4bd85bd08463cdc72f4313921e25e431a81a50a3a25b43c48785013207d4286807b084a3a841a286f90df61bfc3648e27023a3c5405d8313026301140ab813101da192c32e8fec8d3b1874709824d011a1a744878f638586279a487d1230962087a34ec203121e039c161807b06ae2aac89185751bf21a742b88aac8d3b1754217869c921f039c03d842503423d8a34ec451183d1a6e07381a121fa09e605c890e844b09340fa82030a3e14b44b382790d361a7434687150a3e07d423e84990a82089453982c314e2299e2b89122844b147c1ab8a6d0a3a299c04d81a10a5a188c28685d5084618c475083450df240243648343061e0c441128a6b2206275416f90eb045a05c4622832f1a91440e0d080e72205243e0738f69084e1bf437d866f1c4e049c0be8ff2849b080c1ab824d0a3e452413882651182244c0d1914d11b20b7c172890f1f2a24628a6c1a32299454e2128f62a293147c8a482df05ca45448a988f104ce28928a4d149117a23544788d1f229b109407380811ec5452613389571382289468f807d084a039c7b1cef702ad304620283a108a10936101851f049a0afc8a54577826a3bdc7f944b39ec602ea126c2030a3e0d5c28e862312aa282c5088d1f1432093416f82e5141e287c2de863108463a8437c86fb0d921c3478a8f170bbe0c3c50b856921d610ec509424d840645341ab8a1912aa347c28e8a110a3e282c472847d08f6143404689bf01ce01ec87e8a1f0aee12cc17081cf045a00240208c1303de093460845778ae215dc8a480ff0c6a3d6c6118327182d4556073808121f9454e2319153117a23ac68f8f94a2a7099c0d28f9514414546515826711ed453e03e88d4a29b15041014f1b9e6e3c6a8a5c8bf04d6259a8a4ca1d121209ac5385147835e187417851458ac618b47d250e9a1d209cc1348956a1c7438c13982751179450e08783b69f4b109c7d251418ac6392289bd137139d44fe52f8271127944f607380eb13f5080e74f82029a2b039c68a513b95560af453e5057856e42d2740ce811d41080e8848203095e415c10f90e6a27343fc5574cf199e208dc61a513793ca09c447050578a5244241af48ed91da09d45084d1f834606844784d039eaa09cc87d4cb38c6a297264accb3192a340c68f4bdfa0ae014a5e0cbc117bd24ee52e8271127544d6470826713dd44ce11b8c2ca21702048854d03852e0a7c68151318c4a16ca860d0c1225f09a413a8916a16b42d4896c26904ea2432895d12b04ea09bc536512b922609a448251298aca39da4fec12301ce27f2893c631083e3a82892c41d08cd3eb67d682cca247189430e85b2a243100c1fe81451cd1447e257821ea23b02040aa511b8c6e11b2657c63708c932566598c94991f32bc6475119884a3aea88bc0e702a944560229113a1a24022888c423153541b6241848120d91cb60168e03008a1cb2887c11f056144360cd91049a8b0ebc8594d439a8611bc6a283251a7d142e28580ba85ab370c64183291b55037606e82d4a217067c21281351d752f060e38bc1179e0a4c5fb50eba1d6100a884c61d219d441e3748ee882ab05540ba8156a20b039c87e510380f643f2880c0ef1d054236213908c9c93109c7b48e491f3543f62138f691c52055a685d0fd04e6342a87ec8d504ea26fa873c91521ce286c483826b14dd431e48f82751321080e101861d05e2433c0d790c7043a1874312821f096216cc87e899103c2433416190ff95a2099c49d50fd84ea09a448f81e1122e0b0c460491f923e0b0c15c88c2923f247c15b88d0a1f723d413a8a5ca18f187486790c7122943e61618a5c95c7236407388c093232b8c16182b913212b8e57182b71371344e13a827311dd340601e90de9867012c0f84c27984e30ca647cd13191e0a5c68050ed95a6099c49e4d1b80c643b268bc0670115245648a827504d209cc4734d0782920b72677cd071a2e343c1928d1a986733bc11b8c328d132914138892c83bb12dc0ee8689098d2f4e11c8bd2984f091411c8c2697bf2f045ef50518ac6414287bcce1048a30926c7c1911b1e096a875c14902860b9a48ad0eb11e6099448a50eb84ce09c451350cd919e099c4c342d585aa0a22843c1371d052fd6073841484072fd4875821f1436187410190cd155d080e30e8625210e080a7f1c0091fc543ae5fa90eaa1eb430416190d6a1d718748678e9f043e432487550f3920a09dc50c4ce3852e338a878ca1304ee2402877c16b0119) (q (ReplayFast.packedGroup 6 0x188c30e854121c91ffe2fd850884d7298c506826b11f51ff60d2846c84f3451c74f82788a4b116477485c10a490c4e09885190a36393412687fd062519e60a886791cbd0c4e28d8519049a04c472683131cfd0b3e17f8f991021046e15782ad023607ba13cc61d219e055c12681310c3a189413c87ff14e22abc4108823121225e455580990a3a39fc0d282f1031206ac4f390cb151e0bb4157827b05022a1c09a83c11542042c70e8fe50c0a1a9c16747ffa16a18741788189030e066431a81570262188c2868625058625dc45f87870f16146428e851b1cfe25b47ad846d061e1be415c86a312d20abc13d8971050210144b58e1512e51ff63ff826b0fb50c4e84e87fc84f31874709861d05e20664741890912f22a6455589e7084203a423383130df60b847138ab304f20552741ce83216b0b0c4ba4e838c3a0bc40c3863502ae188c28682c312ee22fc4b789430a3a03bc21085651cf23a0c4b686fd026e3d6c36f8973061e45241ce5087a296255271dc1351c7541f601e80faa0af13542814f578ad216f47ab4fa1838207141564f7d8b7a1cbc2ef45258dd61c2a0abd10902ad0f8e26a850482af055c1ea83e28567149483e417d84de29920abc24d0c3a382486b862505660f8c7108a79033206240d5912b0c6e3e8421080e91cf21bf437d866f1c4e3fcc0ab81351efa05f409380b911fa0adc85a8281055d3df6126861d1c12435c7be90569f43275413788d69efb04c4126852d21ce0f8c71081890c4a0abc30e85b30b02438400683e59bce087a1f1c24d0c3a382487a42b394d209bc480424d8a3e0f8c126861d056643141ea851f155e42dc7d042b39d3e04c412683e30566147c1f283dd12ed0f96098824d07c60acc28f8aa91036207472d861d0c4a0f948b08ab087cb18c41f24e9b884203a42338e9b024d0ace28f881b103a396c30e8625218a2abc09190b907be0af453f811f05663e62553c011003e023a53cc1b51c4129d61bb90888ab71594077807b18490f8e74f83e28567156c1594971838a0bfc2ad849687c70934291852702620f8c7108187035625c440c91230ad60b9c7258257043925c671081ab030e3edc30e8e090a46149c29481310c46143431b83e512da45a445f8943224615742b5854f12f63d6c7e1830f14f10f9612690b71c4206ac0c381990a46149c294813108da1bec71382b71f6e188c2868801100629d447d89d7092e3d6c891830f0ada153c53b84051efa29ea1f1c24d216e1874704913b210e14a412690b70c3a382428684530c6e0f8c5508979151e2a0408581a305d6164423686fd0df21b9438383b706c20f94867890887cb114c311850d01363d6c32a830f07ca04bc2028aa687c718748678637210e14a412690b70c3a38241f184530c4614344b68969117e25c4175810f0b1a069404d846d1eb61bf437c830f0dca1c1c32a83b707ca04bc1b08a79880a25ca1f1c637210e14a412690b70c3a0bc40c381ab057a068c23686fb1c4e188c2868a7514f223ec4eb86e11eb60d84187840514f60f841f180e702a142de7a281e11bed421e1e590870c4a093485b861d1c12432e8658978a10f169c1268625216e18747049087227744ec4ba5087849a04c48b283c10c66189412690b70c3a38241788199031206ac23683bf0df60dec713908712de250c7be8972a10f0af453b89d714f603a484351658c4a42dc30e8e090a46149c8b29166a2d31e1c3c58496a2cf208441184969033205c40c8496a2cb459472d8801057a1e1a8b2c78b057a200a8b1c1c3038242c2878cd1512de03bc4a1424d8c3a433c8a3824c91db1014552424d9d3e09341ea88ec9c9b1d643ab8496849b093428f85230a4e04c430e862511da43c4726881b103a125c8b0c56b0b6539362918527026209dc3ac87571c9943ce2b59122a1e3148c29381310fae1f6c726d1230ad6125a476c51f22c23d54162915e849b147c8b0824d057e147c8b090f321e2068c29485230a4e04c4311861d0a1a1f5c50d88ed11ca1f6c50f863722363d6c24b86fb061e1c34891855d0a9e0bc40c38e4d080a285a126c51f22c243cc87883df1eaa0b140d185770dfa1b7c50f841f0ac20af45068f9906c209328b0d0e312ed457e1618954a1e743cc5544f559eaa2aba878d0f1152d45663189158a2bb16f42b085dea2b7045476e812d01aa0ebc8494fad84fa3eb28acc42308c9455e8ab827104ca245a8abca2904ce23d28a9c4fb228945362b28563149104c630e8e0902613e8e0408fa2a2930d8420251179a2a15741cf510580d208ba875cee921bb3c7478b4fbd880a063c1df4f3781d6271a623c67902a1309e2b185691589299e2b48ce093033cdc7e4497f8102445a101c56312fd04c6098835b040525fe316842303463c6a487c23517cd232e6238c26896703a40aa424d81d60e72112c43d1d9904c62598203049a243c112813111960d5c468907f126e25fc16f82e512463e5449f497f926e234483f88e30102039c212910502aa24fc3388e2705c21a8c37d89231d42088c09a860505a1232e101835711951e2604080e70f11232e25982250262080c28e86230c3a0b0c46388cd0f1e384c45d478f8c6a067c04084251d421be437d86c91c4e1c3478a8f1702aa3ab434e830f119603bc09788d3080610e4464478d85a608b2259c24d121e) (ReplayFast.packedGroup 6 0x125a63bc6411d1e164c8b04c2b8a2614ea0d9c1b318ed1ff631b87fc80b318e43014057981e0a5c615400180b2000402b5147a29a451a09fc0f501e23a2c0cb813f1e05451e523856914c1098e0e0826284a3145c78a914704a1430608a812ca13b43046ac8d79073632927fac47b1fe904460e28111022a42728a5c6230c3215128a4cf131e2a451e3688698a2270114299849b0426444a89fd09f031637d2887cd5b18ae0ca46b54dd981b237627bdc26f1ef5181e134860682ef10240bb4ce79196339a68ec4ab1a393b9e28b8ee6a017129c80549718b9625c2112c5c7044943d62d1910e86d70bec1b54d3b8a520bf487a891e99cf339c5ed8d3b0476316289dc89711420d8c446431d89ba0c7287ac01d1cb539ce20c842515ed334e0d18cd28e7f43d439f8e72a18343046558395194143061cc83971abd4116890902d003639a47464ce58c6e411465744bd897a07b25f1c63721812f6e673823d1a752f465f7820d19f507fe746902c808f011c70741f799ca07dc5ed81ff17a107de10581f717c5339610a81fd0412339268ec4a5093e347289cc4a1094e12ac6d55137897a07ba88ccd7d073632a2830c20120c143f602381b900be383a87dcbed04162f5287ace7307260e6c6ab501b801a406a77cc19f1df14396031808e978b2ef45e28bdc89bf095c26f50e3833e334a86bcf591e29334e31b84f71d6532f6669838f19793fce09b840f1fe5434e2128c549947315c2d58c5a8e7f1cfc65150cb995e3abc29c50c58c6e3aca860d04508cd311e2de8135188e178285cc6c70df542d62b48f52a13b0a1c2498de4a10f10e43014dbf834a421a6cec561083e3d4a631cc631b7e1c0c19b83331b39426678b8f5908cd421e03d9118a0ff03847cc4fe589e63f227dec4371d993ece20885249f6311bc6e74fad84de2b027cfc1a50aed3d3e38685da8a17142c75045d78e0e175c2d643458c620d127a1c5630aca24c2741c7010ff919de33b81549c8f0bc40c482b09bef188c3128fbc9a430c941998c749303109c4c04d13895a1402295c48b092214aa564c4f31b9d24ee1948cc0926f13cc7314927896a2f5a491c01b0511230e0c490d28c4f188c313861d1185247e26e8320922f1544723406180c601840cb490f9f6a0232463c90f17b9137e26f822e918b01b40cb48c39cd607ca41dc19f21f9208e25e821c8177187470480ba8f1f0564047474ba2822512353c0ef129902ee88480ba8cf3035c07d456f803603f2165c0e70cf102ee49d811b059602ec133826911a2233c35382e511761d2c46682e1011a2314741856f0102088c46480ff01de304a3a5c2e50f1e22ea353c0bb0596046c1338269119e04c43a5874d1cfe234441188bb0d4e344a411c8d30c5a1474463845905da143416f88c51f3e16f411188c30b1a3eb2353c2cb023602ec13388d104d21e3c467465b884e3ecc32d86a7048a19dc77e478f8a3a231c311878e817724ec165898901763a7c4c240bb9182046c13882750176261a165c93b1bee0b0c89c835705960b0c08d882304ce20ec49f465b9f66196c7e4483b926e18c483f842309f63a8437d870d1076238c16f8fc9124520ee49b907f22a9208e49d8df705960b0c89c891706ae24ec567893b15aa18c428e8abf026220ec41e8e7f03423d3c28c811b0c461434284842309f63a8437c86c906860c44565910313e225c469042cb9bee24ec08d862505ca0b0c89c851d104641fc16589f1122e2afc03c80e71e9e116484f818905c22aec1748135029a19c432a810b02122b2455b8dfd01c20efa165c2c30236099c49d8df722721474493809d05ca238c2868625213e06241708923026a088c48f82b1055e076413d82ca904724ec6fb82c306ae44e22b7c11b0262150441188cb0ade42646f342cb84a63d0c1654e1f88a6387c84046798b76106c09b86789f3f18747cf82f103560b9a7cfc61d0c4a0a041788189055d325e6448239192d3ae62138eb91f61393611c8c449bef24ec6fb4d2192762b5408d8131158a309c2be8e4d05be3a0c6a58235046e34847218c869d07137c1164e4d81fe03ac6704df78c3a433c6fb4e1589ea080a6fbc2c32181344e74f88cc8f13158c3c44d0b8116232a354c19f026a446c35482ca9a0700fc6f74aa184ae37da4bfc63512fd2a1e1218235193925fe0d184251d7225fa53ac4250e4925c621d8a749277442428f811b12e22a1c49d90b7218d2a1e54389710a3e046c16188cf04e242dc4b049718a3e046c139827512e243ec85b891e92e325c4543c11b0a3e431a4b8c2c3216e438a4b6c2bd0f411a260c582f086271d5413a87f484f3342c89b424d9a0624ea0e5d13f04e609d447b41579a261a2208dc131049a09e40ab811b0a3614641ea8e2103121894891821906260abc0e58e210356061c891856b043a0b9c0f98f9f1c95072e10c849703960872189c5510b02125c01190e0823709e41ee815706b6046a135c631083e3c6a08dc24d210e046c12682b704d5046e12681570626146c13c861d0c4a046c2a885b282af09e41ee815691db0b84542415782ae0f5413c415782ae25dc13c81311c42061c0c481ab11da0adc53f48ed8c46189c30e862505620abc7358977152e2794074881d1036188c30e8625079616cc54f83810aa2125c2c080ff09ba17fc20a88ec9047)))) (q (q (ReplayFast.packedGroup 6 0x3a7c4db89a311a20a940ba85bd13360b7c7b4895082eb05e4051825f044226f44db89791ed225444d5872f0d463b440ba82d108b90a9674f89b7137a1bec38682a512a21a7c4bc89ab937a18c427d84230bc11a7e2de845d85be266a152c6fb0e1a1be435186fd0d3e05e44d188d10146097c11089bd1d3e26dc31884271e0a266c4bc84fb1ece17844d98149135605e4051826103b206c430585bb136611740cb8107054a264c7a28963219e09cc32389b8935726f44bc8e9f136e109c37d8e27051e44724d1ce9f136e06944de897904ea09c44dc89631346254416f8f951335268e4de814b1ed238a44de897912a2109c0598e57216e191c0bc906b1dfa05544d9899b1c2203bc4d589ad134616947fb8e909347117421381790aa6268a4d6c42706ea268e771830f1ed242e46f0479584ea25e20bcc79502f126761c380ff213905e60bc89b70a3e26e428689a305ca0b7c4de899b12f202ec31785bd09ea41ec38c870d0bba15a44ce49a38a52268c468809b0a3e26e40bc89b70a1a25440ce80bb1caa02fc3338e27131e26f4170899b0dde26761e889aa931f18bc806479582f20d644db46ef885638ea36ec4ad0a0905e636e89bd0176147c4dc8529134618dc311850d12f241ec27a87210e321c04368870d1ed23e1c4a889b305be266c7e484071d9a0c3c1a181791d651b3e18885c102763ba41f686ef02f21b3c1a146dd8dba0b944a846dd884a25e40cf80bb0a3e26e428684f717c50b3611082cc81871b6c080810302523a5a05ec0bd02f2030a350c2eb021219ca1cfcea1073e1b7437d43ed9d423cb41f645a9864e1a822bbc795235223242bb895d12de09c42d4894900f226744d389ad084e02342288c548f2b46a4464857712ba25bc2d4894900f203fc3ca898f1c8a07440e7847f09620034870821518bd263e8d488c90aee25744b781c904e216a471589488f2b25bc2bb895d039216a48d488c904e2252403c87951c8a2eca3cad1a9119215dc4ae896f04e22f522bbc96f131e26a42bb89ab0c8638840c585a923521e543cb808d235e260c748913f1d56078c63b911f206146be4ce89a70b52252421291a9119201e44c789a90aee26ac04c82671eee31544d685ff0c023d7e8918558931f25bc8d488c90b52252403c898f130626744d384251ee5263e4c789a7133b15dc1ec89aa931f46a446482750b52252403c819d09ee10947198f2917c61bec4ce850d0d8e02bc19e830f069515de8d488c90aee26a44b785a91292263c4d389a5884a3b0a4c7c577135246a4464896f04ea16a44a48079033a263c27b895d098a14e4390866b017e026c1a6899c931f46a42d4808d0aee26a431991a9119225bc13a85a9129201e40ce84f71e16260c85b8c590a0e17f407f860105c2316c60a8c55052e10646258f5f134915de1ab91a90b5223244a4896f00f206744d385770dfe04744c782711e560d3c4ce498f8b5225244d391a9119225bc03c819d0aee1bfc08e91ad1306263c4ae51ad84ce026405f51ab852e33f24c7d0b7131d3f963178fe48e6b1cd438e907aa35306c471089ab234a26b44b781b10b5225241788e9f0c8e269c8a089a8a34f391470551a58c7e433a2d4c1ab0b5238844d551a3814642c412f81970a4e30ca4cbc47b090e16022d4c5a9131f0ae44c745a992de0b944d685630c5a06ac1788e9f05be191c4d389971352114c17485bd09ea177439a870d0e3a0b044ae90b713061454134870b0b5214da791c6371e4523161158069118940e613785150c6e40e43fe4f118c6e3c443fe4ef1833a3bc28d0d1951e35467e64185ab190d467626c8322a337124424185088a9b071c646854ca333129424f84a91ba1465e27b84fb16013e467c88aaf09f62c4a8cac48f09021402131c1c304c5464e73f85449e3711bc63140478372011a6c4c0b92225151e3188f1a86e303341c9854706e132c66c48cb5071e32c26c4c39b072236228c8c96101ce273a8c4c6470a891d0621387408827104c388457583120bc22b6c5750ada125a75dc19f1d75051e0a3918885f3172c17c8402a31f039c4fc518d88a23f027e3cb9d07222e027a0cf411f8d462e24184950af10be617e84ad05f146260a28024832b06541df5187832210128c2c5c708093b8e0a48ee28b97172c2e78496a30700bc751c4a91d4546060378322a2ff003c01080fc8adf002c2b7517d97ae2d9217cc4d9092d017e22c845500be134c17c517b890a14128bcc0d5020139be1d48e6e9d470e3c1828ea322ef115422b854706d93f8622c84571fc145d6751917388aa115c066836e8d1b011418441398d0e380a02ec68d00ba089c09c864a9ffb12dc02186af1ffa37a40ef4f2fa2363cbc1dc4251813a0942159c56b0ae20aca8b8c5990c5140ae038902a8b2f165c2d94cf199e2090411a8c48a033003480c4dd5801e00740454cff9baa07ca656c48f09021422646cc8d053e0a5465644e385b6138a646cc8d052e33fa8b2c51f1bea459412e516f8aaa0a122abc5571122159445c45578ad2158c44740ab84ba097c05581f08aa7155c2a98628a2db37b4804516ba05a37ac053825ea2cb029c118516189ae14222a6ccc30526360a2a5c54d0a9618a28aac19d00f2054a8a6c4b10b0117262e482dc9ea318c420f85690b7a3d442324ea7813a3a9a747c5950b26) (q (ReplayFast.packedGroup 6 0x21cc22087bc97b70d4c2804bc580f63dca3f0c3111a710a8e13d81d905461f84533c5990559214e087883086e7115c22a8372903b008c0089002902312ac0db480b880e108c20588b91efe228a403c8551f32226a3fdc4e917b50bae17582ed10551cd620590ea8d130bf417f918488870b4c0e442cb9e3a3e1c3e9410f8596043c5538e0a886710d47bf42cb821e0b2c78282e50926120400f848f05fe3edc2bd82df04623b047628f5501760ed42ab8fea859705c4705410f8d12043c16584330e6a3d3400f801108861fd604587e985fa46823d4c08719cd1cd639a8e2105721f3a39ac1af0e6910ce2198fcd0e6b0adc3c044338c8e120424782e51d610c4e0d0804f1c810b2e087868908660b2c189873503561204247909f0a0612040088de70926008c00f848f02e20b7c118828919ce200c0e4878a8e6b1e040d7909f0f9a1f4c20387b11ca611bc3e44313859618fc1728e090f010b2e16582c306260b9415f87a88a170b943e742cb85860c4c16582bf0ff50c4e85b87b52172214a165c433080e3d14165804f0fd21ea43ed81ab213e0b7c18987f50fca18bc289873522390b2e24080111bce007c24782bf0f521f6c0d5909f02e20b7c28187f5046213d45e2410f8d12299c08741c9835e04546bf82ae82a704547ae410f886606747a284930902123c24482ff02a6202c41384590136072485b880305d60b2c40c8f690df21c1428586a10caa1e2c083810f1c12204430d83be8a170bf417f8137026a205477188068597209c0a584930902123c24482fd05fe3bfc53c82e722d2459c77182cb102907262198153080e01ec3ed8f451016026c413819d092612042478489039209dc40e8357103218c4285804f1f9a1e2a0e4cf451016026c413819d0926120424784891ef220641ab881d0a26263a0a9c1530c8e12042478eb082a710cc03c814b003e004404384071e8a12042478503039242dc0a9827509ee31620a9c07902960bf417f887f116e21440a988a11dc60b9a0a9c2eb013611640ce813702a619c471386550df604247dd87a11dfe22aa0e4c4330296007c00880871d121204247850300f23d6413a8c2918b213d40e487fa9eb33d643fa4a6794ce1a2277ec50519cd299e5338efd1e993a96752906a9dfb18fc3008e909d930bfc084810b109b21347cc889494cf052c00f801106ae0224240848f05fa141478d4759862221ca219cefd0ee20d5c7a287650902007c24780110eb210cc3a8844305be05c42848a6688671d64240801f091e00440a5808708661dec170860114cf08c46f38ce6886700440a587590eea124c0118481091e175427a84330a061d9c081858101de299a219c4331d921db277ecefd0eea191c7e9907f1d221804173507fa0fe1bec7e9875105fe0bf4771876d05c21dec3189080a0ff3f4c3a8875905fe0bf4771876d026e101c713907e9dfb3f4c3a8819f080e18dc75086fb1c4e1d6477e876105fe0bf4771876d026e101c83f4efd880e3bf288ec4f51f91430609a8f6a8ed31d747cc87689dfb020477e507f81023ab27e9d07f21723f4c3bb50b98356388283fc1ab20fe38843bb507fa16e0b043aa4fd385721d72344cfd30d11403680688ad0c6e22ca806c6330c6a22aa7aac481091e0bf40b58f549fa70b947e94feb85fa0bfc84e8d6f1af235cc1f088889fa7120400f848f0022022c2848ecc8d13007c00880890d113e1e7c388b09f2b1ed47cc87c09f0f103c45346899d9a12042478cad0a0a18fc170801f091e08c43448eaa9eff0bf417f90329ecf144c8624f5983923dfa7aac50318c53c7678e841b084e227a78ec7c9081a1f12765cecb1e3a1ab2615c16b07691b3e20586ce886f10dc78246b981360ca419a8ecb0d7230aa7a6c35f1e8b14a417e80af06953cb61118eb29e0b050c7a64ef5885210444534ecd85fa318a759cf2b1dde3c4a74bc2fd0132026c74b4df1815e37c2443c8451f32221a74bc8731be220c272bc599055e06247104d8b88f6121c8c9429799b2362c14b8dce8beb13cc5f14141834e05021fcc62907f2395a2f6c5f50bda18a2731c6351b7d395e2a983829cab14146314e2b857229f2708c19f081e3a024fbc40b084a10744fb4de1884e067c7314c8d8846107452447f18fd610743f8454d991a15326c4c4d509ae18a26c0c4ab1de909ae2b4826a849b09347aa4d7f8c360bc269ece5b092e136c12f4d1da27a03bc4a74d0f88fa3faa62fd1391a3a343c24d8d0c98bb15ac2b8849697e7062c12f4ab7856e2ada5eac13120ad01a626d8068937b029404f83209373423c04740698cfa08b40348260936f028c13049b39eb21ff24d6c11b0a8926ae6a88293195515362a68d108cf735f462d823f1a79194e0d790c086cb011425a82fb0052126c0dd805b09a219fc33d86bb0ca60d941864795866a35346c083351afe268c5f943a7874e1e524d1c0291b110fd627083f50645266e0358349063d0fde1fb815d0891234632690228f2b153c1f783828e5b0784130469f8ac617922cdd07f1bf9117e23e848d0b011176106872c82f30fbc7e9417582f226e422e90cf0c7e05d222ec79511a109f622f859a82f30d6c4bc88d104e2258c0bc81750c760b941ab89b7216e0b842a28993133609f472b89510c7605e4300808d084a31740c6916e854b108c7314175937a) (ReplayFast.packedGroup 6 0x15e4112801f0022177c444855b0cee1d640d980888eb30bf43f48c7306a61d6233bc07300f61fa41ae87668ab71a84112862d026a10fc445819f13023ae427480730ab5177e31682fd05fe15846e08dcb1b52177c19483910cee1cda350c365029610fc385844f0eca0ba41128f5d114e17043bb88b10c6a3ac470f86f90a1a1ba477488851d821a823bbc43f1122229c0a5802300220bfc1ed80fd0f4a03a420a8771878e226a3b4c3db0f491d96217842b11211c2e38583650eca007c008814b01120d5c3f4476586b21c2e0a58365087e007c00882fd08a237242da86a10e16023c631470b8902123c1ad85008d43007c008814b0112156c274813506ca089421f86a1111622c43b8842b0c5a15847a046a1826a18d40cf8dbf13021dea2adc43f06ca052c2288ecc86cb0d9417f8de3154e156c1b290ab0d11156e1b28f7f080e1a2409782ff1bc610cc17482250ab61f243a88635034a3a843828fa30d421c2c3c046a188a60bfc70e86a11f291c2e21f80110046040c738455b8e16007c1b2801105fe378c0448689025e10cc112843f0926008c240857f0206156c88087708e170d94344812f0866089421f888b1cc61d9a1b2c76906ca10fc385877706b20d3400f80110296022420c82ff10e61d9403d846f0f320d8c63d47778ed21c2c20c8365087e0c441ac814b0046007c00882fd011211bc1ed8c7301fa01ec3bb87668e171da421f879108221c2a3c8c76906ca043c17287b321d61e423ccc34d078e21d23c8c34d0f791dde17e82ff1b3236d41c88cca8b7f089421f82ff0b7d149628985248ed31da445083650592007c2478777102a08c427b879104461cd23c8c2fd1a851dde3b48481091e14123b4c35706cb08941b2889f102a18d488582e50f891d6e3ad8735821e20d21b2c225087e124c011848100220bfc1b2863508161cd417284490afe040c894475b834a3e7c03e86ff023a46b239ac80f22161c2e17287be86cb0d9421f888b021e20dc20890eb069e21ea30bc363228516fe2c5858d110d0d9639a824f844a10fc17f87990eee3d14127888d1156228441c877502ee114c09d8099034a225c7cf8f990e0a214435083cd0f41093e3cc87771e8a40341748225087e093c22a85c106ca213444588371afe1dc430b870b08220264137811d0e3a1bac29d8ed50e220cbc44a80bf079a06843ce43658276170422a8f45201a0ba4112843f05fa102c23287050e020d94384850d0a2a0d2c418875b012605dc0d28f5910661a841e6879086cb162c2c68f590cb21da2127c2e9044a10fc17e82ff1112227c41a87a30eda10742298465013209bc81c8515034a3dcc37c86ff17c61a54383811d065e0cd412785bf018236541b28d968f330d041af473586a21ddc172810f201a1cd42898799113e1f1488588148e6b22ac450873510711e8e17f858b0b1a3d523ccc6cf05d2089421f884d1f66222a3bbd00d05d2089421f887310f621fc43b845302ee10242e0884308ca163438087090a2a043c4174225887e0bf444787a3115a10743bb87cf107a22cc65786f90df61ba4386879910da3f941124799907a1e8c21f82fd05fe3b8c44084470f31220617187ce844b22e411288a31dd20d44440483d86b61dda3e7c77706b61f3c77d88a3026e20f43d188ad087e223c20e8eba9df70bf417f8ee31df53aee8068eba9df721b441e87a3115a1f3c0cf843f111e107477d483d8f9e124c240848f091202048b347778eee123c24084930912459c3d188ad087e223c20e81a508ce1bfc08e807d235a043c41e4ded817646226e4c2fd05fe101481483fc98570cbc79548999bda407a405c2750a751e8e1ab87a28f3310fc24984810f311e8e21f888f092612041a6888108de0f1c44c87a311463dfc3ccc5790f311e8e17e82ff1f951e66459843f111e0bfc45c9195085213cc285cdc91b4e0e3c6e7443f887e400c21f911d0eee142c440810f107a0f5c3d181a118561e64451880b2131142e231850b069e4032285c43f07ae1e8c88e8777034211b421f911d0eee30ac89c888110163e1c03d850a9f0f10fc88e8777021e20f47b98f86a2731be4364843f021e20f461587991e2e228a88ed1a51855420631f8e08887f0f5c21f4ec185fa3b02758c635210134e63e48eb10ee204dc69c86549f47026c04c87bd1e8a1eca3ccc4391efd10fe61582e5058630ac21f802300220bf417f80fb0f020ed43cc879d154e17f478d47999efe1e6409b86350c7e433c6df874c887f0b0c61584930902123c2448445087e10e43c0879d0f3218d47d19168a0ff066c0d087509ebb0bfc2c58f5c9e230694788500387a222b2615c3d7092612042478489200612040088c2b1bce007c247810f045e12040088509011e339a615c48103560f5c249857b1856007c247810f045e12040088de70926122417886470a06339c801c78b0586459a615c2ff02e230aa396c0a30e593fae30d8ed2909b0bfc2c5858d1099224e22b8455112534e604d80991a713f4e240848f05fa14247ddcaa71e35210e17f88431f3221d23b4c2ff0ed13e1e1a788b2900f0bfc0858109100d3d762c688069eb30bfc4158f9910653d564498f9910913d3e7a786fa9e9b043c3c84f239e461c8278ec1f104c13b06052834a9d630bb4720c10f106d35fe28985151a7321ec7a288368883))) (q (q (ReplayFast.packedGroup 6 0x3b8c21f8107051644ea083c177020e225c145822486030b8c223428b85fe3e6442883cd12d9041e0bb830111564034145815305fe0bf400c886b1dc6228420882250b160c1c23286e10dfa1e8437286df076e0e7408380e31a310c1e2b082e3116d0c060bb8301069a21fa180c17705fe0bf400c886b1dc6228421f8311060e054c0bb82ff05fa00644358ee3114210442378db48517054c0bb82ff05fa00644358ee311421044112843f0f9a04dc18088ab051621fc18883c72276225c1f486ed0dca0f6c7d787a0851705dc18088ab05fe0bf400c886b1dc6054c21f8355003e0044044846f114210441458307878e44ea180c17705fe0bf400c886b1dc622843e6813702a61044112843f003e004423186351cf2112437c86c9021e20e478b887f06a202243ba828b00f631941c8872485931d9421485250fa50a2e17e82ff1b6a36841948c7a82ef054c00c828b02ee0b241838f7f10c6104418085fd06290b260bb828b02a60064112843f092612042bc9195059221c2183c40702ee0a2c0a982ff0bfe1cfc1ae82e5087e008c008830686bb038c112863300320bfc2198de30d12219c3dc812f030e0644392807300f603243b041778516104c1ae82ff05fa3b8c21f817705c61122209c35d05fe0bf47718153087e124c2408579088e113c39f816d0fd10d7617f82fd1dc6054c21f849309020d742bc8ef506290d760a9843f092612042bf82ff05fa3b8c18a817705e50c5617f8d791ae20e3c6ac430788920f6c07e430185fa0b3e6bb85a91ad10b262b084f31af90a2e0a98019044a10fc249848105fa0bfc145858b0b1a0c0477187a3059e3bd42bc91951eba158427982c91b8e36bc18a8446859f089414580190b161634183880300320c1c167430185fe217c7cc884085170bf417f8e9f05160c041ae83659dc6378c344812f00321ee40a9910104490d761458e9f087e120424782fd05ca2a9c2248e54860f09a408782e110590c062498481091e122440c82691c810bce20e8411113d0a2e74f82250c66054c21f849309020bf417f8579232a0a2c7718ef5088e0b2445884650dfa1c9c17985330aae16b2179c2ff0a150b262b08ac88517124c240843f0af20894319815300320bf44338871084615842798dc71b5e373c11984470b6a37220d9cda518ce0cb46cd41778902123c17e82e30a0a3eea0a9c43f02a6224400c82e110b9054e21f801910ba054c16f87be82a7054c21f801910ba124c24085d50af205dc17f82fd1dc6222420b801f0022052c22786770eb202241ae91950aae373a0a9c43f003221742ea82ff05fa3b8c2238493090210fc2ea857905fe0bf400c885d1dc6222420b855702a505de27d880e803310fc0bb8019051606cc2798357111906ce0bb8019087e06cc3df828b086e222420b84550b7e089431685bd092612041b2857905d2007c008855702a6176c39b872f0d561c1c774850d08820d4c76087f485170d9421f8493090215e40d98177044a18b400c85571116108c3df815305160b246568dae85930bf4274817106050a2e2de82fd0466093c0b88c78849f0bf46568dc68467108c1938f4f22b1054e240848f05fa104a00cc1770926120421f83650af20b2411280230032007c24782f309120bf417f85610852054c145810f046607cc127843f06020d942288177044a158424984810af20bf40b88cad060742a463c8d9f065e31aa180c22506ca05dc0a982c90046124c14584290ac2120421f85790032007c24782f309120bf417f810f046607cc237824f9b82372c6d48db31b1a351c6968549019e0c0418184bb09a643f20a9c177085208942b08493090210fc1b285790046004417f824f02a63c14081c1031ced054e237824f05fe3e6421f8365004637240a983de849f0bfc7cc8177085208942b08493090210fc1b28579049e162c2c385890f461d24183846f088d0c56240848f06220c9c4218bdb1f610c1e17982fd1b8236a46d98311062a0c047ff8306849f05dc21482250ac2124c240843f06ca15e424782fd049e104e6e08da9064e14246e7424f85fe3e640bb82250926120421f83650af2113c223824f02e21fa2127c893085218b42de82e906a6093c43b84130e0e145c39a44138ac218b47be424f88521584316824f10ea3ba4374872f22b9093e21485bd05fa0bfc1b184131b4636ec37483270e5e176a0bbc36505fe093c7cc889b03661f4c112843f112214942ad88a702ee1c441b188b10dda1b947d787688ab70d9421f889103661f4c29282ff049e3e6444d84570ab608947ae82e9086e1a8445888850c6a1c2a292c4071e0a3bd2127c1b306ca1f4c21f8891049e22c421b8ef506ca06cc3e9824f116210dc4538225087e224442a834d110a3d7477486ed0dca185a204c2e90c661492127c36503661f4c2ad82251eba10fc44882e908a6118c31a8771114e10240bb889b0bbe1be4383850d0eee2214760834f049d1dde20481771136177c88386f88ee3089431a845306ca06cc3e9855b1eba0ba478286a1080e2214385c4650df21c1c28b810f107d1a861b281b30fa63c141128437116218d422984070ab63d741748f45107e119437c8707069e145445b46178c2e1dc22efc46903460f343d2455b85fa0bfc2da85c1204a229a0d9c6a10b7a0d940a5843f0e16113c3b284930902) (ReplayFast.packedGroup 6 0x96c01087490f5a19ac34c8ea704321f5c0ed8801060e03ec3c380e7009e2f0a335c66b00f63caa3a4c25b044601f4759473585863fb2388c7110e5f06ac84f4315862a2002388c2eb04b61dcc38887cb0e16096c43e88a905ca22d431882df103621a41118f131d061a62388c77305d622a443e87110e5622d412d82e1103621a403c8f2c8e5701ec7bc47118ee6096c385c26710350b2e61482cb1895113e86e844e85d71c2c1ab82ea8e170d5c40d46eda3363c6a370c6070ebd1aae30388648d4312b481f46898c6e3b1a33bc4231c65139609e817280e301c4272822e815b02b40124671834a367232dcf1f0191187e041808509a50fb609b819f07d9185e0d28e348beb3ffc18545e58c3e18740cb8dd7022a134c84781f280c7018c3c744cd8752324a265c4230be911ce2668473099500460088d3c8bc7004462e45e18022362a2b6c0110ad90be600882f88b9700442e541478022051a09ec0110279177e0088c768b7f0044747413f802204fa159c01105651626008906e8b0f00447df457980223c0a2bac0111c2d156e0088e5a8aaf004473f4525802238c2285c0111c49045e008811689a700446f2411980220462012c0110049125e0088496897744bc87f448f891e377a249cc13053e312202bc0571869123e1208243190d12268d58cf2890307140df81c1053e338a206c62f0819113e20b87e083fb07f47fe444b8b8e421a220c03b102110fe84d825a886f019427144338022092c12d8e8a882b067c740441383363a6a206c26f1e49102601d872a87cb18c432d43e18c623e921e9c54f1cd90f0e2158e72827704ec7a4436580fa13dc39141038c6e040a1aec365084e0d721b2c7c3081a1f1a1aec41b11390d560a1843b1d690c5615c8820860f07140e08e7c855b18c4236425b855a07040e190b104b50bfe0df81c103ed098e0df801d0386003c3d4425b855a098c12d835f0382070c39942fd89ee13cc4124263815e14a4131425b89060ab40e08f4b03861ccc7e7862304b6064424a8d3b038a0b7417e846f05fd0c061888eca85ff125401081bf0382100c1e883db078e0e0c8bf81f704361fbc3f587ed0f062fd43d342fd8c4606fc0e08fbd07a20f1c1ec81f704361fbc3f587ed0fee1f9c3f187f30822162c20442f3995233ec1498d4e85d712442418505037e070c6ea8ce685c706fc0e18ce685970a4c0a642ad855a08643ee42ad855a0ad441442ad838a0704155c2ad0556186c2ba42258c5e13d42ee414982920892164c5e50c0a178a158c529123d0a8e2d785b10c510a2e0338ed8849f15042a1854a846712ac24f8cf8844b07140e185d305b905de21385e082a710141ff85c708a1043e6288d55066a35b2083c4a90609040e0d28f0a803315d4083401180323edc00c83dd0022054c3ce874d02061e843c58f111e99040e008801907aa1e5c0a9879d034a124c240848f09120d3c3c9841d0136119c37f811d021e040c05f410f80221e2c1338f4c820701f48b440238c8216ca008c2250021007e03c8223187d0046240801107ca05dc081801f091e08c43aa87db021e1f9400c849300463a1c3ef822304ce348c15182891a6505de0fa8e89021e3a1c0fb415387b20062083c5990561040e00c82df02a60b8417f82fd1dc6048c0118481003e004407d8de702061efc3d88fb720fe021c0bb829d1fa61f143e985bb0596041a0bbc0191f6e1d443e287d300fa16ec00c82fd05fe303c60e8c1b05360f4c1f081079ea61f22081c2ff05fa3b8c08782e105be054c0bb8f991126004400f8123004603ec0cd80e7044a021c08381370206201c41f88270ef60bb404c80790caa19c40a64107906a1db440a826700f23052081c19b026e106c7b586711c4e1bec78381031fa63b22081c0191a720f4c0818767020e1952112cfb7003105de0bb82b703360bac00c8855108a2124415841b0786115409b88471ed6042c3388fb70caa02643ae4177856e1ed20a9c023070e048c00880fd05c20bfc17e8ee3092612042c081531f3203ac0bb87d30f8a1f042b4836319a905de0118387002203f424984810b020bfc0bb88a71136113c20a4177870e3d1c237844a82a70adc2498023050e0b841c384810b02048c00880fd10aa1ed42b480e9196a0a346f38c98820f024c74b410385da214a00cc153087e041c0bb81070206054c00c8225087e124c24082fd05fe08cc2bc828b088e114477188710ac2093c6dd8d9f18f20e440b68cd08467040c0a9843f0926120417e82ff0afe0a2c1198d971b3e0e4c40e8cb88467054c0818481092610fc2bf828b05fa0bfc1648dbb073633241198c71066a18046dc42c985fa0e3c1c88cd104661804181428b85fa0bfc6cc8db5071e3702119c16d154d040e081810786ae041a081c153087e040c0bbc40705e63dfc164410380320bf417f81031dc6219c0bb82ff05fa0d920bbc22500320bfc17e81031dc6219c31a84650df61c340838153087e372443885b50c32188c2b085db09d21512081c107069e006421f81770516216443b8301044a18d40a9843f092612040818579110a15842dd82331b51040e00c885902a6089421f84930046120400882ff0afe1594171810286030c04224428b8622041c145835b0ed90a2e18882250eb620520bbc89f062221ea083c22502ee0bfc17e801910d6)) (q (ReplayFast.packedGroup 6 0x16fc2d94575825204ac0cb43e5946e289c4e78a5707ca297a2afc5750abe14223b4cedb1bcd1d9e5f381dd1a7d093e5de8c83187631a40eec24f04d20772037c06f20591d9687290aa8eab149c3aa4763895e411a3b0c47b03e11d7e79386f68ebb18ec2a28131017643cc2ab4495892a0aa42ba84968eb70f041de815308911d660988e42827b07c409e8117032d1d5e31086190b65018e06380628eab189430e81310176135482b85e30b651d4e754835e849f077413a906080c700f4127806300951d4625687fe8e9f13fc31d818d0bce1d2220dc5bf08351d361a5835e83bb010c25b8213005e127c0ee84c704ce43423a4c43f092d1c4606a802489131c4424447478e8e03ac07788ba8e8f232407388dc8e8b0a6414e8cfc8e3f33f46ee8d7c8e2f30bc7c58cf68e230a7c4d5470b848608e4675423d99ee34dc11e8d768ddf08d460946ed89b61e32370c2f705f63582143c495050d1b6e2e584028d57435c7b446a583163baa34bc1ad0146065a18dc31b0b9e461c1a5466b8df6389c7b546678ac210b4164404b809601240cb437f87520dfa332c215005519862548e948c7b006c080462982b2065a1d9c3b31fad17b62f6862919aa0e5465d462987120e2c66145ed997a336a2e4c5990b651716190831f09c21002127c0c7090106360c6824e8547063415145c1831a43622bac18d1b110fe60c683f8828306340a0455f831a17b2061c18d018515560c688c48aa706348d1454b831a420a09fc18d027d01860c680608a5706342a94525831a152a27cc18d19fd13be0c69170899f063484844b9831a421224ac18d0aa9120e0c68f84890306342ba40df831a037a22dc18d0b8910fe0c68e6a88370634292440f831a1b6a1f6c18d0c51065e0c6819687a73ea410790fa86bb193c8044345826e384218bd05b08fa390a18ac00903dd0c3649c8a5b04e22ab2183c09b0a2613d433042eb8dfe047402342e39fee07c2168c48d08fe1412165ca5b0ac62962152c00920290a562058e3282ef18bc27a817684c7059c6f741db861a085444c41b589f6069415240ed80f23dd200bc3371ab9003e00b800f037e070410c81f70ea5003e00780ed043206fc0e081f70fed03b60da80ed04b602640ed8263060e213c28a863307b6212c0d2836484c703b40ed825b05861e7c74f8f110f35076e400830705861e1a0dac1b504b503b612d81b50542003c0768dd503b601f418a41db838a06fc010cc2918960a5462d400f81da071401081bf0906007424881c3001e41cc10c81db05ca021c07d8bc11dfa1e1c02787d683b706fc0e081f7043241cc076825b0fe61fe413783d50f06008400787eb020215a40758caa836b09bc3854017869e005a076c017069e086407685fd05ca098c09dc2ff0fad03b610c82ff04b6120c24887f30ff2140c3eb860704c60b7c3f14047834a02fa00fc6370a79005e00f801701da26cc076801f008e04ec75f801704b618dc05887211eca0cac1978f72829310945e2413b84b6220c17282e110121eec778885681db011c00f801704b61d8c3bc82e505c21d3c3ab875f033e09a41118f130d321c0488d4047803e005c076825b008e1d3c7b486ff0e3a1c7c3ab40ed803e005c12d826f0a2a069426540b18e021ff200bc0b1002e007c076825b115e1f1c16f86ab102d03b6058801d09220c846ea86ec8163096c058801f04de005c125852d0a56125401082e505c218fc3e387bb0f5a1edc22d813b04461f0c8a485c7086a0c3c31483fd07760f4473440b1802e007c3a7804705ca1de2023c25b05be1b843ab401784b6092c00f852d0a56007400b80b1008e03b43b1876f0ebe1d5c09a845b04b61454134860704461de48a48f130c7a0c3c34b86950d4a1c5c16886050b6a170429d876b036a13a421a83fd0c52180c1dd83d281db007c023801d0296003c043819d04b60264137807b017e199c713852d0906124428282e3100a205c37783d1101902766558c9f052a322a023c047013a0b84412409d803e011c04e819d04b609bc0a48079235a199433386c91c4e03b44418f17114903b600e814b001e021c0e281bf0386172409782ca813b0b843bc4047803e052412d8f7b0c5e096c3b587570b76106c27a8e990e3d007e04e801f0e220bac12d8047102e21943e3807902920b840ce91ad113a22bc333813706ba03967139154808f0074388800f010e096c04e801f037e070c0d280470f5a1edc133814905c21f0c3e887fb1f2d011e0d2825b008e039403c91ad0cca199c08e86c91c4e1bfc7b480ed10ae21bc4308f15061e10942e38ead02aa04bc07784030872216a076c14905c22292072c8050292204a023c1a508a6096c04c82ed026e103c072880510121d1c1708517104a3da43188f970b760d147e186f907da384426787070ace011a072c1a504b601e475291ac813b007c38882eb04b60bb43a787630e8a1dbc3af819f08b2027428b81490ed604dc207875705c21de47b486311f2e16ec1a28fc30df20fb470884f909de1c1c023c55f09020c5c07680e50972011a00fc01f043210fa00fc01f0e220bac12d874f0ec61dbc3ab819f026a088c78986990d2e1c043528f010c0a11b200fc71105d6096c00f8879102e1f1c111819d00f23c4c77791ac803f0074388800f010e076c12d81c30f76007c40441db801e) (ReplayFast.packedGroup 6 0x12341e685a507da3ee43528f1c84b302340bac22900c641cc05d80a304c2469c0328527086e015c1a883591e3e37ac3d481f10c7e11ec243820f0af60f5c2288cef0486451c3c8406380ae05d412c80bb231205d403182598c86395c2e48e2104b20b4c0d585eb05cd018e0318e0b00ae08a412682ef05760a4c0e582790c9209c413985a3119d192613c81cb0f66168e85181d10ac6039c25890f685df08a40318e0b00ae3e746f982130f66098e161824c82eb018c7058057045205d43218e9104c50a4e16f829285770b84149c1cf03a2002c81e426384c609c413988cf05762472131c7b70f6505d605d9189218d018e21b806302ea09663218e21154213ba0bac22902ea015c05d9189049a391474f820f0f661e8468f863508da1bec386808d05ca1a740e541758496096c1148065014606c40318fb7017609847b881e902ea04f6042813c82eb08a48d38fb7219e18fc315820f1d3e0d6c039825912c205d44b2895f2282250212cc12104b227343c48a5884b344344e78e1513a104861618a6080c7015c0908063031609648c48e21218d095e31f82f080c7018c0908065121d04860318d8f00ca028c0d882611f6a065c05d901b1e3e0f2c0904063886e01cc02b822904aa095c8c480631c8a098c00487a905de18fc324820f0526072c3d087b3221a09e2131cdef04c60a4a031c255086e08a40d8829300c6190c78f87a880c708a412a81b100c60a4e16f815f20ee065c2428c3280c708a48d3805718be095403183511bd6433c31f820f1d3e06c480d8f1f05ce07c416982d908f6121c0cb857b02420ef43ad82928a4f092c12d815f010a1a5a291c4f7214d01b60e781d100121d82034c5270a45015e11484db00da015c2fb85ef0c0217f417082e51cc219f4201800b0026006c3b982d1205e438409883ed00d21ea472b81c90b463a7c07d83e1870a1e2a16dd01b20f9015e283872f1f9a136c28484ad095e0b9c16982db041e141c28f864704520d6c1ab84e90f7213bc3de805704d7257c15b8a2c80af02343e181a500ae09ac1ea89c680af01e441d83e101c60a7c02b47c3917a23543e0c08122191ef64b282b714651ee6283822906b60d5c274830d0f721eec0ba8a59220627423ddc2c312be45144a0430d93a60c344b2897f14c11ee647888d5228a23d23dbc7b704ea0adc51747b7856e23a23d9c8bd04ea25823b9c24b04b6147c27f877322c91ea621f81f08f4323c413a8a568ee70fb421f859d03e108a611487730f373aac0c5909e8f1f44cc674470b8e160e641cb8daf04863442385c70b0f1e373a377c6ef181d167e1cb85ec8a9b17b41cd8e7685271e6c2a68c910bda0a4c658427d84fa167c24b4781992a153479c84728ef312341184777834609aa3b9c2290a3e087c8c484af0ee60b843bc8de68ee7147c8c484af20611d565e08c95222a323a20dc51f0496096c27f841a8ea732442f682410f661e0463545d18a560ed2114c21f045217443aa8e9f0ea51d6601f808a8eab028c76287591fcd1746114821f0496096c85b821d03c6174471081870316097c09891230ab6148c72582e68ba3168405d825f0322062c17886190c7e0b9c16e90c70d4a17061eb804120cd16868848ec48a47092c12d80bb0a46165e2f191228b2716ac0ed44e38ba2125a114c21f045242e416f82e50b261e4c73090b70b42382c27145938962343c8258de689c7431c1eb8777060507763d081dd048a1ee46e841dd98d632140ee8bbe845308a410e435d98d22ef4641835d18dd08a612b821f216e1eec11484b11bce002c27182a3218e382431f8e928453087c12b87bb1a0642dc2d081f50b26091411485970b4e41cc1ea877319c21edc5e6849d005202e466280811cce0adc46d4597848a42dc2d090c71c1218fc1eb82e70eee0b4c6c9828f19c108a610f82570f76095485b80410f7a08a41ea90c68b27087c12b87bb1a0616840fa85c10b4e41cc321859707aa1dcc2d980ff184a30846118bab182e164c2518533005e11cc38986b5060a1e8c19887a906fa1d522e0c21f04ae1eec85b85c107ae431a2e0c5c1043e095c3dd8d03216e431c704863f05ce1ddc1698c61051e30922e0c21f04ae09540f190b700823c3c23f87bd078216942e082299c1206bc11487bf8c7e0b9a2e0c0411c9e170400d82ef09c60fb23dec0ff035e133a3ddce0b007e26e23dccd311b5e077460647b79842091466e47b5807e42ba3c9c7931c851ece1c8839b18f91ec606f8e688f53305c612838f18391e9649d8cce8f47305c611832718351e86698824518791d5660f824519b1168610f84af0496096c6f3800b0b42141c2fb87550ec72fcc17845a18ec60b8433e459d8b42167424b42298496096c11482d909a6065a3cfc7730f311e762be8777091d1e6e5e08c95191e15341aec0450dee4014358827506b91e665438c9689c313841f6479788460a5a3c9c47d20ed1e466d78dc7064a373a3c7c39b0732369a3c5c3b507bd1e1e26b82a28f0733b411b8c308f030e646324493846a0904249477b923a0af446747778ef61ddc497827515fd1dee2b48565127e09d45894779801619f23bbcf4304ea4142036c2d900da19f23bac2d9032d1dce3a382750ee344f468e85768d2f134c34b476f97ce34fc6a48d410edb00bc24f91148b8714242e184968ed7))))) (q (q (q (ReplayFast.packedGroup 6 0x141c01381ab00ae230c2aa88cb07c2388474f90ab08c2166c1ef8387219e186c15780e1122e18ac0fa808b1fce027c134853104062afc55d8acf04521b3c21d8aca8407009c03182e50a0e022c29984c306ba16ac11b8d4a814f018c02b80a704ae42e415c84ba814f018c172850705be06ac0138057118642ac7f384b90aaa232c05381eb03a211f408f89bd048a08e462183271881029e03182e50a0e009c0d5805705be230c2aa88cb037e3edc053821d05fe16244c840a79f6e018c1728507004e06ac02b82df1186155446581bf04d2087417f8589014e0b0c55b411f80c60b9428380270116093c11b87671a49018e02b8063023e245410f82030c7e382415d82c30976395c0f8855105fa4382101c06300ae047c48a821f004e141c173826509f6080c25d90731cae09c417182d3184608dc64e4203852e073616182ba823f46947db8057023e0d6412c411f85ce141c0318fb70176009c85581b1118611840648057043e08748678e9f04ba02ac10c81e50c360734157829705a60a0424b84e7061e047c088820305862c4c58787c11411080e4a789bb136a1aac4d0411f80c63edc10f8e9f052e015c134820305862b5456787c113e1018e02b811f00c618fc70482bb056e095a115c22b045a002c23e8de684af44b4149406380ae047c48a821f004e141c10e8e9f04ca0b9c0fa835f068209cc27d80630116095c25d847320e60f54387827101fe193466290231799095e13284fb0a0e169c2b1826107ae11442be8dcf1b5e0ccc643406380e20b6412b80630c4e0d2a139c057023e245474f82650a0e07d4013827504d209e427a88d90ad2159c040835c84cb43b413a82691231047e01380571d3e3edc867863f05ce047c12cc25904e609945668ad313de454c568411fa19e18640d880c92156087c10e811f09f10f8632981c91e1e11fc82042ff9e1e056c23d84f885fb00340eb42bba19a09d413488c084e309c415d42ef843a10fc0ee42e380823c3c81b80fb08fa006c06880d3045e02ac16e42bba19a039c89a42978ca617040e44293923a099c55a427984ea09a446c89191c92244a138c27504d22b8a0eec21f043a12bc7fc411f80c611ec243876905b9022e0458e4d1905022e11b82451a91009e02b802703ba245410f8e9f007e40ec68d81f1011a406485d808b035605ac0338e4305e20184329847f0c32047c20183e084c70bc40c480ab07da0aa416e41f18c8617220eec02700ae06c40ee81bf007e391472190df219e087423e86190c7e416c0f890df011e0b9c0308dd905b90776013821f04e2098c041808502be0772138c25b05fe09a43f9426386b2087c7db8057219e083c31f825884bb433c30d863f1f420abc173827f0b0d080e134898b130a1d2c4c44027804e00fc12e8d1b00ae245404681ab04050986130877b04ce2ad415e898684c309d413488c1057a243212ec1b1004e00fc02b90df1c8a080e721847b09f20872088cacd15a62b444c384fb0405029e4c482b912f9009e02b8027043e2452013d1a50a0e087c0d8805706b20314013825d010602140af817102d608ac0cb8799014e09840fb811107aa41cc13180eb148a09a451141118a0e09c4269811107ae1fcc17e918b0fe20a5a138c057024a098e874896084c3012c0f5425d80ae3c7c0f581f707ca09a451089c1144a28ac2de819f1da1009e1ac8507043e015c16f8f1f03d607dc013825920e60b6c3cc919104d243a407389c084b309644e78a5d14be295c8539144804f015c16f8f1f018a0d642838c5f036202cc032905b09020b4c04780271f6e015c12c8d0f0ea909661348a29138228948a08a2a84af00240098f311bcd090e0d481728453171463141f18106077608b80688397088c3b740a7918e090c5e940638316018a034c0c7018a065a031d105090a13e202bc0570f36018c03480630c7e015c3b14063814e015c2838063039241cc32980bb01aa097c2198041007a232a031c507014e015c03186431f6e395c2e48e210aa206ac1ea8df9229a1e7a031c057045202ec762826300c505d627e863b09fe17bc0abc59d07d902ae31082d7055d029e02b8229039641cc05d825d04be012405386472312077412c40a78452072c02b90730176097c12e804903e211ec0e88487014e05d405588cb20ca1e641eb81570afe03bc13c81710e1502ae055863f03bb17bc1384175814642c40d681751dbd072e02b822903960774321825704c2232c149851f0e663aac13880490bde0b8a149c05704520984465806301560b942fe827901ce0f5407f86ef092608dc644427184ba097c02487a884c307440e7847b026200240f8825c81573fd45ea80aa84af08a402b81cb04ae147c8c487331d56012404682e505c5095e1148057039607748088e4500c6023417285070f3203ac1ea815683bb08a402b80bb04ba097c0c5804904ae077412cc2e3231107761148057218e072e05190b10362382c0bac7290aa600240af876480c71ecc1388273119d015e125825b00c641cc0d780bb00ae110c32981151ee20bc409f87be80af018c839822900ae02ec8c481751c16093412c82bb0396073c0e88563001211ec25881f103b9096602b806320e602ec8c48175035e095c8398e0b07ae1e720bac06502ea419421b806320e602ec0d7822904b20b7c0af9077090a) (q (ReplayFast.packedGroup 6 0x8bc151429383fa19047e285b306b6003c14985450a3215b42cb82f10356114404680168ddb0d240cb459f8bd60a8a2cbc35b001e146428d859689c700242e642ab80121ca211dc33517f508ce4b482b912f107f610e859b0e7a1ccc32382f1031637d40d5821d06b6167c87a82ab07be1bb41c38ecf001208741e9823b09c608cc313830518ae2ecc0fe8c368b3f08742cf47338c8e1cca39ec647043a3f14723859e8e670d6c86147299952326c11f8c148e3f0494650413982724022385c06b06451bbe4e882bd13851b3e03581968d570ebc228469f833a23322d1c1a5033e22ea2cfc5a30b3d04e609c87148d3b3e4c50d4697810201f446e467d864a35b233dc3570a0d19a61708a0e8c93287415c8a0c8c5718dc1a242b585820ad454046278102453a2f6c3412099014601780508b3f167c4b182b912b1167e161859e8bc33c8c29c447f82b6012a112c47f0c1a08922e9c5152189166e2cd82bf058225e22e8c29119e517362e682bf056a25a22e6c955056e28322d1c2bf0582168a202c3ad08a10fce0cb80df07e504260848ada87870f0c4fc4249810209221f4c13707d1051e0a3840484db0024136440f82ce057c0cb426d84b61f5c136881a85ff103c08042d985b217b41cc82fe8b931e8c3d2832f066a32e22e0c009040e36022dfc4dd0645168e15a89928b3f0afc15b8a30802f167c62680171ab1167e2cf8331066631622cfcd770b3b0cd462a44e785a6339a087c4e7021d166e8af8a1c8aa718e42d944e18aa21602134c63f04d1137626e84e08a9b42741f7873e806300c401c80351829149e3a28c8b053632aa22fc45f1a251486321801884f30afc2bb409d84f20272285c6390ed5139e2738f1918b1139e193832f18990fce1f9838289c700ec2714031989a00c465044e3806a30a226dc19b01d210b462344cd88f645ea25dcd5f1ade0ca462d448f891e1c7a11ec009047900461b28010827f069c09f44b980121cf2249c0090cd1106e27e841a891300248714481801226b223fc00920f5092600482488637148418d445b8c6a39e2221c03b1f4d0d968b1800e84eb0b4c23f847d124608c20ddc27506c901760dd805c886f18dc40543f1857e43e21f2c62d0d3d046e004811a85df0bbc2148a0687c327fc17789f886bb33d46ae824718990c560048c8b1952091c60a42af855e3e8408b430d8c96418a17fc38d0b3e368a17ec405099a1b6a177c42b085e2bf2171ca2d0572296216ec2dd176e0c9c5de42dd866a0ca460242d99cee153474285ec85773044226429784320aec14b821c8577086431d8fc50bc23d7c22d85e2852f18ec27f84fd0e9e1daa0f2c63b0382079213ec27d07d90a4e32085e085030f5c509427981c612220f7c04b03dd00960418085004909ce1318a9484e30fc422342698b8e0fb2133c42312f509967e0838100c5098e20e911084c3102c21289ca849f108c127425d8842107c4e94259884a10744e34257949e10644e6424f885e2732122c2dd05cd08ee0048c4d19ea08ec69a4241a146342211cc1d1039e11ec18a423782e23af211ac1d1039e11f40058320824304844b241e583ca13f427f850b02ad08be2f79160845b34d4626823f1ab908a624f849b1ab9080e004867a83db312c3ca8d4e83bb068446f41cd8b3a3b720e5c5250ba106360b582da82630b742e684e2823f04a401340bb9a0201a2045c7750aa9018e2e98d0680af18ec2a24037895a06342c0402780c2023a004c009006e009c031800f0eb90026013803700c6003c02b808b017619042a281310aae448c2a881d11bce08740048e570c4d04462bc806b18c5022e013803700c6003c02b8357017619042f08545026214642ab8111043e07bc83981f722a2047c2a88e571c26022a08fc0270c8200dc898854482230024009822f1a1502ee0138ded006f009c01b84fd00c602ec27f82e5011a17bc2fe8647001e04442df854107d9044602b81d105c208b40e59156806f00dc2568111004e03ee28485410f0d022e0458267138228944ab80792219022e47482b7117900de05d8ecf006e009c02b8063017604440f88ff703da169c29681f701f6022c23987130d6a45446788569023e041c37b901d00fe2eb207dc063004e191c8614037804e04441e5805701760d5c0f88ff703da41cc2d3852d1f063e0426d90310f1a08b4005801b093211fc25782df01f607dc01b83d50f0239a42288752822302ec767802700ae018c05d864705e206ac0d7835709d2083c08841cb99e216ac0454111a2ae1eec18640bb804e191c031800f00ae072c2fe85ef09fe13f43b580bb0221072e013864700ae3fdc2a0821f05e208740ee84af030e06ac818826305cd047e3c7823504823102088c3ed0b3a0bba053c52b1cd1022e3c1823504823112031c35b004f015c03181ab05be029c7108027122a12ec10f83e10399009e03182e50a0e0b7c0d5802700ae230c85584b90aaa232c045811103a211ec0f7811f048a08e42998bb10426429a088c06305be029c1728507004e06ac02b88c30aaa232c1f080b31c4207d474f8203022208a45748f91039508a603182df05ca009c85581ab11861184053850700ae155446583e11d3e080c71081110b360f7c867861b055e03847f3809f04520b0c203843b1332268487589b08407018c16f80a705ca) (ReplayFast.packedGroup 6 0x3ba417089d8892327740118435222e41d21fec32f06220c9c19589e1086a31921a1c9430046143402189db05fa026c31186e70da20d0c187831113c210d41fe83c706c23ebc4ef43bf92860f44011430b92860d5c01142fd93ce0f744f3894307b2008a0efc05b1ec9008e4f1805d0046279a02ec3bf13c5010e1a0851d0182278c02e804303bd01764f3805d11ae01c44a1802380460bf202ec9e713ca0174175c3dd1285030606083d913cd03061ed849080870b0c4ed852913aa026408d894307b6278c175894313b614a44ea80990a3a2794319811b0a1a18940d283cd13be3e7c81c86fd0df21bfc70d84c10dca1a5408e86f101820764021802900aa3b4c32e89d70c9a0c2c77043bf85921242139c6ff1f3d008e1c381a308c6046c28684bd13ca0d6c28e83bf11ae276c4f48273013618c42c38f5b0046157468a8329073d12f62d3805d03bf442446b410d857e26fa02ec1a30c6e046c28687af0f561ff486286f90dfe1c1434a811d0e3a14f425e805b13aa14a44ed8c2b1eb5016e24d81a308a60bb404c86f11c72011c0608043096e1344014805b09921c3c6f4864b00ba077c0868672897b1bfc08e811b009e386c3a189d50a52276a1dfc9e302361eb428e85190a3e146c4ed89d5077e279c2f180238c4a008a1dfc35b11ae18d47cf8ef30df2013c34a89bf1e423a9a164c2c9077e2792164c071059242044f444918586250a1dfc2c31f9a250a164c4230c62235c0d28ea10df61c3427983bf0592158c4f343bf89e6108c3188fb711ae069475086fb0e1a0b242b482fd87aa277216ec4d90db90a16142863719650a1652b863314b10a0e1d28fd484db0a0c142801b0ef109066148bb3041a315a11ec5230d39086e1df83de8143028432d41c397ca197a0d6c0531cca407a09dcc5b066a357a096c0710319044e038835b1f1902ee21285ce814b0ef43d8407180e202ec0b580a501770d640d680bb00e20f5c1ad812d1dda0214041861f02e241b40e18491037e04ec1e985050fe208f2052c351017601c407880f5035a0d6c25e826d02de029205dc0710432087c2c4804101e202ec10d8113004902ee03880f101ea02ec10dc799043506ce16e878c831f16b469081b2814b032400b806b1e1901c61ee80a500e239148d28e9f014a01c41eb835b07a6406c0c78a1d142626fc50d8a19143e1584846418fa34a00246e9857d0a4d047e01e811e814b06b410e8071043e00fc0628027031e433c7fd85ca80e30f741ed83cd09f2230c0d680c904820f4c09680a5014642ac1eb879b0d56070c8828071090a11f424682fd0bc91e6e1ad8703a34a141a355c0e306b6339c50c8a11142628744df8a1b141609640cf845b0c6e159437c839f0d92469478a857d0d561c0c193919e8bcb1124631427384e6108420f89e889f306b406480a30142027c46190ab025a087c10e80411e1e179423d81c909f109ce556842d13c5098e13182728b2f165c1df44a3a3321e6c6d684a31b551e6e24d849d1b5d197e6bd8c0903f234ba028c051005e197a3ccc1bf0979079e0f3832f1b351e563aa86f68437086c0e084bc8d9f1b3c6338c83066231fa367c6cf1b560ccc6e646cf866e0cd46d245cf8d9e2a8a118cfc11cc208c42e783fc8f23295c3c7c4f314b51a7e0cd869e8b3b35dc2ce8d588f1b2ffc5fc832f17691e2e17084508f13242400490bf155d1e1e7158aaa8f07099c4ba426384c610a455645458a8a25ba175c2eb1f3d1e061ca83891ae51dee2fe857b895a41742bd47759766080461b477388a6115c22c8aee8edf00f4080476b887e07ca3b4c3d707c30f742be424f849e1da44e942ef87c227fc1774769884a296a3b3cd71071e35e23b2cf8912990d76004835c8e9f13f43a747118012334a183c62f060d03b600480ec8c5b101c63145e5838a1c420d4c00f06b6206a09ec1a90279175e31685d68b9707042f242fd8b960bf22fac19d1dad0bde17b85f48e9f07043a74495838a125217cc4ad05f11d8e2c1846c8ec30024539890b04de2ac2377c6ef128107f60fe8c648ebb002c827475b8012275413789e48d9f10644f145a380f624022c1c1a30b45151653b82bd153105062a286cf233904568208583022a05023aac8d10d5d165e30d8596899f01042674723833a01ec39140ad9be202b23a9c0dd02e51d2e16189fc8e8b0ae4474441188223292398ca6114b2109c4e8458785d6119223fc6330a7510465e480b9183d0e2e6ab8d5f071635621e1c9f708220f0a0f5c1eb08fe1cc225ec5871dbd01ae035902c815b07ac25e8049069502a605480ac84af098412b41ff83fe4002376d0790dd905966c3832918c105760b2815d032d18f6005863c8e7b10ac21489d28e5337ec84443c393ee0f0a324c4c50a7116b66d28c7f065236f2208c4110856280a1ffc14307fd165e310862504f9151626c918083cf0ca419a8dc2827f079c08a813f1a31073623d8485090e41040e6423384660adc1618a8089c738f45ff83371769134e482807b13c503b60d280ec80333f3400c43f98c6a39ec31a85ac856b134c68c4293856a1922045d105011500661ab8018845f0eec1fc41fd81722fea00cc01903fa087429084e2803307f41178641003108be10e82931d9e0f4c0fe864105e206ac2e6835b011a08bc3138c5b053630a2117c541095a))) (q (q (ReplayFast.packedGroup 6 0x243a5852705be1e4a29ed1a506b615f409c85610a0e42f4004853c8ac3414457f427f801213d45f14201a04601145ef41fb827216ac65341f9801a09fc15741f7887e08720e1c1f7040215840fc81f51d9e0cd40e141f9840207ec10981f91a5507ee1008bfd03f62f822b0c561040207dc0fa856f03f639145d7456f83ee07d47228bba8ac308040fb81f51c8a30e2100c1f703ea08042b08e4518ad1586100856103ea07dc6938ecf066a35ea100c56103ea07dc100856f1c8a30da2b7c56103ea07dc6938201066a3b3c69445618ade15845f7456f83ee07d4767456197da07dc2b0803f0eea0cd45f4456183ea073c0fb45578aae1562158c2b11d89154e4e780791435106634b85a300450c0620c83008a7b13dc654451f8a3e4322291c57701de250228dc5fb08bd14662568557054513e61ad807112c10ece01f8e2e83cf0e8406f4109821604220d6c045035906ce0d981250b9103f6237817107e5034e2a885ff0b0101460288327065e319c052c0a500a20c9c069803d0765034e028832703ce029407e8dad01a60ece14c8cbe81a705b406983b281fb014419380a501fa0a7c65f40fd81fa079a245c0651c0d079e028832706563692052c051064e0cac6d28051064e34340288327065e319c0b890bb203601c40638bfd1c9e32fc09281130bf20bc2028c05118ea13a40f3405180a2029404643f38bfe1012052cd9b066205c46de40519b360cc46de810d199a031c06280a502e20142052c38707360e446e28db70a9e02941f940519b360cc46de810d199a12946b5800900a2039c0114051980602cc02880451b61043601e80fd82da122c07e80d381a60434809448b82da047a089c11300e20d6c7c74479893e40221f3c41f09f10bee0cf869e837341c437c86951c72102c7b986ff0e3a18dc7b286591cb21a44275851504de14f424d86f1037212dc347868b0132185c81082ed08a61c04384858f065e1ba41f382fb08f108be01e808702c218a209ec1c10279029e11780a6839b122c0e6451792aa01c447240598ae60162286c17f1b7d13e60d18f06870705bc228430b8c4e008c03d88e481bf3f7c1f7848d13360e0c84580de8273330c1858ce10662336c2378bcf198e337c1858ce1198604e4655802f0a66444c2f684d68617145c2868c991956002409c8bcf043e141c27c80b305c20c2a28bc50d193232ac1028bce8a1b12bc66181391fb63094194850509b2334227cccdf08ba331a09ccbcf0272338465584f9184a337c4d18cc689f313e4668813919c20c9c66144f989f2326401f835b1a2d04e66558139179e084c66f413999be32ac0048bcf0a5a143409c8c988a1b14347ed8c248a1b2f3c2968cdf195602e4661876d198d13e65e78cdf0a5a32ac004813889af127c109916d204504e609c8cc682cb0a340b241959bee40941a586210329072e31d84fd06b6003c27f821f1e1e00642a086010bde072c3a440bb8176008a052c54f0149130608c8596897b0cc433e44a19f5a2be2248c3af0add03f61d780fc88ff002438b8c55048e35da20bc40b082e296a236c41d19c911060738f3687fb17ec1d6875120ba3fdc26a8fef095a0a8c1dfc4d70b850d0e1cd866082cb35441a1816518c202e45fb41659aa236440b285331b260d0c29680b3076f02341c5c2e50a0d05960b28d051aa2364410384a10012360c22086830c9e40246c2434397ee05946828d510012364422e8d84823f04ac08f41398942083409c42378b32154a0b2cd8302ca318401f8fdb1b260cc41938d8d046e361a0b2c0731b060cd419981651b263634257900e866f0fbc815421180120842185c0091436283c47282e5004604d474f8a1905fb18dc6df42eb9af62fbc3ca8d64822b154408a9178859326a446489831ee6269a162c75320320a220efc0a5032d054e1c587810ecd0436068806881831d5c3014033806600b45d9405b8c8e3a42027c42b084a2a52021c42f084a2ab2011c0230182278a011c0231286010c16489e680870bac011c023021a0b0c4f3804f0b323cec021404f856e275a021c04313c6068c02d89e502a6235c88d86ff0e3a047437c86950e0a0b0c08681f5009e27a431887af0f5627543ad851503be40e20a9cfb71ec501760d182ac80b70b0c4f3805d00b616444eb82c313ce008c32084ef009e395c16b82e680b70d3c085804313c6013c4f48631034611b437e86e5076e0d8416189e70df219041ad88d708a6008c4ed809b07aa2774228836313c23f044ec82e91fa2195428b812f13aa054c8b58e90809f3d8c1ea804f137e016c14b8f6280b7013c4df91a511ae010c4f187af0f56279431b87fd0df21bfc3828695023a1c7415b89d7216e27543ad85151eca40e4161805a809f469416289e711ae013c02189e313ba068c1e589df05fa19bc37e912485fb042c02189e303463454093405d8796277a021c3d91ec5008e011804307ba279a021c02307b60172011c9430046010c1ac88d68087010c4a1846f0045010e4a180230086276c04d81a1066e27a417e83bf13ba0c2c4f286330236143433d8429131e13cc35c8da6866f0d0c19b88d68687250c1ac8022866f250c011804313b60c2c4f282fd077e18cc08d850d0166068404d808d06861c8423f84e907fa3afc36686cb0da61b7c375866d017e1ae419b849113c2) (ReplayFast.packedGroup 6 0xeac2a786a083cf17ec28341db86120d7a0b6c07d0045056636182010d0e01f4701405f80d62ddc5bf8fe10d7a1b1402f8b790c9a1c3c25a8b1b028e45f45c04147803a12b426c83090a09017e00e805f065e0cb45b18b8116fa12b42fd9030827b3f8414b8b2280d72cc40358b29003a2ccc58a802f052e1b0c331813d02463fb40fa820903aa2caa09ecb3b003a051c59e833116722ccc58a82970d7e194423784a500d62ca41d8813d166e05641ef8f991bb62cbc0b1c549019e0dca0acc4570b4e076a0a3c01d00d62ca41d88147006e117a0a3c5fd003901ae598806b16720cc459e801d028e2cd426c84ad04fa2cb2035c06b075a00720a3c06b003a051c1d68b38828f0c94598406b967601ac59c8b3316620e5c047406b966201ac1c88b37027b11bc00e854f027a2cf41938b35074e0fbc1be801b088e0eec2f885be827b11bc2a785fb08be3fbc1388541054501ae0358b14811f15bc850406b96662cc414b864d0d5e428459d401d847205b400e813d00d6023c5988b7d073243bc5a3408f80d604f400e823902da0e542c090ef167101ae09e801d011e051c877801d011e079c0b6829f00d605645a7408f827a007411c806b02da11542298b3117022df42ec832b16f2019c0b186f30862052c1458089011e2d1a0b1c64d03ce0a5c5bb415986622d4a09ec01d02c60d0c038801d047201ac0ac8b3117022df45a3803d027a0b6c1a98b7a85b705b42ec845508a645dc36c86f50862052c16d435380e20a0a09ec01d0686056411c8b31168e0314063838702790566038823902da05641a98395071e160459c8b99007a05ac33c4353805e05b41988b89052e3804083415980d62d4c0358239167a2db4004816d17460e5401e80c5018e01c422a845706a62e7433c83a502b2077c549837b15210d4e8c1816c86870a740b6429f853e0d0c1988b88868701ac5c6429f852e38041a141e7803a058e03580391635051e11c806b167a0cc459c403996420cc4592401d82c605c401c8163021a2d1c00e816d011f00fc047401d8072058c0868b4702da115400e83a116f60dc436c86c509162d8c02f8ebd16f1023e14f8b54803b11bc22484510b8e00e40b181e7011e004c00e8147011a115c22980c70dc62d941de80091539023e047816283cf00e40b1810d168e11bc0b6845908a6019c06f808916f60d441c98aea8073058c086816302da00e475183a902da00e4751846f07fe0d4c0f38b4c86a70e6c1a1835308e21aba1ffc16d007201ac204839b07fd11c63268297163d10265a9832716950ffe035816d0b0e02945d343a988de01ac0b68b49170e2e341cd8353064e2e1201cc02f00722c5a0b1c2391662058c5948239007205b41cd8b330b0e2cea1a9c45508a60e841f78af682c708e40b183ff1655058e11c816d02c60ea41a943ff853605b21a9c0d7212508e6035823917022ddc5bf8b1b13462d9211cc23902da12a40358457066a2e342c98b24847301ac19a8ba680d705b41ff849d00d6058c01a832906123a8c5c884d90a0a2e6c2578b59170e2c7c25a8fe1041a19342044163966e3a8c0178b1480d705b41ff849d00d612a422b8b3b1666164c58a406b82da1274254845908aa114c1a984d906120b44199806b06b20d444de8af10ee601bc1ba8a8d07de020457581df13ea058c2c0406b85a2115c035834d04720fbc5d08b890b262c82035c35f00d60f441e384710f610c2622c845306b60c241a7835700fa24921a9c49d065216241a983088b1312741948507066618045c9449d82da115c5bf8b77163612742c943e38a820f8a1a9c00916cd09f608d800908b2115c22985050a1214b42a181a90b12171c13e8a8906a62a722c4c45908aa114c54583531545161e083856f9c023f82105c20b163208545ae420b8416082459143ff8ade0ffc3814581872a0e6c5a7456f87fe0eda2a2c2e501190ffe1ab854502da0d6c046845908aa114c85d816b16d62d0c1cc834f1fe21dcc5788aeb06ea0ffa2a2c0090611134e3cd8009011a0c241c5416d96de00240b6830988b2114c1ab834f151905b65b7800908b2114c0b6835106b22a320b6c16d17522dbc004850708a60b9474f808d09a62cfa11cc61508aa05ec0c1860908a62a8c49a81bb161505b6593823916c20c2459f803f170612941938b9706622e940b68ebc86130cd45c1423984722dba14bc45908ae1a3211ccb83164e129c5c78205801200ec22c8457040a01140db8685061105b6017816d0272079c5cf839122e6194435940a383ea070c1e98e451c1608e2032c0a30ade15142c08065052e1622032cac314d215142b789830b020b944f580e700ca24440d0807905c22ae409a814d1c4e1bec1ec87fd158116062a28643158e160470985868b1309e4511458793d62b1c56185450b0e29e4560458780ca24447728a688b030194488864515821cbc4f5834f0e562af22b7c3dd0a8b2b142b78fcd158a15142b7c2c3130515161ed8ac11586019448887fd0dfe1c7437d870d1c1218fc5638c27044a29a229ed18f134d0bfe004896e81470024534406580ca01c42bb8fb705862b12032c1b1014604f47db806483d318bc39c413d80e20bfc01e80c880cb01c42bb853d234a15f40d880a3019201c42d090cf00ca18744db8545216e3dc40f48e45027a0f4c22045458a8a)) (q (ReplayFast.packedGroup 6 0x764290402b8bbe13f427f84870056142a07dcd5d0b52355206fc38121ea383206ec2df0399036606e81af05e218fc8398e9f05be036450c8a1f143a283c2de8671050103660d782f10c7e41cc06f80d9035e0bc431f80df1d3e296c06e861b00e2003c7698f11027e28aa06fc2df035e0bc430d90731d3e01c400780df05c628d47698607027e289206fc0dd0846394a06ec1af05e218fc30d90731d3e01c400788f511e223dc06e874511d63b4c23588d511ca181c09f88e681bb0b7c472914111a9036653082b91465035e2118a4e80d3242c47c8903089e23fa024c12902560184007811f045e01242bc4015802a154406e80d700d2036487040d78bfe17f463182e1002a154406e85ff01c20a2400d83510b89034e2ff85fd002d032e2df8c62802b1544870800d03ae005400d82e101a617f42a280cb0be60bc474f818b01ae148484a8ce7042e166a06bc0cb0552023c28f821f226d034e2f98e0881970b847ee40c78496096c2ad40038006175a060c0031e7d02a60018184814b000c383408f8be617ac1f6408982d6339a035c3a31e69017e81a821e80ab18e4060403d895e004201ccecf090100de08b840e803b3984673400586b6003c002801d0ad600ae2f38518803b001425680fa800b0d6c15286410b661d5c2cc8fdb043e1ea400c400380062ddc035800316ae00dc0028b89021a0072002c00300d62d5c002801d85322d22002c01d000a0e8c06b9059006d00160018b8b00be01ac5ab8037170e001401c8389169200ac01e80711a2d0016106802f08aa115c04483890dee1abc35b86b10daa198c327836f06da001423b805505863972044c3251721017e0018b1c80730e448ba86f68057127c01783050d5e1b5401b845508ae17045b4836f0196417a001c00300562dec5b4803916b212ac1028b1e8073000c0158b6900722e4402f8b9d163e0a5c326870f124e2e6a02fc01d0962136413e4039837e000c0158b7b003a0c9c5ce83fd064a2e62015c02b16360a5c01c8b810c9a1c3c5b2892716fd00e601b84d316c900ae02f8039003a0e8c01b813d16461b0c017866301123fb4015812316a200f47ea4089806e07d4716820a80bf00e400e83a30a9e127c25a8fe10c9a1c3c2bf805f0b4e082c264406b803a40ec01b405f806e00742bf8e2d0b4e07d42644039803a0e8c01c801d095a00dc5d380a50662037c5d04039803a12c4256847d0746153c01b8fe10c9a1abc02f8b5f088601ac5ca80671c32388c01c83fb06920e5c0ef8b53018e058476c406b806e007419280fd1745017e00e8037064e0cc401c80fd172500e67f0864d0e1e1b0c33184b5003a12c425683a3006e037c5ad803b00724124106873480a7003c1fe40038006007402f8b470762014a02fc06b22e61b5c35d800300bd01ae0018037003a0e1c0298b47071a03f45be405380060d8401b810d00a6058c36b86bb00bf0a5c58d405381c6007422a845708a62dc46ed80d520863e640298fc107b62c12029c0370ede2d1a001c00307120e441c3836100a6017c0b14053806e18540bd81830c1201ac0178297008a1b0c32686630d0e1c3c04780a9168a2d3c0e28089007e2d041068e0308f206ec029408988de00dc22c845301123e6408a816901a6051c56c416988aa114c57083cd079626bc15e8b0c822b11bc14b864d096a1c3c00e84050bf62d4c5eb8b4281a70c6c0b481950dda019c08c408988de00dc00e845508ae114c3b98b05069e0d4428d8b0716a6102427980671612378c04440a9806e007422c845508ae00f40868b73038a376c06a9043022a3e647e080a915d9023e01b8b51021a2e82035c037162e0434590400380061abc326813c8007115422b805f06de0db400184750609017e36b86bb027900de069846f00d6017c1998037169e05e402f8ba1011e2e220bcc05f02f20e5c5c48ba11fc21b0c3318665164105e601b805f00d60ccc5a740d382f2034c1f9801c82f3034c035817906b60d3c22c845313ea01ec4924179803a079c16e827081a7034c138801d0bfa07fc0bc40d382f2007406985fb03fd034e0bc803700be01ac00e845508ae114c1a781db160a0cd40698b53068e082422285e90be22bdc1f683bb1f8d0826229845508ae2c141e0844683b705e41a780d3087a10ec0bc834f080e114c1f78b11006e017c00e855d0c2a183c304845316a62e347e3808f15f22bf429a8e370bb505e601b805f00d6116422a845315e205e419a81db07de10ec21e8aeb04123f1c5a9420980d60a2c00e41db88b2114c22a8af1028600dc035824303b505e622a845308b22bc402f806b003a0ca419a81e7172a10ec184851a806f017c035801d006e05e411c8329066a079c5ca85fb070507fe1a7850683cf017c035832906662e4a0bcc03706ae034e02f806b003a0ca419a8333172a079c5c9403781a600dc138414788b2114c1e683cb133e0af45794037803a0ec400e8209003a034c01b834f05b900de26c84ad03fe00dc28040d380d6051c00e817901a6017c0358335171a2e745ba81630dae1aec14b8b24851713641848d1281a701ac00e845508ae114c6ed8239051605e4829800b07ea034c1a3834d06a23e64582893300f6280421e82a30af9034e190847d01a50a2e035814704e3017c035833506662e8a11cc3b10039045608a90668413) (ReplayFast.packedGroup 6 0x3c4478807b01ea257c74690331432023411881111e66339c7e682dc81eb171c09180f5080203dc06e41118006171c20081451f8218fc2258ecf004243840c9854105a103de0c38e2081eb0ddc1bc80f50ae6036404690e100063b3c01040f180e2257c07380f106ee0de407a90e11cae09aa07ac0dd12bd03c61ad8a57143213dc040807112be066c2e38e8d206608c47e08401146a04bc0a686750d26092411182b11449037e1b083751f5e292a04dc0ad08560d641ed809b07a2257204dc3d101360d3451d409b87a20f6402e88ef0336026c1ab8a450c66144c0dd8a12815b01344e683d9009a27341ed80dd12810136203842504c2107412c85c7015a2504026805901bb0b0c02e404d8b8e1e9c02684fd0c7613fc1f183d502ae1bba026c941009a273c27481a306a227140018f66809b273c31b84e91282068c23188d500060c2c0118f29020627144e08529015e0f044e4810b0e221d8c30986fb0dfe3cbc363811d0e3a02f429c834b009a408c052830f0c9a1264831833a815b0f5c12c40938126008c50c819f0006101c05688e501ba10e41858a1301de037c05f8f2b02fe02645088a75141614a431a863704d2017450d85950836462206fc19f1e11037605688e5004628640018a1f019b18c42868f76815b008c0568a1f14320d6c50d81b5004502b650c840706b6286c34486fb1c4e02cc28b90c10cd1024e0118a19033e101c50b81370126239428b835b143619ac14a4093889202cc2268023142e28640cf84070616033430286350c6e017450d8573012641a43564093826e000c1878311142207c405685f5012602646fa8a0a819b28640598a17033e1f543ec8003080e3a8437f811d017e02f47958093012e026404a80b71422282c29480cd061e0d3c3a640cd833e3a8437d86c70df21ba409b8725070e0fa419c833d019a129418640c386060a742e4408997a2084c1038bdc80bf138c5dc823b180d012616f80c3009204a485180f101ea069c0ad81970866155404480f101ea012409481a702b6065c219805f20e6384c7f582928187012407880f50252069c0ad819708660b940618ff703dd030e07b804901e204a40d382e507ba05ac0b780032146030c06f872902823c32061c57d00d9017e0ad804901ee069c0f580dd03dd012602f821d009203dc07a81a700e2003c0b7815b0186012c08841db8cca399480441cd86b61512024c071009103662b980d8838b006c0fc41a9801201e40ce814e81830a1c15480c0834304f4484808111c503b648482b911f5017650e805d14b20d5c52e80ed14c20d6447a807d07b6258c0d08307035103b602e8a5906b20d5c52e8a1d05ca0f444e88a47010210ac27b808d01da171c21a8c81069a0f1c168904481db017452c835714ba0d6447a82e5143a13dc4e8800314a603b40d4c34d147d03b6289809b06021814391405d943a017423181a90e6229844e881c514ba0d6c47a80e581da3da40bf80e50df507160d48a6100ba27440dac0030e7506a61708a3900ba274409a8463036a0a140e288f500e210940d48414838b118c0da828500ba36fc4e841b586b623d450e805d13a2109403c8003033e06d478480be836b01744e8817f1df1017650e82df05ca28e453085bd0c6213ec2118fc90e6e1c040da88f500e201744b141c3884624da0d4c96301ce27420cac19f084e13d413f860d1bc1061682082c483073fdc17c417b89e607a20bcd0231ab501b603685d119f905d60018041043d05b60048788806b00d480e8bd9005230b20b4c35b1f6e2aba01cd0f1007105961b2800b211e13920b1c5331799058610f8002828f01c40048fb70006046c3968232827f42b485e413d80f605b208fc6371d423abc29b411787b62be206cc639089500de041803681af105c06b8a5481830fb416b854a8157323452d842914850296282835f09b237c2036c29b02c900e607f813880070024001811700723a7c50c40398006045c32180390a5a046c004806d141a3edc7108e5709de439c0c581ab04f60b5c12f8023141e0884354406d8012000c83982a10b99000e0368009014a283c86d80090b3601b400480ab1d3e286401c852d049a158c00180d90e82008a001c00900da029450780390a5a02ac74f8a19049a000c1708a1f228a166c06c802280071844306860b001201b40528a0f007202ac4728e9f14321ff437e87270df214b412682110006436a052c0390156002403688e51d3e2864296824d0c6602942de8a1f05ca008c09a8dbe814b030417480390156002403688e51d3e28643fe86f90d4614b40d2824d0c66439c05285310a260fe45088291059a3aa2060c0390156002403688e51d3e28643fe86f90d4614b412690e70236182c2c58a150a7e030409a802305ca287c7a88a13078a166a060c06d001200e429680ab049a1634506860b0b0a239474f8a190ffa1be40d280c080db00e4296806d015701c4004859a8073002401c8a1b1f9a17340048039143602ac39780228157002401c8a1b0156287c0d4811b02ea4622055c5d50296002401c8a1b0c8e046c08f8e2109de062405582e6823f002401c8a1b1f9a166a01cc009022e047c323803907a5047e1608aae80db0b04126403b838607d403683d2806b00d4017803b1759045e10781f503863ccc0f8806c822b11bc81340fd8de2)))) (q (q (ReplayFast.packedGroup 6 0x36bc14e8cc081b742ac7db81b10f360d64038835b002e1b3c0b98009015a008c4ba8979234a45144bd406b8362032404f88c3215611847db879b1c7e318c2e2806b064100e60d883590192027c46190ab08c2028c7db879b00e202cc86791a50366186c190831f1a1e128c06d83870a9a086c00483ef02e600e206dc0db024a32846608cbf196e268c60b40dba00a01140928cc5066a3062042cc01053a2f1a041c02f060900960b88083018a103c042815f025a3edc0d8835900e2086410e821f0232012c81d83df004a036c1da40fd8006043a07dc00909ee178207ccd7517d6358c22e8cf6811302247d5405180a20b5207bc4c107bd039607b9178816b259c7b988be81530a741488c9e813303ac353407b8c160fe2023c2b3011d007e07283d920e615dc85c80f500f20f2c054801f057e271c3fe86f90d2a15dc02382b713e5007e83983d9217215dc07a80e5079602a4073801e808f42dc290806503b2145413786f0803f01e400f85770ffa1bf437d86ff0cde389c08e8099062629040858127008e02e403d40478006011a04cc17f030202d4093401f8aee007c03290b702121ff437e86fb0dfe19bc713811d024e026403d817f016b02d40a64099801202e441d814d026a03e41708a9a80f701ec023401f83ea18dc2bb85a705da1454137809901621a6439086f11c7203ec29d801f09a2126c25b80fd1c3a3c440998135044e1324327868e81fb0adc56d40fb83e209bc28a86f103b2299c00a8a6703e203cc10b40a98aee01e413c82b714862b7485b80650942145407e89f90aee09e452182b715ba42dc032809905da166457a810b0d3202a409a813715ca2bdc0e281f1200e1e2c7e040f9856e2b5a072c0790b4e41cc1ec8577217203d449588dd01ca24c43a380f9079624a207cc4270aee042c7b482790dfa1bec33786e51c4e1c34480812702aa05dc7cd800909ea00a4305860d0ace047c0d683b881cb0b8483980f900ca039485b827911dd03e685c90730496248407f87471202002411180e51cae326c00a822b0a4d03962bb82b7123501e609083d9028203ec4fd80f9125a027403c8009011a305407d80e5160203fc07d89fb01f2045c0468110828304840a083dd1351050607d913c824305042ea812102823bfc072c0fb13f6027407c892d01ca2be20a0cb0115fe18fc70482c31351048607d85610afa03fc3b88138822f101c1ed8af9022e04d41708ae6822f03e4496809d00f23be2088c117013a002407c892d00f6434a07dca9700120b948cb850705ca06ac71085610afa35f207cc07113520b0c7db8afe81ef012483340f585f6160c0ee4039827e00e2079c4b109c103c616784bd01f5037e0788a57143603d44b080f701e629141f386fb1c4e037c4798f5701f228dc16f89ce81f310b403c84b281ef03d44b080f3148a297c17289cf01d2037c47980ff0006154c0468c1481eb03d44e782e514be03cc52280f5139e0f6c52b841f01be23cc0d282df146e16f485a40f581be23cc83980f5146e04d41ed8a57050a36fa07ac0f120e601740798a450aca03bc07a8a4d01be23cc0ce814b14ae108423486fd0dbe0e74170836106c6463452840f58792295c07a83cf00b903d60798a4501de108406f88f3033a11a437d8e2700f60552079c3d500ba0b0c07940e5884e0392079c3d712c103c61ec83db07e2258206fc09d01be273c8d28a5f09f20d643e08a5681bf469452f84f905be027451b85bd06b2295c0d18ed081bb0144056c53301570024026409d81560f6404e40ab813a3edc55480dd015a10ac055897701d2066c0a5804d120e04f423386fb0dfe389c08e814e813b02ac04e40ad815625dc85280ac81bb008c06e90b9155d037605590d481af068c7508e29218102ae1eb8a970156008c1ed8aa905be0b945428f51156102ae0388907009a0f6c55480ab019a2ac2055c071120e06741eb8a971552108423386fb1c4e38ec476404d809a3a7c554404d815625dc1eb804c815702ac056c2c3155d02ae1ea804d952e107402685a702d2388483990b9120e06644bb802307962a7c085841301723bdc259409b979602e4610404d955e0134537809b013b4354557409b952e10740018071035e382448383cd0c3618fc0d28099156211a46ce86f90c1a16ec2de8695154a2a1410e821f03b2094c15c822114fe456c132404d955e000c85b82b914fd00862208522803b067403d817a800b0074172800501560f6c010842912ba0f6406e4021800a02ac1ed83d9024100161e8801d0136108c026840701ae050c4b881ab00420b7c0b98e45000628640c284fb013a0bcc28380050af500864b888f1001e012407c80f32022050c16f8f61000628640e784fb00fa00840c18c5881370f44026801d080e035c4b881ab013601241aa82df030a000c7228fcd0a0e08f4179409b803a035c203804d12ca06ac4b88121056e28cc16f81851cad013602680711f6e0482026c35901ae02ac00e840708460d6c52b862f00e2257c3c8814300063edc02e82cb009a0d6c52b862f0a76144c1a88a3c809b1c6c38c86e50e1a037c2ee85b508010076026801d0e7a271c2178a48809b00741e8824e803b101c02680ad0136095c2158a4301ea03c4478807b0006023400e8ecf07460b840708020803b286431f82e108963ccc00e862c81eb) (q (ReplayFast.packedGroup 6 0x109c0a2800107ca397c056807a807341cc7e68145001202740248653007100f6004817d01b500e600480ed057209bc5314035833e067407840259d3e0036006821f0069003601c80110d8200ac0088601095e00d401285f70bde40d41da83c103ee379c006803d05a20e1201ec02b004a00441bb80d509aa136475b8191024900e61ea8024806b00ac2fe8ecf004a0f54001802b05ca0f4c02e8527024e04c4651402580560134172803900e218040128035007a10840408c54807b01c401c813321a500d6012860105ca01c400884cd05a2013401c84e9009e01e409980c30c6e3c440328099014a02bc01e8c4d18ae2ecc6278499006a0f4c3af404f802213a420e8c55027a01fc051846d2196144c5f58d63042a0802012c60105ca01c401c8011004a27e4050813d18aa3134786839505ba316a012c60105ca01c400882d1009a00e40408c550786171c01283dd079a448416e8ca30299009630082e500e200e42fe899d01fe00940998c14809b0b9401c801109d20274011804d01e204140cf84210ba6032c05284af223e0f4c04980f8809b0b94008803900d2008c6ff804f027a315201cc0110012000c08d804d02ba057c01c826f00560b94011812101d21ff421080630df6389c878811681d329b44ba90b7016b0adc53e406380220024026826f0006018c4b98a6b216e0adc53d406380220b94004804d0c6e008c878834480730024078815f01ca068c008804d0c6e057408d8003223e00e401180e9084239e437d8e2700c6045c7f980b4822f171c88f85f70c0205440fb812f022e100426c852b01a9018e0ae801100120134078863702be039401c80231cf21bec38684e90a06411c07b84d909b6036c0b280b500c63b8c1c08667079603720b2c15d0022002402680f102be0394074862a82bf382431f802a82bb0044004804d0006041400f826f1532019485b82b914ed016e008805a82b705d433c4111822203ca0abc52d0131053e1f78e6f06fe12341de9079212e1c2c0ae8575092105365028afa80df357c1988d78801f003c2ab4001800201ba023c00f008d00de007803681eb000407a401f8002007a0a3c00122550516000816c81db00040764143800206820a0c0010f09029600080a4826f00047b6413380021062098c001061504b6000851e824f0004877412580021d32090c00105f5047e00087608233003c0984117801e1b6a089c0010f690446007856c8217000485d41098002233a083c00111c90416000890081ef000448540f180022412072c001117d0376000890881b7000447e40d5801e125a065c00111f103260008912818b000446940c380022372060c00111e102d600089028167000446040a7800223da051c00111c1028600088de813f000449e409980020d7a007c001001d02360088558810f010407240578022015c31d8481039a17fc00b40579f9a004431d84811d3e0bc40c48f5f00ae14748a58e051f8a0734087831d07de10e410d407380223f12038c001011901be3b0856302d9012e000808d037e000481d803f0e6643bc7ed8e451c8611ec036804b02e2019e037806701e101be000875880c32b7c15c8b028097087468d807300de059c0b8804b00c20ad400490b91d3e0b7c709861b0466002415781e101c205b41da82d90586098c164406182360024026816500ce01843b081f3054e3a7c06e8797225501be08d8009009a01cc0438fe300463a7c847912b0ec207cc21381f10ca605b416180b480db00042a24069802200041db40538012353c625823f1a65010e004822c807300441c5402b8a0e00461a7835b001e15042a18039043e447c399805300120d5c037806d0e5e063c011802b20ba3fdc02183bf00121ccc3978023223e0d6c296909f1f9a3c3c0c3818b0806004403481fd027a10446368bb918e6135c092831112e500ae004854100320d6c007802b03ca3f34119406f8c02447c2af850909b2188439782bb030e0bc2029c019007215042a1911f00de157c25f873303ea0d6c296835700a6180482e850909b2443c25d85ab08e61c4c35a8071070e0f041d783d5052200c42d28107092a3532038c72f08a101be01c8733223e150c2a08f0d00db13640379001205a1424082801b0396029a01ccecf0006150c2a080190072150c2a080190a4a1d3c80b83d51edd00e6293806d01aa030201bc63d01ed009e0c6875d0195009604c853c8003009c004879b000200948d28fb706b201c401b8c0912f21e0c2d58c071c7e303201bc79b004a00046048bff093e0bd4013814700120d6c02691a501463edc1ac82c3155629c440f8ab30346070c33b85b90b6e1be41a88f3d0d922a3c25a8ee6804b0d6c8d28fb70049009e8d2835b0f3600047db8bef004b3e441618112800301c40d88001031a0314051879b06b6433c8d286190072027c722803f043a009486f80a1006e009a04fc21f0006027a01cd1a500e200040c680a30f360d6c2d081470072087c04fc23d00d732a414c8cfa807300047228025076500de721847b007e07040f98317006e0a9c1224001800206c4064809f118642ac230879b00e2351400b8c630b8a05d414140018f3601ac06180390362036c064809f118642ac230831f07de4694089879b06b201ac25180b3014600e400086630d6e230c7db8071219e186c10d83870106) (ReplayFast.packedGroup 6 0xb7c4c6403f818a10742b2863500e6119437d86ff0e1a1c7411280e4805703bc21083870b4e15940a580ff027215f40cf845b0df6389c37f811d057238ec01f802b008e131402090b705c2256a023c2e100dd010602080b30a2a1224072404183520b844b5403f85c22632015c56501de10841c385a7029603fc09c857d0bfe335a013c26f0a2a1a6479086f0804b0b94011401586d61abc182836906ce383a008c0890017004400a802b004a002c10f40258022002c1e980090026005403f401187ae0094008800b004e057c01f8085091d00fe1ee857d02be002c0128011062a009c2ff847f072e0d72013c00902be009a012c03f0012057c00983d7004900fe0088009070e01c408582e507c24272008c12702be0024005801b1852012410f83d30261002e0208011024e002400b8011024e0104071803f0016002400983af1a8a021c03c81c9210213d40304041a06a0046008800d07b6011a008c04b008200440364041855601540048011015204e201fc011070e0024009803f00ae3c3c8518087025204ac024847d043a133c02082030522014a02bc00900ad01b6004829d00a10046004800b1c7e005a005c011001e16c41788e13030e022c25881d703a2002c03682e6811700442d88e131d3e003c004801307a6087c04684f50f1e0f540538a4913a60974761406d843a0f5425880f3132e453408c84df0a490046839800900260f5401f80108083095404540018762000201fc00909d200fc0488009008201b2048c4e900120d7400d808f866a30a201fd09d0e7e00fc19b810e810b0c541cd835c80db0e1c6a28fd502a5011e00a802a804f004c012c4f700f10056012804705ca00540138085001213dc00940158012005481d80d2802b011c004828f053200546794047811e0024036804700da003c3bd806d001240ec02b406d8012149c02880a900da009402a82aa80af015c009408f85ca37e401380fe808f0054023406985ca01a200fc4f300250046008801e80f3004403c408d8022037a044c0110139021600887708103004409b407f802208f203dc011162101ce008810880df00444cc406b8022261a034c0110145019e008894e80b7004404f403d802226ea000c3d1000200f4093802700560ebc00b403d804e00ac009852700a2012c02d400180060004025821e8003009c1ea803d006a000c00480230002018e85b82328003004405581470002423408f403d80c6009c01580670876004405580350006002411990b705be00f40a28147023e0b0c2de897312ce06e40724067802202ac01a80030012009c1da82330d9e42dc16f80ad028e047c070879680c7004400480ab006a000c013802b031a0f540b08f0f08fa018c0b786cf046602b485b81470002047c2118dce80c700ac01a818d05ce056c3ae83af18c63f04191402780c60f44033806905ca18fc01a800d20aa39d4013406987a2019c1728063001a01c482a801680cf0b9403383d500a201c414e81fb02863052033c01100c60b941e880090176008c055803507aa0b8409b803d028a051c09a863301ae36fc0724063804a18fc225405d8152014202dc29d00af328419a8c1480a30144012801280a304ec038817100dd0136089813a80870044092403380220262018c3490281006e00d8013038e0f4c80586810c9a004c19a8017005a2fa200dc01b0066004c25381c71766090462b81b7189a14bc627401b838e004c123829b091e006c1468c4a805b004423780991aa60d040bc401980260cd4087814f18a5004e5f780130031006e27390428033004467d802d011235ec00c8c59002e11bc04c8d6506820564811401981120064086821f000a35da00cc06b17de004e6bd8011002635741c38019021e005c2378d65013201141a0834906321b0c331801b07ee15d4859401b8cca32a200cc12720764462009c0111aba0bac1a0809908de019c00b401180321ccc009801101f900661a7801900360c3c0ec80310026000c508825100b6282a018c3d3002608d200dc01b0e660044673801303a2073c23e800b069e0c8200dc34f1bd5004e399805b00860044087834f043e0874039804d0c8e015c7e68e1305e2017421f84dd0312247c009801b0ed6394472782a100c601a41c3804300a207d4008852d045200c403d84730e261c5435a8657060a0b1c38f808480f707ec2d58bf103b6359a034c04306ae004422882ef0b39018e08889168087010c03140518e5e0d3c00880710d9e01441ab8deb00fe01a409e8fcd01ca01ec161814280d301c400886cf06ae01ec034407f802212e203dc3d500ae1142034c06318ad0156169826d045609d485b81d08087046c046403f80860aac1cd820280430154007c59f001e0b942b9803f02360f7400a821f07a60084023cc8b051a327a01fc57305ca0f7407f400f8ae200fc81d85fd0122003c2ff856b0b5e023c02380c71046074c631403f8b5e17fc01f85fd008e002c047891f18c5003e2b585710022003a031c0111bd901760089188809f048c07a404d8022452a01cc2770c9100d61ee8fcd21020f6c0048035000600e485b8786807300e42118035000600241eb8769043a087c09f81e1009603b40d28547015a302a01cc009006a000c55990b705722a0a01ace9f00123f3404e8147210241cc01c8023006a047c7b486fb0e1a))) (q (q (ReplayFast.packedGroup 5 0x35c01240098056002c00f801d14da06ac7108008803b00c400f80110b7a013c00e81c313d90076018801f002200cc00e80c8806716f40e1401f87b20b0c00f403180162992017c01f0037006c016c0090057002c539401b8586006a014c00b0045006e31f8e0900350026004801f801629c2004c0090022118c006801e8037002c4b34009806a002416189668033002c5364017834a068c01e400787aa0192000c00702c2000474f8017043a428a00bd0a3000e005c01a80fe802f001c0ba80490202120c024800702ea04047ea82e5001a3f64093801708f612140f1803700621d5c08a8c62802f001c0ba8049020203447f48fd505ca00340438127002e318c0198df1204e18847284017869200ca003ce9f024e001c0068016800f11bc1d7801b010e049c0068013021e07b4019814f037a0d04370802b045200645f48c4d005a355c6a980290d861aec2a480cf096a0114003867f00ea01dc27584ed00d2016a00cc00d0026006c093802b04520ebc04381ed037a006419a85491766313c25a804520460bdc32684eb09a21c3c2638079187e07d41c781d5009900ae6ad833518ad006e0068013021a006c0478cf4802b004400580151d3e25d200ac03d002a00bc03e80390056000c85c8062805700f4017807d08c60034015801f12f500e601e802f00fa00540d289670a2a09bc26582e512f500be005803d034a00ac4bd826709e60ab420686fb12ce1b1c19e830f1be2118c0ab402b85ca0056231803d027a01c400a802f09e613c427b897b004625cc0a484250d12259c37d8e270d8e00e44bc803f061e0ce402083c1005625ba020c033068200341ef8387087231b402f8c7f0eaa020a01cc02308c6003406c90f102a900be00a8463007a01c409e8033020600bc0118967084a1a2409680af0df61b1c19e830f008500be01e89a508c600cc006894b005e101c3b2841d0b8e252402c895118d2118c01e8033005e10740068c6f04e600240d28637023a1c7405f80bd0a7200e405b84c30ebd00be01e8103128a3a7437d86c7067a0c3c6f84015807a04f40d28637081641c437c86fb0dfe1ba4363811d0e3a0104011877d0efe002427b80fb092610dc05f833f093e00bc30685110a1e05fc04a8097002a0faa020c03d20e21bec713813d20d500fe2318df1006500f600580e48057169c231838707be00ac01f803d05723e644a3403d85ca00f201fc03d05ca00f401582b9128e0b840708dfc807b00ac2b2803f007a1bec37f870d0e3a01044a98067044a008a020c04700820b7c0704041857237f402040479f320ae4020403d834a1ff4893803c808300ac4a389951ea2) (ReplayFast.packedGroup 4 0x1e008800b000e003c004801b0465003e005802712e9001e008800f003e002400d801500160adc54182e1000d003e005801f12ea0adc007401f801600a400d8233001600440008029003600ac0d282ad0df6389c10f800d2172008c025802d0d36007c1ea82fe805b0044005873b004500ae00580b512e900a600880090baa0034137807b0025009e1618aaa801f2ab453e800f046d00961e98002803f03bc2108155013602e40b140078102001a00dd0b7000d006612f8006800b0b4c1364003803e006c00280250032000c0468e9d0df61c34005802305be3f9450740198032009a001c0190006009e0058a1e804b002c0834003803e00940058003019a2862012c08d01820654083401f80060f441ec8019228e15f4028401980320b9400f80e70051007e17280710262000c0008c148037002c50c401980162552004c0b1004d001e00480071dfe0052004c01f000f0024170802b003641cc003800905be00644b3894500d63b9401e400780120b7c00d8019009e001c00ec631083e03ac1f385690eee1bec1cf8e27066a12cc014401b8032006c0178ace80130024005896720e600c4004800b12ce007401683db14d9007674f82e5004629b404480cb026a0bf2004c0091d3e0062004c011005e18dc231800d0062002401084070016)) (q (ReplayFast.packedGroup 2 0x3c431b800d00420b8420380d701b5000e00590b9000200f4078801701ee00741ea810480030014001800b000241cc3298292800b00440018e090c7e187401a8001000e0024352801b003200143b4805c800f002c0019073006a2ab455585630ed20142001c00b000e166c0018643007616642d98f330049) (ReplayFast.packedGroup 1 0x74f8011001600040068003006a004c704863f09e603da001c00b000200f400182c301b9000e0018011001642e40118001007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24620 : (runProg 6 (evenMask 217) (s24620,get4 s24620 0) p24620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4262 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5179,Z980,Z980⟩,⟨Z2344,(R (R Z6847 u68 68) u98 98),Z2344,Z2344⟩,(R u94 Z3223 94)⟩,⟨⟨(R u38 Z267 38),Z4644,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1274,(R Z5350 u86 86),Z1274,Z1274⟩,⟨(R u113 Z2528 113),Z7032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R Z509 u90 90),(R Z4792 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u38 Z1729 38),Z5851,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2800 u102 102),(R Z7218 u99 99),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3762⟩,⟨⟨(R u15 Z735 15),Z4958,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2133,(R Z6563 u98 98),Z2133,Z2133⟩,⟨(R Z3016 u90 90),(R (R Z7594 u98 98) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4306 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨Z2361,(R Z6898 u116 116),Z2361,Z2361⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z331 79),Z4700,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z5406 u86 86),Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R (R Z7085 u88 88) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3587⟩,⟨⟨Z562,Z4842,Z562,Z562⟩,⟨(R Z1920 u102 102),(R Z6015 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z7292,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u15 Z763 15),Z5033,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2163 108),(R Z6691 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),(R Z7755 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z2387,(R Z6936 u98 98),Z2387,Z2387⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z378 u40 40),Z4736,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5490,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2652,(R Z7135 u98 98),Z2652,Z2652⟩,Z3649⟩,⟨⟨(R u79 Z647 79),Z4904,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,Z6103,Z1977,Z1977⟩,⟨(R u104 Z2888 104),(R Z7459 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5058,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6731 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3140 63),Z7814,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4494,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5312,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R u65 Z452 65),Z4765,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5643,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2743 113),Z7172,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨Z708,Z4934,Z708,Z708⟩,⟨Z2083,Z6231,Z2083,Z2083⟩,⟨Z2977,(R (R Z7533 u88 88) u99 99),Z2977,Z2977⟩,Z4004⟩,⟨⟨Z948,(R Z5083 u86 86),Z948,Z948⟩,⟨Z2300,(R (R Z6769 u68 68) u98 98),Z2300,Z2300⟩,(R Z3201 u30 30),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4282 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z984 28),Z5190,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2349,(R (R Z6881 u68 68) u116 116),Z2349,Z2349⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z295 u102 102),Z4656,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R Z5391 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2532 113),Z7038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨(R u15 Z518 15),(R Z4797 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1787 u36 36),Z5859,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7251 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3767⟩,⟨⟨(R u79 Z743 79),Z4964,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2141,(R Z6587 u99 99),Z2141,Z2141⟩,⟨(R u63 Z3023 63),Z7622,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4059 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,Z5220,Z1063,Z1063⟩,⟨(R u38 Z2365 38),(R Z6903 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z341 79),Z4710,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R Z5412 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R Z7093 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3596⟩,⟨⟨(R u108 Z595 108),Z4883,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 Z1931 38),Z6031,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),(R Z7318 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),Z5039,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2169,Z6711,Z2169,Z2169⟩,⟨(R u28 Z3080 28),(R Z7765 u98 98),(R u28 Z3080 28),(R u28 Z3080 28)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1100 u30 30),Z5297,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2396 u102 102),Z6945,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4744,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨(R Z2671 u36 36),Z7146,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3680⟩,⟨⟨(R u79 Z660 79),Z4914,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2007 104),(R Z6135 u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),(R Z7486 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3950⟩,⟨⟨(R u26 Z875 26),Z5067,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z2275 108),(R Z6744 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3154 127),Z7838,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R Z5320 u86 86),Z1186,Z1186⟩,⟨(R Z2477 u44 44),(R Z6999 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3395⟩,⟨⟨Z472,Z4771,Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5705,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,(R Z7192 u98 98),Z2753,Z2753⟩,Z3733⟩,⟨⟨Z712,(R Z4939 u86 86),Z712,Z712⟩,⟨Z2090,(R Z6379 u88 88),Z2090,Z2090⟩,⟨(R u26 Z2984 26),(R Z7542 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4028⟩,⟨⟨Z961,(R Z5087 u86 86),Z961,Z961⟩,⟨Z2317,(R (R (R Z6796 u68 68) u88 88) u98 98),Z2317,Z2317⟩,Z3209,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4292 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z988 28),(R Z5200 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u38 Z2353 38),Z6885,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u63 Z3240 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4672,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z5397 u86 86),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R u113 Z2536 113),Z7047,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨(R u79 Z539 79),Z4806,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u38 Z1873 38),Z5870,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2811 63),(R Z7256 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3794⟩,⟨⟨(R u79 Z748 79),Z4988,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2145,Z6607,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z7631 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4344,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z5245,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2371,(R Z6914 u116 116),Z2371,Z2371⟩,(R u63 Z3267 63)⟩,⟨⟨Z349,Z4720,Z349,Z349⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5416 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2576 113),Z7101,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3633⟩,⟨⟨(R u15 Z619 15),Z4888,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1941 38),(R Z6063 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2866,Z7397,Z2866,Z2866⟩,Z3874⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5048,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 Z2178 108),(R Z6716 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3109 108),(R (R Z7773 u99 99) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4460,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1154,Z5304,Z1154,Z1154⟩,⟨(R Z2400 u102 102),(R Z6951 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3324⟩,⟨⟨(R u65 Z434 65),Z4749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),Z5506,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2707 49),Z7151,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨(R Z694 u30 30),Z4919,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6159 u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2947 113),(R Z7500 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3980⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5071,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6748 u68 68),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3165 127),(R Z7852 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4512,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R Z5325 u86 86),Z1194,Z1194⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7010,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3451⟩,⟨⟨Z486,Z4780,Z486,Z486⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z5828,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u38 Z2765 38),Z7201,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3739⟩,⟨⟨(R u94 Z717 94),(R Z4946 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2108,(R Z6411 u98 98),Z2108,Z2108⟩,⟨Z3002,(R Z7553 u88 88),Z3002,Z3002⟩,Z4036⟩,⟨⟨Z967,Z5100,Z967,Z967⟩,⟨Z2327,(R (R Z6805 u68 68) u88 88),Z2327,Z2327⟩,Z3215,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4300 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z5204 u86 86),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u38 Z2357 38),(R Z6892 u99 99),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z308 15),Z4688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5401 u86 86),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2541,Z7052,Z2541,Z2541⟩,Z3542⟩,⟨⟨(R u79 Z551 79),Z4812,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,(R Z5963 u68 68),Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z7279,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3827⟩,⟨⟨Z758,Z4999,Z758,Z758⟩,⟨Z2155,Z6659,Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z7744 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4360,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,Z5256,Z1080,Z1080⟩,⟨Z2380,(R Z6929 u116 116),Z2380,Z2380⟩,(R u127 Z3291 127)⟩,⟨⟨Z365,Z4732,Z365,Z365⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5447,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u49 Z2608 49),(R Z7129 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3642⟩,⟨⟨(R u15 Z630 15),Z4900,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6087,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2882 u40 40),(R (R Z7408 u88 88) u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5054,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2214 u44 44),(R Z6727 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),Z7806,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4144⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4484,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1171,Z5308,Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6957 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3335⟩,⟨⟨(R u65 Z446 65),Z4753,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1481 94),Z5628,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2732 113),Z7168,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨Z702,Z4924,Z702,Z702⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6211,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7527 u88 88) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3988 u86 86)⟩,⟨⟨Z917,(R Z5076 u86 86),Z917,Z917⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6754 u68 68) u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3194,(R Z4191 u86 86)⟩⟩,⟨⟨⟨Z261,Z4634,Z261,Z261⟩,⟨(R Z1204 u32 32),(R Z5346 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u49 Z2524 49),Z7015,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z503,(R Z4784 u86 86),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2771,(R (R Z7212 u88 88) u116 116),Z2771,Z2771⟩,Z3758⟩,⟨⟨(R u15 Z728 15),(R Z4950 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2116,(R Z6539 u98 98),Z2116,Z2116⟩,⟨Z3012,(R Z7563 u88 88),Z3012,Z3012⟩,Z4046⟩,⟨⟨Z976,Z5174,Z976,Z976⟩,⟨Z2338,(R (R Z6840 u68 68) u98 98),Z2338,Z2338⟩,(R u94 Z3219 94),Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4264 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),Z5183,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2345,(R (R Z6860 u68 68) u116 116),Z2345,Z2345⟩,Z3224⟩,⟨⟨Z275,Z4646,Z275,Z275⟩,⟨(R Z1282 u90 90),(R Z5351 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2529 113),(R Z7034 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R Z510 u90 90),(R Z4794 u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u38 Z1730 38),Z5852,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2801 u86 86),(R Z7224 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3763⟩,⟨⟨(R u15 Z739 15),Z4959,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2134,(R Z6567 u98 98),Z2134,Z2134⟩,⟨(R Z3017 u90 90),(R Z7596 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5215,Z1025,Z1025⟩,⟨(R u38 Z2362 38),Z6899,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z334 79),Z4704,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1343 28),(R Z5408 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2546 49),(R Z7089 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨Z565,Z4847,Z565,Z565⟩,⟨(R Z1922 u102 102),(R (R Z6019 u68 68) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7293 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u15 Z765 15),Z5034,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2165 108),Z6695,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3063 127),(R Z7758 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1089,Z5294,Z1089,Z1089⟩,⟨Z2390,Z6938,Z2390,Z2390⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z379 u40 40),Z4738,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5491,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2658,(R Z7136 u98 98),Z2658,Z2658⟩,Z3651⟩,⟨⟨(R u79 Z648 79),(R Z4905 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),(R Z6115 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),Z7466,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5060,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2271 108),(R (R Z6734 u68 68) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3151 127),(R Z7815 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4496,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z5314 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2454,(R Z6993 u98 98),Z2454,Z2454⟩,Z3359⟩,⟨⟨Z459,Z4766,Z459,Z459⟩,⟨(R u94 Z1536 94),Z5650,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2744 113),Z7175,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩,⟨⟨(R u94 Z709 94),Z4935,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2084,(R Z6311 u98 98),Z2084,Z2084⟩,⟨(R u26 Z2978 26),(R (R Z7535 u88 88) u99 99),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4018⟩,⟨⟨Z950,(R Z5084 u86 86),Z950,Z950⟩,⟨Z2313,(R (R Z6776 u68 68) u116 116),Z2313,Z2313⟩,(R Z3202 u30 30),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4284 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z985 28),(R Z5193 u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u38 Z2350 38),(R (R Z6882 u68 68) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4660,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R Z5392 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2533 113),(R Z7039 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3500⟩,⟨⟨(R u15 Z519 15),(R Z4798 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1788 u36 36),Z5863,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7253 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3769⟩,⟨⟨(R u79 Z744 79),Z4965,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2142,(R (R Z6591 u99 99) u116 116),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7628,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z5221,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2366 38),Z6904,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3264⟩,⟨⟨(R u79 Z343 79),Z4712,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5413 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2551 49),(R Z7094 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3613⟩,⟨⟨(R u108 Z604 108),Z4885,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u38 Z1932 38),Z6035,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2855,(R (R Z7359 u98 98) u116 116),Z2855,Z2855⟩,Z3866⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5040,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2172,(R Z6713 u68 68),Z2172,Z2172⟩,⟨(R u28 Z3086 28),(R (R Z7766 u98 98) u116 116),(R u28 Z3086 28),(R u28 Z3086 28)⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4454,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨Z2397,(R Z6946 u88 88),Z2397,Z2397⟩,Z3317⟩,⟨⟨Z406,Z4746,Z406,Z406⟩,⟨(R Z1468 u30 30),Z5501,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2672 u36 36),Z7148,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3682⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R Z2029 u99 99),Z6139,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2940 113),Z7488,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3974⟩,⟨⟨Z887,Z5068,Z887,Z887⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6745 u68 68) u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),Z7839,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4504,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R Z5322 u86 86),Z1188,Z1188⟩,⟨(R Z2478 u40 40),(R Z7000 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3397⟩,⟨⟨(R u26 Z475 26),Z4772,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5819,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2756 38),Z7198,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3735⟩,⟨⟨(R u94 Z714 94),(R Z4940 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2102,(R Z6387 u88 88),Z2102,Z2102⟩,⟨Z2992,(R (R Z7543 u88 88) u116 116),Z2992,Z2992⟩,Z4030⟩,⟨⟨Z964,Z5095,Z964,Z964⟩,⟨Z2318,(R (R Z6802 u68 68) u88 88),Z2318,Z2318⟩,(R u94 Z3210 94),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R Z5201 u86 86),Z989,Z989⟩,⟨Z2354,Z6886,Z2354,Z2354⟩,(R u63 Z3241 63)⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨(R u26 Z1296 26),(R Z5398 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2537 113),Z7049,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨(R u79 Z543 79),Z4809,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u38 Z1875 38),Z5872,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2814 63),(R Z7264 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u79 Z750 79),Z4989,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2146,Z6615,Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z7632,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4348,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5246,Z1075,Z1075⟩,⟨Z2375,Z6915,Z2375,Z2375⟩,(R u63 Z3269 63)⟩,⟨⟨Z353,Z4724,Z353,Z353⟩,⟨(R Z1393 u95 95),(R Z5417 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7104 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3637⟩,⟨⟨(R u15 Z620 15),Z4890,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1942 38),(R Z6067 u99 99),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2872,(R Z7398 u88 88),Z2872,Z2872⟩,Z3875⟩,⟨⟨(R u79 Z793 79),Z5049,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2181,(R (R Z6717 u68 68) u88 88),Z2181,Z2181⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7793 u99 99),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4132⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4464,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1155,Z5305,Z1155,Z1155⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6953 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325⟩,⟨⟨(R u65 Z437 65),Z4750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1478 94),Z5507,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2719 49),Z7159,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩,⟨⟨(R Z695 u30 30),Z4920,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2064 104),Z6163,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3982⟩,⟨⟨(R Z913 u86 86),Z5072,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u108 Z2280 108),(R Z6749 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3166 127),Z4188⟩⟩,⟨⟨⟨Z247,Z4624,Z247,Z247⟩,⟨Z1195,(R Z5326 u86 86),Z1195,Z1195⟩,⟨(R u49 Z2509 49),Z7012,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨Z492,Z4781,Z492,Z492⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨(R u38 Z2767 38),(R Z7202 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3742⟩,⟨⟨Z719,(R Z4947 u86 86),Z719,Z719⟩,⟨Z2109,Z6435,Z2109,Z2109⟩,⟨Z3003,(R Z7556 u88 88),Z3003,Z3003⟩,Z4038⟩,⟨⟨Z969,Z5120,Z969,Z969⟩,⟨Z2328,(R (R Z6808 u68 68) u98 98),Z2328,Z2328⟩,(R u94 Z3216 94),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4302 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5205 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2358,Z6893,Z2358,Z2358⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z309 15),Z4692,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 (R u26 Z1303 26) 28),(R Z5402 u86 86),(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨(R u49 Z2542 49),(R Z7068 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3545⟩,⟨⟨(R u79 Z555 79),Z4831,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1911,(R (R Z5991 u68 68) u98 98),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z7288,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3828⟩,⟨⟨(R u15 Z759 15),Z5000,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2156,(R Z6663 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z5285,Z1082,Z1082⟩,⟨Z2381,Z6930,Z2381,Z2381⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z375 u40 40),Z4733,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u28 Z1402 28),Z5452,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2610 49),(R Z7131 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),Z4901,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z6091 u116 116),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R Z2883 u40 40),(R Z7409 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5055,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2218 108),(R (R Z6728 u68 68) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3127 63),Z7807,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4486,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5309,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3341⟩,⟨⟨(R u65 Z447 65),Z4755,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1482 94),Z5632,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2733 113),Z7169,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩,⟨⟨(R u94 Z703 94),Z4925,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6219,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3992⟩,⟨⟨Z922,(R Z5080 u86 86),Z922,Z922⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6761 u68 68) u116 116),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3198,(R Z4192 u86 86)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4636,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,(R Z5347 u86 86),Z1235,Z1235⟩,⟨(R u113 Z2525 113),Z7023,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R Z506 u90 90),(R Z4786 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5848,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2773 38),(R Z7213 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3759⟩,⟨⟨(R u15 Z730 15),(R Z4951 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2121,(R Z6547 u98 98),Z2121,Z2121⟩,⟨(R Z3013 u90 90),(R (R Z7564 u88 88) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4048⟩,⟨⟨Z977,Z5175,Z977,Z977⟩,⟨Z2339,(R (R Z6844 u68 68) u98 98),Z2339,Z2339⟩,Z3220,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4266 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,Z5188,Z982,Z982⟩,⟨Z2347,(R Z6861 u68 68),Z2347,Z2347⟩,(R u63 Z3232 63)⟩,⟨⟨Z284,Z4648,Z284,Z284⟩,⟨(R Z1283 u90 90),(R Z5360 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2530 113),(R Z7035 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨(R Z511 u90 90),(R Z4795 u86 86),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1736 u36 36),Z5853,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7226,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3764⟩,⟨⟨(R u15 Z741 15),Z4962,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2135,(R Z6571 u99 99),Z2135,Z2135⟩,⟨Z3018,(R Z7604 u99 99),Z3018,Z3018⟩,(R Z4057 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4310 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5218,Z1046,Z1046⟩,⟨(R u38 Z2363 38),Z6900,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z335 79),Z4706,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1367,(R Z5409 u86 86),Z1367,Z1367⟩,⟨(R u49 Z2547 49),(R Z7091 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u28 Z579 28),Z4879,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u38 Z1929 38),(R Z6023 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),Z7305,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),Z5037,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2166 108),Z6699,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3068,(R (R Z7763 u98 98) u116 116),Z3068,Z3068⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4444,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1092,Z5295,Z1092,Z1092⟩,⟨Z2393,(R Z6943 u116 116),Z2393,Z2393⟩,(R u127 Z3298 127)⟩,⟨⟨(R u104 Z383 104),Z4739,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u28 Z1414 28),Z5492,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2665,(R Z7143 u99 99),Z2665,Z2665⟩,Z3665⟩,⟨⟨(R u79 Z657 79),Z4906,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2002 u40 40),Z6119,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7484,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3895⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5065,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2272 108),(R Z6735 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3152 127),(R Z7816 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,(R Z5315 u86 86),Z1183,Z1183⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6997 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3392⟩,⟨⟨(R u26 Z465 26),(R Z4768 u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5689,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2745 113),(R Z7185 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨Z710,Z4936,Z710,Z710⟩,⟨Z2087,(R (R Z6363 u88 88) u98 98),Z2087,Z2087⟩,⟨(R u26 Z2981 26),(R (R Z7537 u88 88) u99 99),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4020⟩,⟨⟨Z952,(R Z5085 u86 86),Z952,Z952⟩,⟨Z2315,(R Z6777 u68 68),Z2315,Z2315⟩,(R Z3203 u30 30),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5195 u86 86),Z986,Z986⟩,⟨Z2351,(R Z6883 u68 68),Z2351,Z2351⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4664,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5393 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u113 Z2534 113),(R Z7043 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R u15 Z524 15),Z4800,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1789 u36 36),Z5864,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,(R (R Z7254 u98 98) u116 116),Z2806,Z2806⟩,Z3773⟩,⟨⟨(R u79 Z746 79),Z4979,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2143,(R Z6595 u99 99),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7629,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4061⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z5243,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2367,(R Z6907 u98 98),Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z344 79),Z4716,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5414 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2572 113),(R Z7097 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3620⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4886,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u38 Z1933 38),(R Z6047 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2859,Z7394,Z2859,Z2859⟩,Z3868⟩,⟨⟨(R u79 Z789 79),Z5041,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2174 108),(R Z6714 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3092 u44 44),(R (R Z7767 u98 98) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z152,Z4456,Z152,Z152⟩,⟨Z1130,Z5300,Z1130,Z1130⟩,⟨(R Z2398 u102 102),(R (R Z6949 u88 88) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3318⟩,⟨⟨(R u1 Z415 1),Z4747,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1469 u30 30),Z5503,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2673 u36 36),(R Z7149 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3683⟩,⟨⟨(R Z692 u30 30),Z4917,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6147,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2943 113),(R (R Z7491 u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3976⟩,⟨⟨Z906,Z5069,Z906,Z906⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6746 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3163 127),(R Z7849 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4508,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z5323 u86 86),Z1189,Z1189⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7005 u99 99),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3399⟩,⟨⟨(R u26 Z476 26),Z4776,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5823,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2761 38),(R Z7199 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3737⟩,⟨⟨Z715,(R Z4944 u86 86),Z715,Z715⟩,⟨Z2104,(R Z6395 u88 88),Z2104,Z2104⟩,⟨Z2994,(R Z7544 u88 88),Z2994,Z2994⟩,Z4032⟩,⟨⟨Z965,Z5098,Z965,Z965⟩,⟨Z2319,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2319,Z2319⟩,Z3211,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4296 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z990 28),(R Z5202 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2355,(R Z6887 u88 88),Z2355,Z2355⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z302 15),Z4680,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1297 26),(R Z5399 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2538 113),(R Z7050 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u79 Z544 79),Z4810,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u38 Z1879 38),(R Z5955 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),Z7268,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3800⟩,⟨⟨(R u79 Z751 79),Z4990,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2153,Z6623,Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R (R Z7733 u98 98) u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z5254,Z1077,Z1077⟩,⟨Z2377,Z6916,Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨Z354,Z4726,Z354,Z354⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5440,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u49 Z2597 49),Z7106,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3639⟩,⟨⟨(R u15 Z621 15),Z4894,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1943 38),Z6071,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2880 u40 40),(R (R Z7401 u88 88) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3877⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5051,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2187 u98 98),(R (R Z6721 u68 68) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3124,Z7804,Z3124,Z3124⟩,Z4140⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4468,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨(R u65 Z440 65),Z4751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1479 94),Z5508,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨(R Z696 u30 30),(R Z4921 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2065 104),(R Z6195 u98 98),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),(R (R Z7523 u88 88) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3984⟩,⟨⟨(R Z914 u90 90),(R Z5073 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6750 u68 68) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3177,(R Z4189 u86 86)⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4628,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1198,(R Z5344 u86 86),Z1198,Z1198⟩,⟨(R u49 Z2511 49),(R Z7013 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨Z496,Z4782,Z496,Z496⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,(R (R Z7205 u88 88) u98 98),Z2768,Z2768⟩,Z3745⟩,⟨⟨(R u15 Z726 15),(R Z4948 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,Z6443,Z2110,Z2110⟩,⟨Z3005,(R (R Z7561 u88 88) u116 116),Z3005,Z3005⟩,Z4040⟩,⟨⟨Z970,Z5168,Z970,Z970⟩,⟨Z2329,(R (R Z6815 u68 68) u116 116),Z2329,Z2329⟩,Z3217,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4304 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R Z5206 u86 86),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R u38 Z2359 38),Z6895,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z320 15),Z4694,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z5404 u86 86),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨(R u49 Z2543 49),Z7080,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3551⟩,⟨⟨(R u79 Z556 79),Z4835,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1918 u102 102),(R (R Z5995 u68 68) u99 99),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7290 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u15 Z760 15),Z5029,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2159 u44 44),Z6667,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3057 127),(R Z7746 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4364,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z5288,Z1083,Z1083⟩,⟨Z2384,Z6931,Z2384,Z2384⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z376 u40 40),Z4734,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u28 Z1404 28),Z5481,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2633 113),(R Z7133 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R u79 Z645 79),Z4902,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6095,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2884 u40 40),(R Z7410 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5056,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2219 108),(R Z6729 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3128 63),(R Z7812 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4488,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5310,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6967,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3351⟩,⟨⟨(R u65 Z449 65),Z4761,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1499 u95 95),Z5634,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2738 113),(R Z7170 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3708⟩,⟨⟨Z704,Z4930,Z704,Z704⟩,⟨(R u104 Z2076 104),(R Z6223 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2965,(R (R Z7529 u88 88) u98 98),Z2965,Z2965⟩,Z4000⟩,⟨⟨Z940,(R Z5081 u86 86),Z940,Z940⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6762 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R Z3199 u30 30),Z4194⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4638,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1236 26),(R Z5348 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2526 113),Z7026,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z507,(R Z4787 u86 86),Z507,Z507⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z7214 u88 88),Z2781,Z2781⟩,Z3760⟩,⟨⟨(R u15 Z731 15),Z4953,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2130,(R Z6555 u98 98),Z2130,Z2130⟩,⟨(R Z3014 u90 90),(R Z7566 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4049⟩,⟨⟨(R u28 Z978 28),Z5176,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2342,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2342,Z2342⟩,(R u94 Z3221 94),(R Z4254 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4268 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,Z5189,Z983,Z983⟩,⟨Z2348,(R Z6879 u68 68),Z2348,Z2348⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z294 u86 86),Z4652,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1285 u90 90),(R Z5361 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2531 113),Z7036,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨Z512,(R Z4796 u86 86),Z512,Z512⟩,⟨(R Z1786 u36 36),Z5857,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7249 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3765⟩,⟨⟨(R u79 Z742 79),Z4963,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2136,(R Z6579 u99 99),Z2136,Z2136⟩,⟨(R u63 Z3019 63),Z7611,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4312 u86 86),Z35,Z35⟩,⟨Z1048,Z5219,Z1048,Z1048⟩,⟨Z2364,Z6902,Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z340 79),Z4708,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R Z5410 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R (R Z7092 u88 88) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3595⟩,⟨⟨(R Z587 u44 44),Z4881,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u38 Z1930 38),(R Z6027 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),(R (R Z7310 u88 88) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩,⟨⟨(R u79 Z785 79),Z5038,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2168,(R Z6703 u116 116),Z2168,Z2168⟩,⟨Z3071,(R Z7764 u98 98),Z3071,Z3071⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4448,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5296,Z1095,Z1095⟩,⟨(R Z2395 u102 102),Z6944,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u104 Z394 104),Z4743,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5493,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2670 u36 36),(R Z7144 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3672⟩,⟨⟨(R u79 Z659 79),Z4908,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2006 104),(R Z6131 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z7485,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3911 u86 86)⟩,⟨⟨Z864,Z5066,Z864,Z864⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6738 u68 68) u98 98),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3153 127),Z7817,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1185,(R Z5319 u86 86),Z1185,Z1185⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6998 u98 98) u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3393⟩,⟨⟨(R u26 Z471 26),Z4769,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5690,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2750,(R Z7188 u88 88),Z2750,Z2750⟩,Z3722⟩,⟨⟨(R u94 Z711 94),(R Z4937 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2089,(R Z6371 u88 88),Z2089,Z2089⟩,⟨(R u26 Z2983 26),(R (R Z7538 u88 88) u99 99),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4024⟩,⟨⟨Z960,(R Z5086 u86 86),Z960,Z960⟩,⟨Z2316,(R Z6791 u68 68),Z2316,Z2316⟩,Z3208,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z987 28),(R Z5196 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2352,Z6884,Z2352,Z2352⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4668,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5395 u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u113 Z2535 113),(R Z7044 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3519⟩,⟨⟨(R u15 Z531 15),Z4801,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z7255 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3793⟩,⟨⟨(R u79 Z747 79),Z4984,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2144,(R Z6599 u99 99),Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R Z7630 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4340,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z5244,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2368 38),Z6913,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z346 79),Z4718,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5415 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2574 113),(R Z7098 u99 99),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3632⟩,⟨⟨Z618,Z4887,Z618,Z618⟩,⟨(R u38 Z1934 38),Z6051,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2860,(R Z7395 u116 116),Z2860,Z2860⟩,Z3873⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5047,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 Z2175 108),(R Z6715 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3100 108),(R Z7768 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨Z158,Z4458,Z158,Z158⟩,⟨Z1153,Z5303,Z1153,Z1153⟩,⟨(R Z2399 u102 102),(R (R Z6950 u88 88) u99 99),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3320⟩,⟨⟨(R u1 Z426 1),Z4748,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1470 u30 30),Z5504,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2706 49),Z7150,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨Z693,Z4918,Z693,Z693⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6155,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2946 113),(R Z7499 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3978⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5070,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u108 Z2278 108),(R Z6747 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3164 127),Z7851,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4510,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R Z5324 u86 86),Z1192,Z1192⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7007 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3434⟩,⟨⟨(R u26 Z478 26),Z4777,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5824,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2762,Z7200,Z2762,Z2762⟩,Z3738⟩,⟨⟨(R u94 Z716 94),(R Z4945 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2105,(R Z6399 u88 88),Z2105,Z2105⟩,⟨Z2997,(R Z7545 u88 88),Z2997,Z2997⟩,Z4034⟩,⟨⟨Z966,Z5099,Z966,Z966⟩,⟨Z2326,(R (R Z6804 u68 68) u88 88),Z2326,Z2326⟩,(R u94 Z3212 94),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4298 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),(R Z5203 u86 86),(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u38 Z2356 38),(R Z6891 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z305 15),Z4684,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1298 26),(R Z5400 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2540 113),Z7051,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R u79 Z550 79),Z4811,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1886,(R Z5959 u68 68),Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z7270,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4995,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2154,Z6627,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R Z7742 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5255,Z1079,Z1079⟩,⟨Z2378,(R Z6918 u88 88),Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨Z359,Z4728,Z359,Z359⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5441,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u49 Z2598 49),(R (R Z7128 u98 98) u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R u15 Z622 15),Z4899,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1944 38),Z6079,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2881,(R Z7407 u88 88),Z2881,Z2881⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5052,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2212 u44 44),(R Z6723 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),(R Z7805 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4142⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4482,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1168,Z5307,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6956 u88 88) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328⟩,⟨⟨(R u65 Z441 65),(R Z4752 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1480 94),Z5591,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2731 113),(R Z7167 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3699⟩,⟨⟨(R Z697 u30 30),Z4922,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6199 u99 99),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7525 u88 88) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3986 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5075 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6751 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3182,(R Z4190 u86 86)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4632,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1201,(R Z5345 u86 86),Z1201,Z1201⟩,⟨(R u49 Z2515 49),Z7014,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨Z498,Z4783,Z498,Z498⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2769 38),(R Z7211 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3756⟩,⟨⟨(R u15 Z727 15),(R Z4949 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2115,(R (R Z6535 u98 98) u99 99),Z2115,Z2115⟩,⟨Z3008,(R Z7562 u88 88),Z3008,Z3008⟩,Z4044⟩,⟨⟨(R u28 Z972 28),Z5173,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2330,(R Z6817 u68 68),Z2330,Z2330⟩,(R u94 Z3218 94),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4305 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R Z5207 u86 86),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,⟨Z2360,Z6897,Z2360,Z2360⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z328 79),Z4696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1308 26),(R Z5405 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2544 49),(R Z7082 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u79 Z557 79),Z4836,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1919 u102 102),(R Z6007 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z7291 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u15 Z762 15),Z5032,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2162 u44 44),Z6671,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7747 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4368,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,Z5290,Z1086,Z1086⟩,⟨Z2386,(R Z6932 u88 88),Z2386,Z2386⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z377 u40 40),(R Z4735 u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z5486,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u113 Z2635 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩,⟨⟨(R u79 Z646 79),Z4903,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6099,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2885 u40 40),(R Z7451 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5057 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2241 u99 99),(R Z6730 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3137 63),Z7813,(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5311,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6968 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5637,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2739 113),(R Z7171 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3710⟩,⟨⟨(R u94 Z705 94),Z4933,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6227,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u26 Z2972 26),(R (R Z7530 u88 88) u98 98),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z4002⟩,⟨⟨Z941,(R Z5082 u86 86),Z941,Z941⟩,⟨(R u108 Z2291 108),(R Z6763 u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R Z3200 u30 30),Z4196⟩⟩,⟨⟨⟨(R u38 Z266 38),Z4640,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1273,(R Z5349 u86 86),Z1273,Z1273⟩,⟨(R u113 Z2527 113),(R Z7031 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R Z508 u90 90),(R Z4791 u86 86),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R Z7217 u98 98),Z2790,Z2790⟩,Z3761⟩,⟨⟨(R u15 Z732 15),Z4954,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2131,(R (R Z6559 u98 98) u116 116),Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R (R Z7588 u98 98) u99 99),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4051⟩,⟨⟨(R u28 Z979 28),Z5177,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2343,(R (R Z6846 u68 68) u98 98),Z2343,Z2343⟩,(R u94 Z3222 94),(R Z4256 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24620 ok24620)
