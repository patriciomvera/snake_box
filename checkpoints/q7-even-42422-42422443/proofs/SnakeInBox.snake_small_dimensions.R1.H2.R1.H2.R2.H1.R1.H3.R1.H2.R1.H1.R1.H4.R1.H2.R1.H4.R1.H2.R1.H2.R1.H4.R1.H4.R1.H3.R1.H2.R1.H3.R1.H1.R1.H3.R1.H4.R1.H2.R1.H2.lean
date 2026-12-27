import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s24352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497560630) (lf 57349) (lf 57349)) (node (lf 6863008549520194945170) (lf 138546787287080) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045637) (lf 828737101985054728) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515480) (lf 891820483728162884) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 2885902347) (lf 8265042144118633463824) (lf 2885902347) (lf 2885902347)) (node (lf 136351858475188) (lf 9298167929425630068808) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 9003001974662858768392) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 5838921751) (lf 105565196386356) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 105013292728332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 7231871355800711905300) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 10805813393) (lf 783712100156768284) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285802479684) (lf 1004411580903374904) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1974385) (lf 945847186716491814) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 95667175669776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416622771) (lf 8265069185507607035956) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164807) (lf 666607518889443336) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018073) (lf 8117540277710028996676) (lf 17249018073) (lf 17249018073))) (node (node (lf 11745222791) (lf 9150548910053085855760) (lf 11745222791) (lf 11745222791)) (node (lf 1581237) (lf 9298239990318203011150) (lf 1581237) (lf 1581237)) (node (lf 68725987057693) (lf 882796790993436684) (lf 68725987057693) (lf 68725987057693)) (lf 8658034801)) (node (node (lf 14698111123) (lf 138550679928886) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 115461539381260) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 7748461254658811691028) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 56628003266567) (lf 927827290783072284) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510223439) (lf 972885278027612228) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 120952453726250) (lf 16846332147) (lf 16846332147)) (lf 3375485))) (node (node (node (lf 1105927) (lf 6862891436130552741904) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 8265069192104676802624) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769429) (lf 7231952413996934955016) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 1098989367538090058) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 9298276023513268551766) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 101162317971468) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (node (lf 972888033719779464) (lf 1004403881905946644) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712081637) (lf 7969903248337021779988) (lf 16712081637) (lf 16712081637)) (lf 3293511)) (node (node (lf 1342130966160039946) (lf 819754091852234792) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53331750363153) (lf 1099000918181838922) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187077582258228) (lf 990889780731052082) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 864780748316999696))) (node (node (node (lf 22541129293831) (lf 7600869285471334072336) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524816023607) (lf 7896134315027861192776) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 8117459179931387346952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 972892975481421906) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46732801187861) (lf 16107044904) (lf 46732801187861) (lf 46732801187861)) (node (lf 680003) (lf 1004384089891045384) (lf 680003) (lf 680003)) (node (lf 141302345474209) (lf 111057922768908) (lf 141302345474209) (lf 141302345474209)) (lf 3522833)) (node (node (lf 1269903) (lf 16107044948) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 1004400584578973734) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 882796790993469478) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 1581201) (lf 105558753935400) (lf 1581201) (lf 1581201)) (node (lf 51133264076883) (lf 115461539594322) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 909828285167910968) (lf 8121147479) (lf 8121147479)) (lf 14630469699)))) (node (node (node (node (lf 548883) (lf 105564055699520) (lf 548883) (lf 548883)) (node (lf 8929061901273685835922) (lf 1135043453861691432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632900) (lf 945830694041518088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872528070710259286072) (lf 8117477227315245695044) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1946296333) (lf 7896134284241535614992) (lf 1946296333) (lf 1946296333)) (node (lf 32439015923739) (lf 1080977167783460942) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 828743699054886924) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 14429642887) (lf 117659824472116) (lf 14429642887) (lf 14429642887)) (node (lf 113812943986823) (lf 105015306240012) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 8117315071340380995604) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 15101075617) (lf 85767544438812) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 972882535221231672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 1098969576328790054) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3506545))) (node (node (node (lf 73733) (lf 105562780467216) (lf 73733) (lf 73733)) (node (lf 134702322573461) (lf 8855446060660679245876) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 7969741112153366380552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 9003002007648207601732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 9150566924451595370512) (lf 1187857) (lf 1187857)) (node (lf 1482909) (lf 1080981565829988436) (lf 1482909) (lf 1482909)) (node (lf 8389369885) (lf 1098969576328445964) (lf 8389369885) (lf 8389369885)) (lf 8657969217)) (node (node (lf 8043618171440365453450) (lf 12482936890) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852101) (lf 122610042732556) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 9002839851673342902292) (lf 1958119) (lf 1958119)) (lf 3375425)) (node (node (lf 10847144912192706764806) (lf 1008892084881096732) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62127843434569) (lf 107759388057668) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 7969822200036403380274) (lf 16577880243) (lf 16577880243)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 9297861653864642740240) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 963875879145603136) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 828737105475076104) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732084845) (lf 1098989367538319434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (node (lf 1441222253865320504) (lf 9298239996915272777818) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1827035) (lf 945863679390810124) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 778273) (lf 136352864600136) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 1004411578487455764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664420122824) (lf 972858889278717972) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359055)) (node (node (lf 61026049810471) (lf 98961684070440) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 118760074313808) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 972875383295377458) (lf 139104933028083) (lf 139104933028083)) (lf 10940022812))) (node (node (node (lf 79791760605864921497911300) (lf 9297969740255699828752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279119913) (lf 9298086864632337252424) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139083) (lf 972852292208951304) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 990910672525819992) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182981059645083369476) (lf 102266258800686) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1728707) (lf 1004403881100640264) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 120952453726220) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229)) (node (node (lf 1564823) (lf 123159664394326) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 105014501408806) (lf 6241738765) (lf 6241738765)) (node (lf 7584210991) (lf 801732000385220646) (lf 7584210991) (lf 7584210991)) (lf 3408225)) (node (node (lf 1466419) (lf 1116998268757737512) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 990910671653404760) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 990893079265935416) (lf 7986667575) (lf 7986667575)) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 119857706909780) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 8265042160611307880494) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 1098953083653816328) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130745) (lf 972885277557784644) (lf 16712130745) (lf 16712130745))) (node (node (lf 3154239495) (lf 9150512881256066826256) (lf 3154239495) (lf 3154239495)) (node (lf 12550824091) (lf 8855401038958056620110) (lf 12550824091) (lf 12550824091)) (node (lf 8389369947) (lf 81369229328396) (lf 8389369947) (lf 8389369947)) (lf 2023647)) (node (node (lf 6107144219) (lf 138550545711156) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 107758515421196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 6789203541226405904404) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 160532187643908) (lf 6641611578635998052380) (lf 160532187643908) (lf 160532187643908)) (node (lf 131405532717199) (lf 891820484734795844) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 1098969576329019430) (lf 2105585) (lf 2105585)) (lf 3342709))) (node (node (node (lf 4630618117) (lf 117657408552976) (lf 4630618117) (lf 4630618117)) (node (lf 16443154581) (lf 864791189650931766) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 74772159741960) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 990900775847329862) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 9150666003643397701648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1135012671697354908) (lf 1080987063388209236) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 139103322218653) (lf 1098976173398310924) (lf 139103322218653) (lf 139103322218653)) (lf 17249050849)) (node (node (lf 85837127537679366701088780) (lf 117660629778496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 119310502125765) (lf 12818677772) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 7748515297854340235284) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 1035923583015338118) (lf 8855401011470265925660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434513) (lf 122608834707526) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 882803390747803698) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 927820693310341136) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 882780299124572168) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227619436) (lf 1098993765584617552) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161191059) (lf 12482723880) (lf 14161191059) (lf 14161191059)) (node (lf 17248559289) (lf 105015306608690) (lf 17248559289) (lf 17248559289)) (node (lf 53332555800657) (lf 1098986069003108364) (lf 53332555800657) (lf 53332555800657)) (lf 3211529)) (node (node (lf 188431) (lf 119860592590926) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 945837291984273428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549855944) (lf 7969939277134040809492) (lf 136355549855944) (lf 136355549855944)) (lf 3277139)) (node (node (lf 16040452239) (lf 864791188308672552) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 122610311200848) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641205941) (lf 7748515317645549535288) (lf 136905641205941) (lf 136905641205941)) (lf 12215148598))) (node (node (node (lf 110510650499205) (lf 7896071233846752313360) (lf 110510650499205) (lf 110510650499205)) (node (lf 11511308769138242404404) (lf 1080973869248577608) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 120410684874907) (lf 7969939270536971042824) (lf 120410684874907) (lf 120410684874907)) (lf 1056863)) (node (node (lf 810733704834072708) (lf 11677630510) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125357748953282) (lf 1004411577682149384) (lf 125357748953282) (lf 125357748953282)) (node (lf 942183) (lf 1098993765584617484) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 123159932829786) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383245) (lf 882810542271004722) (lf 5436383245) (lf 5436383245)) (node (lf 16175194343) (lf 7969822193439333613606) (lf 16175194343) (lf 16175194343)) (lf 3514795)) (node (node (lf 11289920813158069854226) (lf 1008916274136809512) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 46734814781461) (lf 1099000919121363032) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8117513249515194957880) (lf 16712130743) (lf 16712130743)) (lf 89620667334684)))) (node (node (node (node (lf 1335431) (lf 1008926174237950042) (lf 1335431) (lf 1335431)) (node (lf 3825639445) (lf 864790090139303988) (lf 3825639445) (lf 3825639445)) (node (lf 135804250415315) (lf 666607517010395144) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283577) (lf 7969939303522319876164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745239183) (lf 1080943082922999824) (lf 11745239183) (lf 11745239183)) (node (lf 1581243) (lf 9298140911126400680014) (lf 1581243) (lf 1581243)) (node (lf 68725987057749) (lf 81371108376588) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 10537361547) (lf 12214501430) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 111057050353676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958565) (lf 7969795161945964691476) (lf 958565) (lf 958565)) (lf 3326259)) (node (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 122608700489796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 107757508788266) (lf 7986896947) (lf 7986896947)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (node (lf 65424633258023) (lf 9150449853951027707962) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 7231925392399170682888) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 1098987168515063878) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 105563585773596) (lf 9731956873) (lf 9731956873)) (node (lf 516151) (lf 8855446079352376918102) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 101160438923276) (lf 138553297944732) (lf 138553297944732)) (lf 17248952545)) (node (node (lf 121506572230805) (lf 136352327729216) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512009) (lf 134148203995148) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 9002893894868871446548) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 2751782921) (lf 900815587817930792) (lf 2751782921) (lf 2751782921)) (node (lf 7584096337) (lf 111057050402890) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867061) (lf 909824986633027634) (lf 68727597867061) (lf 68727597867061)) (lf 734172510832263184))) (node (node (node (lf 11208417415) (lf 7895990169053459496976) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558581) (lf 9150666030031676768320) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221000) (lf 882780301003620360) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025498824900700) (lf 120953527566416) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161240211) (lf 688168) (lf 14161240211) (lf 14161240211)) (node (lf 17248559289) (lf 118760074371160) (lf 17248559289) (lf 17248559289)) (node (lf 106390194929471084095471648) (lf 111056043720716) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3244301)) (node (node (lf 1319055) (lf 138552290541646) (lf 1319055) (lf 1319055)) (node (lf 5436432453) (lf 990873288258060308) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 972858890620960788) (lf 7315742763) (lf 7315742763)) (lf 3178841)) (node (node (lf 1433745) (lf 900822184887795752) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 134148203995216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1117027414004498612) (lf 9002893914660080746552) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13423108168))) (node (node (node (lf 109960357789828) (lf 9150449830861283524624) (lf 109960357789828) (lf 109960357789828)) (node (lf 136902151184565) (lf 9150566955237920948296) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191345281055680184474) (lf 8117540244724680163336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974959)) (node (node (lf 810733704834072708) (lf 136351119769646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 972852292678778888) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 120953527566348) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 6509830173) (lf 136354475212896) (lf 6509830173) (lf 6509830173)) (node (lf 7315628101) (lf 1004421476105519154) (lf 7315628101) (lf 7315628101)) (node (lf 16040911055) (lf 7748515307749944885286) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 133602945179827) (lf 1080977167783411752) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 134155384815724) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 9002983986652628320312) (lf 16577781943) (lf 16577781943)) (lf 10939433000))))) (node (node (node (node (node (lf 155653) (lf 1008906383028650038) (lf 155653) (lf 155653)) (node (lf 8929061901273753084066) (lf 1008923970718318632) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995510293) (lf 882780298318807048) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 7748524331441874059332) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624270987) (lf 8855337954478412857360) (lf 13624270987) (lf 13624270987)) (node (lf 136352328261814) (lf 963883575726997582) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817045) (lf 1098953083654602760) (lf 53332555817045) (lf 53332555817045)) (lf 2105583)) (node (node (lf 12282159251) (lf 109963242962996) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 122605478772748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 747678907372978196) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 12953329821) (lf 810733698323644444) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1004413779926663224) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 972868784883367974) (lf 62129856946257) (lf 62129856946257)) (lf 3441009))) (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (node (lf 134702591025331) (lf 8855364995867386429492) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 9002677715489687502856) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018041) (lf 972885278900027460) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892706439) (lf 9298122862643030704144) (lf 13892706439) (lf 13892706439)) (node (lf 16980123829) (lf 9298276019115222040654) (lf 16980123829) (lf 16980123829)) (node (lf 8389369941) (lf 91264834125836) (lf 8389369941) (lf 8389369941)) (lf 8658034785)) (node (node (lf 12550627467) (lf 105565599039546) (lf 12550627467) (lf 12550627467)) (node (lf 48933703852103) (lf 122609640030220) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 56628540137479) (lf 9298086840443081441308) (lf 56628540137479) (lf 56628540137479)) (node (lf 7583965263) (lf 1004421477313478724) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 134148203872298) (lf 16443662547) (lf 16443662547)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 7084252365015470014480) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 8855365002464456196160) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 828737103596027912) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846119099) (lf 972888577434910794) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 119857237147676) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 8855446081551400173658) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1098979471933243404) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 14832345237) (lf 119860189937736) (lf 14832345237) (lf 14832345237)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 16175112393) (lf 909808495837659156) (lf 16175112393) (lf 16175112393)) (lf 3342663)) (node (node (lf 1342130966965346314) (lf 837768490630152232) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62127843385361) (lf 115455096930384) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434528969722038816768052) (lf 97863783284786) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 89619862028304))) (node (node (node (lf 40134926016521) (lf 810727103401459728) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136297) (lf 8265069196502723313736) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 909801896888844296) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050869) (lf 9002984000946279481426) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182836931262867980292) (lf 16643981352) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1614019) (lf 1004393985495842824) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 1098989367538040844) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178773)) (node (node (lf 1564827) (lf 16643981396) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 1004403883113906214) (lf 7315480645) (lf 7315480645)) (node (lf 13429788193594314408036) (lf 91264834158630) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139)) (node (node (lf 1974465) (lf 963875879145439272) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 115455969452114) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 909828287046959160) (lf 8121147447) (lf 8121147447)) (lf 15033720928)))) (node (node (node (node (lf 9518817189505810874372) (lf 981894680869027912) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1482805) (lf 810743596075876398) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 972852292208394248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872528070710125068344) (lf 909834884116725828) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9887580933094851559428) (lf 8043708236831480463376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 67623924949035) (lf 1117005965339295822) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869909) (lf 882786895388639244) (lf 6241869909) (lf 6241869909)) (lf 2056431)) (node (node (lf 14429905047) (lf 123157382692916) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 105015708942348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 747678909252026388) (lf 1990851) (lf 1990851)) (lf 3424553)) (node (node (lf 1008911880453062800) (lf 1008892084880736284) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644899552838074382) (lf 1004421476508172344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723024) (lf 9002956955159259398182) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3539313))) (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (node (lf 12416622741) (lf 9298167918430513791028) (lf 12416622741) (lf 12416622741)) (node (lf 9076798002144061571222) (lf 747672312182259720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 1098986069003436100) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 9298140877041540218896) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072757) (lf 1117010363385823316) (lf 2072757) (lf 2072757)) (node (lf 139103322218715) (lf 828760191729549324) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 120959097602060) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 7305793440084505690132) (lf 2023655) (lf 2023655)) (lf 3408193)) (node (node (lf 100617059360903) (lf 1080949679992766492) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523123217) (lf 122608700719172) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315731) (lf 8117396152626348228658) (lf 16846315731) (lf 16846315731)) (lf 3506557))) (node (node (node (lf 79187223900077411688054791) (lf 810727101253877776) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 135801968320663) (lf 1080969471202066496) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495457864) (lf 9002839845076273135624) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 70926889558125) (lf 972892974139195472) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10134659219) (lf 11677319208) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705568800) (lf 9150666047623862812768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827031) (lf 972885277557686284) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 221207) (lf 138551887888456) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1004413777510744084) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549855972) (lf 990873288056635412) (lf 136355549855972) (lf 136355549855972)) (lf 3440975)) (node (node (lf 11142328850567594819598) (lf 1008905279020367912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 118753631862864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320629) (lf 9002983983354093436978) (lf 136905641320629) (lf 136905641320629)) (lf 1335336))) (node (node (node (lf 9740205152082650513412) (lf 7084369458605781860368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023593) (lf 963880277192114248) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 990866690986868744) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 9003002018643323879512) (lf 1056891) (lf 1056891))) (node (node (lf 83418980840616371454885892) (lf 105564793733166) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1613893) (lf 882780300131205128) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 7248412684) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375389)) (node (node (lf 1826967) (lf 131955757547606) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 1099000915765919782) (lf 7315480589) (lf 7315480589)) (node (lf 7449927727) (lf 9002812839971183280166) (lf 7449927727) (lf 7449927727)) (lf 3440993)) (node (node (lf 32439284441139) (lf 1135012667535654952) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 118760074477656) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 101162318168120) (lf 16712130803) (lf 16712130803)) (lf 85766403588124)))) (node (node (node (node (lf 1335429) (lf 123156241842260) (lf 1335429) (lf 1335429)) (node (lf 3557187605) (lf 1008901980485746734) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151126) (lf 6124985639985762959368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 990899676335702084) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5301985295) (lf 963849490866536464) (lf 5301985295) (lf 5301985295)) (node (lf 16845856947) (lf 9150548944137946316878) (lf 16845856947) (lf 16845856947)) (node (lf 6241869853) (lf 945837291111350284) (lf 6241869853) (lf 6241869853)) (lf 2023615)) (node (node (lf 3959644179) (lf 102266795671606) (lf 3959644179) (lf 3959644179)) (node (lf 7896134315035445444742) (lf 122608700391436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 7231925398996240449556) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 160535408869380) (lf 810733700471226396) (lf 160535408869380) (lf 160535408869380)) (node (lf 131405532684431) (lf 1004411581708681284) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 97861903990826) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 172037) (lf 119856431841296) (lf 172037) (lf 172037)) (node (lf 1098979476296319124) (lf 9298023804341949300790) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 945830694041763848) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599027) (lf 108858899562566) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 10469310492) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1564735) (lf 1135030259721961556) (lf 1564735) (lf 1564735)) (node (lf 138553499295962) (lf 882806686598234124) (lf 138553499295962) (lf 138553499295962)) (lf 17249018097)) (node (node (lf 10478164982626875818004) (lf 119859653066816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490512069) (lf 7248535564) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 7969876226739257507860) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 8265123215508996046876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 972886377539240006) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 9002893911361545863218) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 1008885487810969616) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 8855401031261475225664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 7748515291257270468616) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020102025499227619420) (lf 990910671452045392) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013723795) (lf 12885426216) (lf 12013723795) (lf 12013723795)) (node (lf 1581217) (lf 105015709261880) (lf 1581217) (lf 1581217)) (node (lf 106390194929471084095537232) (lf 108857020432396) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3260681)) (node (node (lf 86441664369572614215221262) (lf 123159127523406) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 1004418175557320724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355549839560) (lf 8117513229723985657876) (lf 136355549839560) (lf 136355549839560)) (lf 3342675)) (node (node (lf 131403384938639) (lf 100061195714600) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 12818677840) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461493) (lf 7969876246530466807864) (lf 139104664461493) (lf 139104664461493)) (lf 12483584058))) (node (node (node (lf 79174032212100) (lf 8043645186436697161744) (lf 79174032212100) (lf 79174032212100)) (node (lf 11511308769138242388008) (lf 8265105225299742343240) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138003407855771) (lf 8117513223126915891208) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 85771907383428) (lf 117659421818926) (lf 85771907383428) (lf 85771907383428)) (node (lf 109964384813188) (lf 122604673957896) (lf 109964384813188) (lf 109964384813188)) (node (lf 942187) (lf 990910671452045324) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 7315628113) (lf 1004410480989077554) (lf 7315628113) (lf 7315628113)) (node (lf 16175194319) (lf 828753598149492774) (lf 16175194319) (lf 16175194319)) (lf 3539297)) (node (node (lf 11289920815357093109778) (lf 1117002666804314152) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135158293) (lf 120953527591004) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 945857084065988664) (lf 16577880279) (lf 16577880279)) (lf 981874339434151964)))) (node (node (node (node (lf 1204363) (lf 1080987066810892384) (lf 1204363) (lf 1204363)) (node (lf 7852204085) (lf 8855301945472603127860) (lf 7852204085) (lf 7852204085)) (node (lf 119311441748119) (lf 7748299118475156291592) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 8117513256112264724548) (lf 16712114393) (lf 16712114393))) (node (node (lf 13892722831) (lf 1134986279256752144) (lf 13892722831) (lf 13892722831)) (node (lf 1532085) (lf 8855446074954330406990) (lf 1532085) (lf 1532085)) (node (lf 53332555767837) (lf 1098959680723648524) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 12550643867) (lf 123157516910646) (lf 12550643867) (lf 12550643867)) (node (lf 1646665) (lf 12818448396) (lf 1646665) (lf 1646665)) (node (lf 827461) (lf 801722104780570644) (lf 827461) (lf 827461)) (lf 3359031)) (node (node (lf 30239724216359) (lf 7379562406379015110684) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 945863686705791044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 111056043720746) (lf 8255332435) (lf 8255332435)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 900825484228100160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 801715505831755784) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 972888576092667978) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 9298167937122211463254) (lf 516143) (lf 516143)) (node (lf 138553499295900) (lf 945857082320945164) (lf 138553499295900) (lf 138553499295900)) (lf 17248952513)) (node (node (lf 14832345243) (lf 138551351017536) (lf 14832345243) (lf 14832345243)) (node (lf 14564270277) (lf 134155384815628) (lf 14564270277) (lf 14564270277)) (node (lf 16712081639) (lf 891794095449096212) (lf 16712081639) (lf 16712081639)) (lf 3342661)) (node (node (lf 3825541129) (lf 927837185984806952) (lf 3825541129) (lf 3825541129)) (node (lf 6510223377) (lf 122609103142986) (lf 6510223377) (lf 6510223377)) (node (lf 66528305913909) (lf 7969903264829696196658) (lf 66528305913909) (lf 66528305913909)) (lf 783705504496336912))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 31339772813353) (lf 9298239982621621616704) (lf 31339772813353) (lf 31339772813353)) (node (lf 136354476007624) (lf 9002893888271801679880) (lf 136354476007624) (lf 136354476007624)) (node (lf 139105067245789) (lf 1098999263142838352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 14362001448) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 12818677855) (lf 565315) (lf 565315)) (node (lf 106390194929471083827036192) (lf 945866977925742604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293453)) (node (node (lf 1564833) (lf 14362001492) (lf 1564833) (lf 1564833)) (node (lf 6241787979) (lf 81371108990996) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 9002983966861419020308) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 1974447) (lf 1116994970222805032) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 134155384815696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 891813886658396216) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1335380))) (node (node (node (lf 109960827576454) (lf 7600959357463881646096) (lf 109960827576454) (lf 109960827576454)) (node (lf 105565532897460) (lf 9298140907827865796680) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 972852293551194120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 909407)) (node (node (lf 98966516703364) (lf 138550143057966) (lf 98966516703364) (lf 98966516703364)) (node (lf 47834058006599) (lf 1004421473286946824) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 134148204101644) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (node (lf 6241689613) (lf 1099000916571226162) (lf 6241689613) (lf 6241689613)) (node (lf 16040911023) (lf 7969876236634862157862) (lf 16040911023) (lf 16040911023)) (lf 3244397)) (node (node (lf 133603213615283) (lf 1135020364117164072) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610181) (lf 666607512983797768) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 990893080339775544) (lf 16577650871) (lf 16577650871)) (lf 138546787147816))))) (node (node (node (node (node (lf 155655) (lf 1080963977066709046) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 1080987063388209192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 891787497707765768) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 7969885260326791331908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624369291) (lf 9150485859658302554128) (lf 13624369291) (lf 13624369291)) (node (lf 136352328261812) (lf 981897974504915022) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321755) (lf 747678904554258444) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 14429642899) (lf 113261777895476) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 105014500835340) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 7748380189865518874644) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 15100813469) (lf 864776894657396764) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 122607895183416) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723052) (lf 990883183661285414) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3457393))) (node (node (node (lf 872488965) (lf 100065222246416) (lf 872488965) (lf 872488965)) (node (lf 12148170901) (lf 1008905279020630068) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 9002983993249698086980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892968591) (lf 8265123208911926280208) (lf 13892968591) (lf 13892968591)) (node (lf 1581213) (lf 981902372551442516) (lf 1581213) (lf 1581213)) (node (lf 6241820701) (lf 972868784883023884) (lf 6241820701) (lf 6241820701)) (lf 8658034753)) (node (node (lf 14698111115) (lf 109963645616186) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453641) (lf 118760074313740) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 8117396136133673811988) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 10847144912193109426215) (lf 963856087936303132) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436465169) (lf 990899676537126980) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 7231952437086679138354) (lf 16443662515) (lf 16443662515)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 7895909104260166680592) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 9150512907644345892928) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 7748461248061741924360) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 9002983996548232970314) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 9150593986731289870426) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 909834881834975244) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 990879889489084564) (lf 123158724870216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6107553867) (lf 882786897200971796) (lf 6107553867) (lf 6107553867)) (node (lf 16711983305) (lf 9002920916466635718676) (lf 16711983305) (lf 16711983305)) (lf 3162443)) (node (node (lf 1433647) (lf 864790088797028392) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 122609640030288) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676543674628493180980) (lf 1098976173398556722) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107212048072720))) (node (node (node (lf 9740061023700435124228) (lf 8264952072126085890064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 8855365006862502707272) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139091) (lf 909801898767892488) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 9003002015344788996178) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182981046450943836164) (lf 16912449576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 115454224498700) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277077)) (node (node (lf 1826971) (lf 16912449620) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 1004410480183771174) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 801731998506172454) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 1974417) (lf 981890277923356712) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 122609640243282) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896983) (lf 945857082321141816) (lf 7986896983) (lf 7986896983)) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 1008916278633300040) (lf 1106053) (lf 1106053)) (node (lf 3825639475) (lf 819750795330633774) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 990866690986311688) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 9002920942854914785348) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154255887) (lf 8265069165716397735952) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957909018) (lf 1135020364117213262) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605909) (lf 891794094777597964) (lf 68725718605909) (lf 68725718605909)) (lf 2056383)) (node (node (lf 963870385950048390) (lf 131953475846196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 122607894986764) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 9002758786880050085908) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 1368227) (lf 1116978477548240924) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 122607895412792) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706640) (lf 972868786225610790) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 113259361976336) (lf 1409392645) (lf 1409392645)) (node (lf 16443187381) (lf 9298239976024551850036) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061472918) (lf 9002758780282980319240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 945864778902536262) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 8855446040869469945872) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980025501) (lf 1008926169741606996) (lf 16980025501) (lf 16980025501)) (node (lf 123709890977949) (lf 882803388063301644) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873)) (node (node (lf 18143888187405) (lf 113262583201856) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 120952655151116) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892551) (lf 7453367392674450538516) (lf 1892551) (lf 1892551)) (lf 3440961)) (node (node (lf 819750800901554310) (lf 1134992876326518812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192783) (lf 1098986074036666436) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 882803388868755506) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 864770297587630096) (lf 9597689991) (lf 9597689991)) (node (lf 7010591510958326464662) (lf 1116998268757901376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 7305793433487435923464) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329366109) (lf 990907372917112912) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 12080021544) (lf 10403094675) (lf 10403094675)) (node (lf 1441222253865320480) (lf 9298276037806919712880) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827023) (lf 990899676335603724) (lf 1827023) (lf 1827023)) (lf 3408135)) (node (node (lf 221199) (lf 13825114190) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 81370236452884) (lf 120410416439435) (lf 120410416439435)) (node (lf 131956832239816) (lf 81371108868116) (lf 131956832239816) (lf 131956832239816)) (lf 3490127)) (node (node (lf 11745419407) (lf 1080962874132037672) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 122610042732624) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 1098976173398786098) (lf 139104933028069) (lf 139104933028069)) (lf 11678277678))) (node (node (node (lf 9740205152083120300036) (lf 7379562399781945344016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11511056563710617616424) (lf 981894675970031688) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 138003542139035) (lf 74774039101448) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 1098997064119713880) (lf 1056887) (lf 1056887))) (node (node (lf 10182981059645553156100) (lf 109962840309806) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 5704851525) (lf 1004410478170505224) (lf 5704851525) (lf 5704851525)) (node (lf 843877) (lf 134148203872268) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 1564815) (lf 136353804124246) (lf 1564815) (lf 1564815)) (node (lf 6241787973) (lf 107764957872170) (lf 6241787973) (lf 6241787973)) (node (lf 7449731119) (lf 7231952430489609371686) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 11289668611578937106450) (lf 109956800512040) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51132995624981) (lf 118754504335448) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 1098979471933440056) (lf 16712130791) (lf 16712130791)) (lf 810737553593761820)))) (node (node (node (node (lf 1138823) (lf 1008923975214694486) (lf 1138823) (lf 1138823)) (node (lf 7852171315) (lf 819754093865517108) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215052822) (lf 7231790284410349322248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018101) (lf 107759387934788) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956875) (lf 981863889644453904) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 9298122896727891165262) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 972858889278226444) (lf 68725718605853) (lf 68725718605853)) (lf 1958079)) (node (node (lf 6107389979) (lf 105565330604086) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 108864469516300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 7305712375291212873748) (lf 893029) (lf 893029)) (lf 3162419)) (node (node (lf 1315106070263562244) (lf 9297969746852769595420) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1071978770998051014) (lf 909834883244310596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 882806686598234154) (lf 7852679251) (lf 7852679251)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1008906378532257846) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 972852292208640008) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599019) (lf 1098987168514834502) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 95667980976156) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 532543) (lf 8265123247394833252438) (lf 532543) (lf 532543)) (node (lf 123160135155868) (lf 891813885987192844) (lf 123160135155868) (lf 123160135155868)) (lf 17249018081)) (node (node (lf 10478164982626875817996) (lf 123158187999296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14564270279) (lf 14966161420) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 8117450179329202356244) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 810743593928343592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965257) (lf 1004421477447696454) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867123) (lf 891810588123512882) (lf 68727597867123) (lf 68727597867123)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1080943082922639376) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 7969876220142187741192) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020102025499227553884) (lf 118754504278096) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161207443) (lf 13422362664) (lf 14161207443) (lf 14161207443)) (node (lf 2105537) (lf 107764958093380) (lf 2105537) (lf 2105537)) (node (lf 106389051217826615441096736) (lf 945864778902454284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3293449)) (node (node (lf 1319067) (lf 131955220676686) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 972858889748545556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 9002956945263654748180) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 1071961176664227982) (lf 1008906378532012072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 7248535632) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 8117450199120411656248) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 12886237248))) (node (node (node (lf 900799099506311300) (lf 8265006115321614434320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136901614297269) (lf 8265123239698251857992) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407790235) (lf 945830695786921992) (lf 138003407790235) (lf 138003407790235)) (lf 1007727)) (node (node (lf 98966516703378) (lf 123156980039726) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026930679425286276) (lf 945830694914506760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942147) (lf 118754504278028) (lf 942147) (lf 942147)) (lf 3359007)) (node (node (lf 2214830097) (lf 138553095848026) (lf 2214830097) (lf 2214830097)) (node (lf 6241787917) (lf 1004418177570586674) (lf 6241787917) (lf 6241787917)) (node (lf 16040943823) (lf 9002839861568947552294) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 102816619602099) (lf 1135017065582231592) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 122610311331932) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880247) (lf 9002956965054864048184) (lf 16577880247) (lf 16577880247)) (lf 1008895937198424092)))) (node (node (node (node (lf 1335435) (lf 85771570872336) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 9298023803242437673012) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 7969660047360073564168) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114361) (lf 945863681135755332) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222795) (lf 8265105194513416765456) (lf 11745222795) (lf 11745222795)) (node (lf 1532061) (lf 9150593980134220103758) (lf 1532061) (lf 1532061)) (node (lf 8389402717) (lf 801731996492808204) (lf 8389402717) (lf 8389402717)) (lf 8658067553)) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 6375997452) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 7231952420594004721684) (lf 2007269) (lf 2007269)) (lf 3424567)) (node (node (lf 56628003282983) (lf 9150449837458353291292) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 945863680263340100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 115454224498730) (lf 7718199347) (lf 7718199347)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 6420169578360718196752) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 8043681241621995257920) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 801715507710803976) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 990902974870585418) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170760) (lf 113260167282716) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581247) (lf 9150666042126304673878) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 972878680487821324) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 10805813397) (lf 113263120072776) (lf 10805813397) (lf 10805813397)) (node (lf 13490495625) (lf 1004393986301149204) (lf 13490495625) (lf 13490495625)) (node (lf 16175128777) (lf 9002902902068126203924) (lf 16175128777) (lf 16175128777)) (lf 3162439)) (node (node (lf 1333096278779019272) (lf 981880382318559272) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7583965201) (lf 1004418179181199434) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 945853783786258482) (lf 68727329169461) (lf 68727329169461)) (lf 810737552788455440))) (node (node (node (lf 13356032135) (lf 6862999522521609830416) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 9298276011418640646208) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 891787498379329544) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 134148204101712) (lf 16980599029) (lf 16980599029))) (node (node (lf 7748434236364146507923) (lf 14630469672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 105012487356424) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 972888576092618764) (lf 141302345474265) (lf 141302345474265)) (lf 3457297)) (node (node (lf 1826977) (lf 14630469716) (lf 1826977) (lf 1826977)) (node (lf 7315529803) (lf 122605479493652) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 9003001981259928535060) (lf 16846250187) (lf 16846250187)) (lf 3293529)) (node (node (lf 12953444497) (lf 900825483422728232) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970752647314) (lf 972892974609006674) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982748852) (lf 7969885253729721565240) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 14362632278))) (node (node (node (lf 109960827576452) (lf 900799095949033488) (lf 109960827576452) (lf 109960827576452)) (node (lf 1116998273120780468) (lf 8855446071655795523656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029609626) (lf 9002983960264349253640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 56630687883271) (lf 122604674187272) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 747678904822841364) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 6509830161) (lf 136355548954736) (lf 6509830161) (lf 6509830161)) (node (lf 7315431437) (lf 882810542673657912) (lf 7315431437) (lf 7315431437)) (node (lf 16040714415) (lf 882796793678037030) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 102816619585683) (lf 123151745450024) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 747672307484426248) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 9003002001051137835064) (lf 2039929) (lf 2039929)) (lf 819754099167117364))))) (node (node (node (node (node (lf 155659) (lf 1135007172595253302) (lf 155659) (lf 155659)) (node (lf 8929061900174174208146) (lf 1135030259721961512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 74772159496200) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466033208) (lf 909834882237677636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15944059559947) (lf 927820693713305616) (lf 15944059559947) (lf 15944059559947)) (node (lf 1531963) (lf 1008919572671791182) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 801722100888010764) (lf 68725987057755) (lf 68725987057755)) (lf 2105535)) (node (node (lf 12282159239) (lf 12080283700) (lf 12282159239) (lf 12282159239)) (node (lf 127007486189767) (lf 12818137100) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 7969741118750436147220) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 15100813457) (lf 900805692213231644) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 1004418177973239864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 91266713518118) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 102264245534736) (lf 1409359877) (lf 1409359877)) (node (lf 16443154611) (lf 1135006070466052148) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061571270) (lf 747672310303211528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16711884985) (lf 990899677409542212) (lf 16711884985) (lf 16711884985))) (node (node (lf 7600842263877932630150) (lf 8855419019271705673744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2072769) (lf 1008923970718318676) (lf 2072769) (lf 2072769)) (node (lf 68725718556701) (lf 91266713174028) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249)) (node (node (lf 14698373275) (lf 113262180548666) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 118753631862796) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 828743702544842772) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 10847144907794660253702) (lf 981870486714220572) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750412361) (lf 107764958199876) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 828760193340211250) (lf 16577880275) (lf 16577880275)) (lf 3441021))) (node (node (node (lf 2617434119) (lf 9150287701274697891856) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 9298086860234290741312) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 7969822176946659196936) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072701) (lf 990902975944425546) (lf 2072701) (lf 2072701))) (node (node (lf 3422740499) (lf 131951865233436) (lf 3422740499) (lf 3422740499)) (node (lf 1441187619047669792) (lf 9150666044325327929434) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1843423) (lf 107757508788236) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 270351) (lf 131954818023496) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 1004410478975811604) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081609) (lf 945837291111841812) (lf 16712081609) (lf 16712081609)) (lf 3457357)) (node (node (lf 25841409253391) (lf 900818886352863272) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 118753162035263) (lf 1728595) (lf 1728595)) (node (lf 112434676557187076642734132) (lf 8117540267814424346674) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1008895936393117712))) (node (node (node (lf 9740205138888510980100) (lf 8855247882485865283600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 9150512912042392404040) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 945830694042075144) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 1098993765584830546) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182981059645553156114) (lf 98967723868206) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1663171) (lf 860288693024784392) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 118753162035212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293461)) (node (node (lf 1237135) (lf 119861129461846) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 105014501179430) (lf 7315628107) (lf 7315628107)) (node (lf 7584211023) (lf 8117369124431514189862) (lf 7584211023) (lf 7584211023)) (lf 3375457)) (node (node (lf 131954281660560) (lf 1008911876090232872) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369429) (lf 1099000918718709842) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 972878680488017976) (lf 7986798679) (lf 7986798679)) (lf 16644333688)))) (node (node (node (node (lf 1138821) (lf 117658683621460) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 7379562416274619760686) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 74774038544392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130777) (lf 945863679390908484) (lf 16712130777) (lf 16712130777))) (node (node (lf 5301739535) (lf 8855364976076177129488) (lf 5301739535) (lf 5301739535)) (node (lf 11585104751532957843482) (lf 8265105228598277226574) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398294557) (lf 909808493555515404) (lf 51133398294557) (lf 51133398294557)) (lf 2023663)) (node (node (lf 3959660571) (lf 136351522422836) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 107764957872140) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 81369229508628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 1466531) (lf 1134992876326158364) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 1099000916973879352) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 9002983976757023670310) (lf 1974511) (lf 1974511)) (lf 3309941))) (node (node (node (lf 106501) (lf 9664364560) (lf 106501) (lf 106501)) (node (lf 134702591025301) (lf 837769591886659638) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 882780298319052808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 972886377069412422) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 9150593946049359642640) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072733) (lf 1080983764853276756) (lf 2072733) (lf 2072733)) (node (lf 139103053766813) (lf 97861903990796) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865)) (node (node (lf 51129237020685) (lf 12885590080) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933703852041) (lf 122610311200780) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892519) (lf 882786896194338836) (lf 1892519) (lf 1892519)) (lf 3473729)) (node (node (lf 1035927981531652258) (lf 8265105201110486532124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750412305) (lf 1099000917779185732) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 7748515314347014651954) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 900799095143464976) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925158) (lf 1135012667535818816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 7453367386077380771848) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672658419804) (lf 115455969345616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 12818571276) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 107759387836428) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 778267) (lf 117661569302606) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 122605479264276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136354878750920) (lf 1098959680724140052) (lf 136354878750920) (lf 136354878750920)) (lf 3162451)) (node (node (lf 16040452263) (lf 1135006070465789992) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 120952655151184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028021) (lf 882806687403638840) (lf 139104933028021) (lf 139104933028021)) (lf 12080930868))) (node (node (node (lf 110510650499207) (lf 7600923328666862616592) (lf 110510650499207) (lf 110510650499207)) (node (lf 94300641436780481776877608) (lf 1008916274136907848) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 138003407855819) (lf 1098953083654373384) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 1098999263142969436) (lf 1056879) (lf 1056879))) (node (node (lf 99516339626117) (lf 113261375242286) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115941660810297348) (lf 891787499385962504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 972892974139195404) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 1826959) (lf 138552827412566) (lf 1826959) (lf 1826959)) (node (lf 7315529797) (lf 1004403883919212594) (lf 7315529797) (lf 7315529797)) (node (lf 16175194347) (lf 828753596270444582) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 11289920815357227335731) (lf 981894675969933352) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327135158341) (lf 122610042896472) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 7969939296925250109496) (lf 16712130775) (lf 16712130775)) (lf 819744752848519196)))) (node (node (node (node (lf 1204359) (lf 1008923977362178134) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 837768492375031860) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 7453151213295266594824) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 1098986069003206724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731956871) (lf 1008885487811330064) (lf 9731956871) (lf 9731956871)) (node (lf 1126004372998078618) (lf 9150566958536455831630) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 990873288056143884) (lf 6510321749) (lf 6510321749)) (lf 9445859000902036996286)) (node (node (lf 10537361555) (lf 109963377180726) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 111063492804620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 801722102901522452) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 160535408967684) (lf 7084369465202851627036) (lf 160535408967684) (lf 160535408967684)) (node (lf 999912930287337614) (lf 107758515519556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 101160438923306) (lf 7852679219) (lf 7852679219)) (lf 3424633))) (node (node (node (lf 565253) (lf 131951059927056) (lf 565253) (lf 565253)) (node (lf 31339772796967) (lf 1135007169977679926) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 6789203534629336137736) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 945864780647383110) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 98966515908636) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 516155) (lf 9150566962934502342742) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 909828284765110284) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018049)) (node (node (lf 10537361557) (lf 131954281152576) (lf 10537361557) (lf 10537361557)) (node (lf 119310502125705) (lf 134153237331980) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 882786898073387028) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 3825541159) (lf 864786790262095912) (lf 3825541159) (lf 3825541159)) (node (lf 5436416017) (lf 1099000917913403462) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 9002902918560800620594) (lf 68727597867093) (lf 68727597867093)) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 6862972500923845558288) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 136354476007638) (lf 8117450172732132589576) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020088513050675347548) (lf 1098997064119550032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013756563) (lf 13825065000) (lf 12013756563) (lf 12013756563)) (node (lf 12953526433) (lf 115461539487826) (lf 12953526433) (lf 12953526433)) (node (lf 106390194929471084095537184) (lf 1098987168514752524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326217)) (node (node (lf 1319063) (lf 136353267253326) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1004421474092253204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 8117540251321749930004) (lf 7315742795) (lf 7315742795)) (lf 3424599)) (node (node (lf 1581231) (lf 864793387331960872) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 14966161488) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 882806689282687032) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 12885450816))) (node (node (node (lf 900799099506311300) (lf 8855301925681393827856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136902151184567) (lf 8855419050058031251528) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 9002956938666584981512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007711)) (node (node (lf 98966046916740) (lf 131953073193006) (lf 98966046916740) (lf 98966046916740)) (node (lf 125357547602052) (lf 1004418174752014344) (lf 125357547602052) (lf 125357547602052)) (node (lf 13060808272824844976194) (lf 1098997064119549964) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3490079)) (node (node (lf 4362346525) (lf 131956428636256) (lf 4362346525) (lf 4362346525)) (node (lf 7315529741) (lf 972875382422962226) (lf 7315529741) (lf 7315529741)) (node (lf 16040943791) (lf 882796791798988838) (lf 16040943791) (lf 16040943791)) (lf 3309923)) (node (node (lf 100617462112403) (lf 1008919572671741992) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 134148204101727) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 972878681830260792) (lf 16577781975) (lf 16577781975)) (lf 105557613084712)))) (node (node (node (node (lf 1335443) (lf 9664004112) (lf 1335443) (lf 1335443)) (node (lf 7852171285) (lf 8855337974269622157364) (lf 7852171285) (lf 7852171285)) (node (lf 119311441649815) (lf 8117233999950018412552) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 9002956971651933814852) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706443) (lf 8855401004873196158992) (lf 13892706443) (lf 13892706443)) (node (lf 2072763) (lf 9150666037728258162766) (lf 2072763) (lf 2072763)) (node (lf 6510321693) (lf 828753594659684364) (lf 6510321693) (lf 6510321693)) (lf 8658067521)) (node (node (lf 12550627475) (lf 136351656640566) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 14965932044) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 828743700665794580) (lf 1876165) (lf 1876165)) (lf 3211577)) (node (node (lf 30239724199943) (lf 900805693018800156) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465225) (lf 1004418178778546244) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 118753162035242) (lf 16577896691) (lf 16577896691)) (lf 3219847))) (node (node (node (lf 107762072748165) (lf 6715317483540607893520) (lf 107762072748165) (lf 107762072748165)) (node (lf 101717107957911) (lf 927847081992372288) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 9002812823478508863496) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250203) (lf 111057922818122) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 10469670940) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 9298239994716249522262) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 990893079265738764) (lf 794719) (lf 794719)) (lf 9482761497348356702400)) (node (node (lf 121506840682645) (lf 13422461000) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270217) (lf 1004400583371014164) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 909808493958610964) (lf 16711999689) (lf 16711999689)) (lf 3260743)) (node (node (lf 32438747488267) (lf 1008901980485435432) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192777) (lf 122609103372362) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389300) (lf 972875381953134642) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 819744752043212816))) (node (node (node (lf 1122313) (lf 7379508356586416799760) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 927851480038883400) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 7969885227341442498568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 8117540285406610391122) (lf 16980599005) (lf 16980599005))) (node (node (lf 1220629) (lf 15033172008) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 122604673400840) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 990902974870536204) (lf 123709890961569) (lf 123709890961569)) (lf 3490065)) (node (node (lf 1269911) (lf 15033172052) (lf 1269911) (lf 1269911)) (node (lf 5436432397) (lf 1099000914557960212) (lf 5436432397) (lf 5436432397)) (node (lf 137454927306954) (lf 1098959680724369428) (lf 137454927306954) (lf 137454927306954)) (lf 3359067)) (node (node (lf 16174817455) (lf 927847081589604392) (lf 16174817455) (lf 16174817455)) (node (lf 8929206034056095482002) (lf 990907373118521426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 891813888537444408) (lf 2023543) (lf 2023543)) (lf 14362894422))) (node (node (node (lf 2885787659) (lf 8043681215233716191248) (lf 2885787659) (lf 2885787659)) (node (lf 1116998273120780468) (lf 9150593976835685220424) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956382669815962) (lf 990866692060708872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 5838659591) (lf 102266661453876) (lf 5838659591) (lf 5838659591)) (node (lf 98530627489893313900199942) (lf 1099000913752653832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 6567788569145960087572) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 6510092321) (lf 138555109113976) (lf 6510092321) (lf 6510092321)) (node (lf 7315628045) (lf 1004410481391730744) (lf 7315628045) (lf 7315628045)) (node (lf 8855513644349823500462) (lf 9002893904764476096550) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473)) (node (node (lf 133603213631667) (lf 136347495596072) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 801715503818178568) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 1098979471933669432) (lf 66528305946681) (lf 66528305946681)) (lf 864790095440904244))))))
set_option maxRecDepth 524288 in
private def p24352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c63558e708e6f16bc39b4ead8a2a3ab2761c2b71d853ae616e8eb8819b147c06641d58586075223bc4c908ed0bc617182f086af0b9c1ab435185ce0d421a7c2e7069d0e5e2668396872b13341ca439b899a0e6a127c2c1049d094e160825284ab0b0412a43d785d20f5a14bc2bf052d06ce0c681b2835f06340d741b5831a06d2100c18f040108160c7820487bf0ba41ef43d985d20f620d6c18d03590c5e1728316885f132c217442d899610b2215c4cb08550936160824c84a30b041284209831e0822101c18f0405081e0c7820686330b9418c431585ca0c52188c2e506210c4e172831286a70b9c1a9435585ce0d521eec2e907b9109e26584268853132c21444e7898e139a23fc4c908fd11ee264847a88f3132423c447d899211f2740c2e71d01139626384e489c7131c27144e9898e13a27a0c2e51e813c861748f209d4b132c7524ebb831e3aea755c2c11d553a760c68e9c9e9f00f47494f4d80723c9c0784f4b828601f20d8c5390361363e6838d0d1b1e0ff46bf4f49806a0bba385c7990e151c763cc871c9e8f170c7a2c2ef0e721e3a6c5c0c31e1535e66bc8d8a9e871b9c3c741d38d2e074c0b84f4180ba14e418c42ef85b60bba79fc4bf0d56135a70cce1907ca0ffc1fd8d309c3338641f983ef1a6538666a884071c31245e48b88d487b70ba41ed4d079e7a35ec2038d069e7b0ffc1fd8d009af33cf468284071af13cf61f983ef1a013cee0bb8f2f821e04ca70dc3f31c351bce39a86f28c6305fc7974115822a18c41e4845e89b712fc26d42f580760bd279cc52f0a9d15c6220843712d115be2b8856f0a1d1dae3b587978f321e5a130cf3911a609844674f3984c609ac48a4f378a5e152a79ac03900e5338e1b1837d19c53cce69c8e2507ce387a798cd5d1c520fc47324f0b85b600d40748f0b05dd0f6e2d783da9b1734346c583f11afd0f6e06d83da9e5f12fc35584d71d8a0b32387c55900fe13dc0e087790e4e1c3a796c91f11c6097c49c4f2b81a20f72794c03901e63c9e00b80729e4b132c26384569e4701440d94f218992132c1eb4c798a6e14cc34b4c7385d203441ed4c7198e231cc1f38c7898e30fe41f68c709d7f1abc75f4f1f85d20f6a48bc91704be24aa36ac7650da93c7601c80789e37063429781ae9e3302340e546cb8a4a166411c84f703521b2c3bc4f178d3216e4329457b8af615dc287444b881e112a66fc07f038513ae35c84ea86c3337c1b08ccd06c633e21b0ccdf1e2e0d846674f1786ce337e6708cdf06f23312743ce87121e23f413089009e2b0afc2d085a5052d0da61b483651c4d1ce63b287389e270314019821f07e63a9c788cea301d11b9e3b286e69e1f16442c786969e1b199c2eb4f0b8e761ba639386e8990331cc64083ef18ad3c261bc837b181d3c1e28085030c893c1627d84fd0c893a2629c8e888733131c04d83989e071af42744f018f461e943c04eff8d3e0b2a77ec4bf0d4e0f1426c4efb8a2a156403f8ead03821c3437c4ef98c661ab434b4ef785ca133426583189de31af47784ef58c22188c34b4ef387fe03a238ac79d0e293bc6263818909d53bbe04d80bc9adb06ec0dc8d6c9ddb146428a8e2a8a27144c70a85171cb9144e28885131c2d1cde06d83de8da31b4439b4e71856a39c2775c2e500ae029418c41b1831a01740e781b09dd308f47444ee79c220df46734ee58e521c463d887109dc7056c0b680bc9dc31da42f1c7a50dd905462f181508e8b1d143a446338c6a18cc2874edf8ab615fa76ec18d03613a260c68e889c7f336470a8ed31c0d336666c836506c633aa66cce3f06fa336276dc55d06a60d3c00e863b0a1d3b666288c6d06c6318a76bc14d01653b5608884609da70dac1b18cc69da315a42c54e99899a029474c4ecf98a23b36636837d180d3b2e7658e1506f633aa765c37906fe331a764cce91cb20df47094ec7897e05fc73884d91d8b1cc43b7c7710edd054615c819b0ad2072c0a8823a9d8718c408a828c9d830afc3208ebf8ade1a5a75ec4c9057e190c34b4ebb8b5e036c1024eb98a4e01241814eb783723ad60c9806980d23ace37d86d18f3e1b42758c12b08ba191c25c4eaf997a37dc1bb8de69d5b00bc0cb477b8f261dea755c5fb02160942754c3f3018a03aa753c519043e065a752c5fb021610aa751c6ff0dcb1df437240fb8c1a185434b40f5867e01ea03ec0fb002203d203dc07d001a01ea750c4c709d53a7e30786210d2d3a76297824300b206ca74dc0cb01e10336171833b05e9032e06680cb02e13a662be8398873b13342be839c85e70b8c1794e83831e08a4741477f8b2e07c2384c4cd07311b2e36587088e831d943a047458f621dfa39ec79d0e890bde17182f68d871b0c39e47478f0e1d1a749c2e31d251c363ce870c9d2f08ac3a8c2cf05091b1636287509d2b0b8c17a4e938a420bda748c0cf01f11c163ce87048dbb1db43c386dc9d1f041408480209d1b041c08180209d17023405a4e8980ba06ca2eec7230f621e82166c2b50599175e2ee84fd0bad3a1e7438e8904ba2452744c9391d0f099c12c891e9d0b1104219896c9d07033c2d282049d03046408e83549cff10041f48df49cfb08f413f4e7b94fa0eec4414e7987660edc1cf888c9cef0ed41dc83a314c539d602a805902e139ce0148033005e2fea738c17f0595) (q (ReplayFast.packedGroup 6 0xe94440501185820b0c78d500f8a3e3d42806c4172017014c18b500986761542803c4630965401637f87770b7d400e2d185d4a0030cec1784fff86763ff628f82f09ff70afc1608ff981b616bc10440cd807a03327fbc77b0ac53fce23184b88e2f165c0618ff303e21c5c7fac6e701d13fce1318f4381d23d0c2e14ff18b4a080a7f7c55919bd1b6636c86fc9fdb00cc0748ea303293fae20b83351fd314b418b4fe781a203da5b4c5c316cf1ddc37f4b05960a2da41bb8b669fcb0cf47cf4fe38b861e4438181969fc3272412f8a189fbf233412f89009fbb0b0415e827a94cb15a42c44883856e18bc37b487b910621ec53183b1110121ee1e283ad10f5220e4418a65075e29f239dc73b032516a62d685a89fb718bc32a4fd99a3e087c6f64fd7811205d409a4fd582be11fa7c6c0931f193f4e384839b1ecf0d2c7b34fd1805206ec28c821b1f9f01ac7e6ceb303293b1e34e8ec69f971ad43144fc98d6a3f12146c10f0c5e0a323c3c1890f0d3f1e2fc82549f8b06142734fc3830e3a8211dc5e9020208ea3d8c4a90f613f062508a009f7f146c17741f79d1a00840fb82509f7b159c2c44fbb92f2251421e8968935b26b44b1843f1291391e7238fba9193042c2174487890e23227ddc94108762522723c445087225b2704c36106d238241be8e4681ab036406a8170935b1114220893e915f127424f8497135922467dd88af074222427ddc3bb074a2a727dccfb9159622c41d78a9e9f733ee41e283b115393ee645783ad11213ede2be80a507353e1609e80ca9ea700f407b4ed78e4a1caa764c17f1ea51db61d083bb076621ea2a9c4a90ac21a6c0bc83b91f0a1db476444b182ea1a6c04484b08aa3154427c85528dbb05d436f86f11dad02ce36e80b29f6b010c0d44fb3820609327d8c0cf04013ebe085842c9d8f135c76386529d931a74764474b85d20b9c23c4415882a1d2a7d6c1610e113dae37981348f63043c3178f6b02691db63b686750f613eae37986528ddb128437640fd856e1c8c364828d01fa07a41284fa982c211f27d3c1851f013e962b9830507353e8e01c8eb700413e8675b80729f3f00ec1794f9d819603da7cdc51d0bb13e663b087689f2f0b3409a8f958de21cc27c9c08f01653e2639d82ee896315847c441198d6212c208bc11702320082639c5a318e53e460b8824703a93b2e0318eca9f1f17cc34b4f8d8ada0e1a2d4c5a90d2d3e2e398876f09b53e2604685691d4d3e1e34781d49f0b128434e83029f071db43be8ed0851f043c317828e9f031ae42744f7f8d3e0b347bec6551ef71de439544158eae10527a3c17f1e8d3c0e0a68f028e771c0c39d4f799d1a094a7bbc09307113dd637080b29ee705dc2508f6e9ee3043c25081790ed2178c04481349edf0f147a34f338ace3cca781c2cd1e0602ca7b6c5691eb21e2c2c44f6b8caa1bce37987ac9ed314bc7b24f67860e143a7b2c0511db93b2676483029daf3b5c09a4f638a5e3b727b0c69f05993d7e29c83169ebb058405e4f5b82221254337c62d08c10be617c83408b1b0c141cd868f0859161e2c6866f0b0d3d660bb8f578d520b327aac4ad09d13c0e36f8730896312c47814f538d560b327a3c6ab059a3b141814f33811e0e1a796c51d0a9d3c8e3be858a9dc304d477083028f171ccc3c54f19830e13a2781c18509d13bfe2b3858a9de70c0c76dc76f0f113b560f0807a9da714bc7914ecb816a1b842c5445f8c5a117a764c6551d8f1de43b44ebf830a3a8275bc04d009e05c2753c0b30b121b86370878a9d1715cc1cd47b58a2e3d1a3d9c30508591ec63be85888f5f036c2d782068f4b003400b80f88f47194c288865483a70b0c0e9415184c605423cfc0291d6d1e7670c8f328f33009c77942b5856a3b1a3c9cecb1d910456260811486d30dac1b446358c6a3afa3c6c2bb1e3109861308f2c8f0f131c7814785856a3bfa3b8c4c11da91d960198ea68ec70d74769473585ce3b6a1a4c2df069113660bd8e8a860712fc26c42b985ba0c0a11dc2b90475072e15d81ca85970ad416542c9856a0b22163c2b5058d0f3e17083ce85ff0b7417f430185ba0c021e5c2e107950f4e17083d2879b0b841e64461898211821c3c4c5070d1cce39a87328dc31cd437041538ee2054a378c7710de11d363b8874c8e4f1dc43b146df8ee21b7a005c72700151c0e39387028daf1c9c36b47198e4e1c62363c7650d8d1d763b2875c8db71d9436d477d8f0e1e123aac7990ea91d5e3cc87568ef31e943d147618f4a1d82392c7a50e491bde3d886f68d931ec4364475f8f621d7a3a4c7b10e911c8e3d887228e371ec438d47778efa1e323adc77d0eb51c863be87208db31e4c36c471f8f3e1c7a27bc79d09ed1b063ce86c08e9f1e743a7467d8f6a19f23bac7b30cf91bde3d7867c89ef1dd427b46f58ef213da366c77709ed054e37b81528d931bd40a9404b8d9a012a005c6c900151b1e363800a8d831b0400546ed82f212fc26c87690f4a1bb408781330f4618bc32987670f621c8c10b828c9ea300f417b428d856e0a32147c2b7051d117e260845e8827130c2094415898610521c5c4c507150e26262838887a30b841e844d7897e135a269c4bf09a5135625f84d49e7f05fc79f42f585c60bd2275c4c709d53c8e0c68f229e570ba47954ee98a723ba277ec17d1df9) (ReplayFast.packedGroup 6 0x4236856805d0afa423285aca2310ce0ebc51450b380b206ca21ec43d0886256a858c7af04a942be0938296a15b017476e50a180b24282456c88f074222b2855c2cb20821822854c05b083e0c5a853c291040d4296007801500f1428e028804f04a91d0638387411d71428612181b29f1705fc7c5509f819e08127c5c6ab1f1639c2506c33900a6283284ece2b1c920d9467d509b80a60c522dac5b509ed282e061877e8e2f00bc505421d843a1c5a6dbc17b1b6d40be10c902e89630ef42584f6d8d523db2849c3fb21253a162b88e84a0f705f483d5099805e064a84bc22f1fb93dbe0be8f6e8e7b00dc39e4f55830a3d527b0c1771ec1425603f85590381424e28b832d05dd424623183549e3b014c19b8f1c9f5f17ec7d7487b8a5214ac34b43a9875221ea847c11d08f538160c284e498bf016c18943bf877e0cac1928e04877f317c18e8c548757057c0ab814487530efc1d483ab07862a6a1d4c3bf111a0ea445643bf87820efc1d3888ea11b14c418a508b80ae05c2844c3b3076e0ed44565087905610fc4174ee592f6252c21f89649b6f0b1c772878c9a7b30c46038efb18d928be5178213043e3712517ca2f1a9d345668a8215042634f268acd15043e36da3efc5a9040d1f763ee87df0a1d42160bb817b1039420e45c892f01c22402742ce8512f142066a5821f1cb541fe2ba850ea0fb1a2c384507b811a0f140598efc856b1aac15a507983121af427350778b4a175283ac08508d60d52839c6830d1619a2583c3e707fe0ff48398bae96072c0c1f383ff160d406e1ec84fd20352f467cb8b2f97a22cba5fad05900cd2f465fa837717a141ce5808b9ea0e32c341be8b8c8e771cec177506f845a1d427f0ca8915620ebc44c4a159fc2285282ac0111d292f961d189f6977b2ef45e2835d17c92fe65e0905517f1409e013902696cb132c2668b64a0db237c46d843311b141ae18d8078a0d303141f380e8a0cf0fcc2e15065847a081400b8a16a0c709d422b5061802e06ca82fc03301d1417611e905b859e09ea5b1c4cb099a2e047a08b62a027404c0355029806e40a282cc6d70e853f3e0218fce95570f9455550578b2a170a3cfc0430f3d41561ae8bdaa0a7103c5c0505180723c9c07b504f82864136115807c9e7f05fc35582cb1d8a3cfa7cbc4c709923e5a825c4c7099611525b2cb651e822e4a824cb09173d411e0288078a087033c10350199db61622114c5a5019e08a41034f978cce12ca77bc4cb09920f6479080170a063bda7bdc5a5040d3d7e057838510593d7626484cd06a20d3c00784fb05ed3c8e1dc89549e23131c2668f0392be25341d6896092eb132c2648736834f069c7818971094225d2781c489092a25ea761c5a50bb53ac6129820299bf05e459dcb2306052cde354856702f60ec4595cb1705952c8e76d858a96431aa41644b179e461cba58acf7b0ca501b6809806c961708f413d4b098996132456e4b0796762c8c580c5a31e412b7606883d8918717f422b473785d21cda392c21f0329121e029831287a312a41de808902ea1a6c7818f9685fb01747af41a79186121c46241a182aa3d7207fc049034d02462978a16809713dc03f870d19be0704170874f0d820f441e780ff0122068417e8ec30e4a012a506c52d06291b8e3a786e2825f00ec01e812f15ba3082097c03b0046283428c821f07e616540628b01025e31fc3b286f90e021bfc3a786e70eee0f447548eb10b8904be10f812f1d521b9437f87649603087c1f980c51415283601d8a0d19052b761bb8c18959f0ddc6a74a378966047425d4a2f842a345a50bc23d036528361bb8c6e94173c4475648c98bf623224ccc01506a51cf60178029180513ce2318f2a88bb146c01b8196834b0694587434983e206fe38a86f8834b2c047fd8b09160e030c1098acf0a3600dc16d81a5069206fc585822d20862cda0dfcb05057e0acc16082c3057a08dc0db8a2f141a28c40ca8289038e06fc15482ab0e021b1c4cc8a37008e05dc7b086c90e510d2658282bf05820b0c50a8a172032282a0d2c0c30426146c01b83f108060ff42038b2116562c9459b85a3034a2c2c0f6c22d0c3e3c320d2cb05046e06dc0ca86f90e0a1c5439e81f103da13cc27881a5035206fc020804300922b7458a8337082e0c4c1eb838308ba118c1a48b16a08b05dc7cb4135826a3e543c25043806e1d940618f10a03306fc28d803705b6066c0cf9018a0831ccc3cd41f383e61c6437a503f8d4a0b2a81ec4fb0a0e175258dc36f16353fee7fd851b0a2a2e9a81dc50309fa153a81cc31b00f53fee81c8b0120762c3c5828037036e08640ca87010dce3fec59080c507e203a281dcb0f20722c0401b8ffb16422c2c81e8b37043e40ec3b2503d857e0b042d28223040540ee1f980c51e2140e615f82c120713a9e2b08ea6a07308947d84ee385860af477181e6960b404458250378c36152281ac07f16d91b363a086cca0670324360503188c60f5a7efcfdf1381362e2038d8aa05f00cc0dd8fcea05b17f4743827f16f940ae006801701ed40a67c48194a04f01140354ff1857e0b045d68ff116e1409607c9023855e176a810c7010daa01aa80fc00d1d29407616082bd04c1406e00882f6a0331b0437c8194a02f003417b5015857213c41e750139d66064a73cc6c70e011db63b68e7914c6))) (q (ReplayFast.packedGroup 6 0x2347654a098a02141c1ee80170629280629a869693ff280448789ff0b7a28228d8c18d03a93e36009801900ed1c4e0bd82cc839715b47c6871303953a8e01981951d46038a8d7c5a307ad46b601e82f2a35715741a751a98a7a150c31950b182163ebc75290ad2161469e2a0853b0c651c4e3a6871281db1ad475040e78a360fc40628fec800703b400180e6a34b14b419c854c9cf306e40218e790321337e3538cdea34705341c350378a5240da670c2e519c1246e12f891a94b71a9c34e8a5aa343101c7c450d18c6e4342875c5f521d53dde2b68f76a12700ac849515b8a2a426287fc6b521fd432e2fd90caa15b14e48564ff5818a3fd2812c23120493b2e1e18eca9f230b0c7c8514784c246722e9c5d322b542368a390d28a6714cc846519f84d6258a65bc37706ba32da670c5310a1d1d8e3b18ce0a33b46748cf836f06ee32ca8cfccb906fa373a8cecdeb1bae0dc4660519b87f63e228ccc37b06da32e28cbc011002e01e2886ce85221a258a8cac5290a3e1532385c70b0e5938fe8ca87631c7d46566708e3e9c17156c1a74ce199c20d7c1b88e0a99c3333c1ac8ce0a327004c00c8078a3230c147d7518f8f3a38641fe83e31aa9460e8c18ab0a31b0ed454dc3b3073e2a6a8c5c05122d14626345868f085e057c23d51878926127c5564cc9810a11c409444d38772134a5f2c3f3199127e61a684b493e727e41dc8be493db27cc4f6497984d625e280cc1871ddd134e353901909a5461629981aea2eb45d489c518392c24606219896a9de71a9c7798588a26f44dc89c517f9d0a23628bec9dd056a27c28bdd17b037606dc615517b989206e46b94c359df630d28bccd87037231b26c6cc7b037236324fcc9f907422812662c3ff17f51d8e3b1837706de331266ec37706ba33728bbc3a3153945d63c591328133026405e5173a26e3d5a8b8ce77128d44de3c591369ccb0f9c1fc8e649aa70ffc1fb83e51aa545be1ff8c14a2db10041f48c769aeb06ec0dc8d749f13117428d80371f1145ae68e8d2907de3482785c0c507e23c2a76cc3ef0f693ace01480671d66065a632ced906b20dbc63251698a663b728b3c533039e3b728b2c02b0f69458e2ca87b4a2c3458420383f11be945866ec83f31ba1308e8b08c1518360fbc6115161a2c2101c1f88c76a2c3316c1f98c5280d306e4034515f8b2e17128aec5950b89452e0dc914aa2b7173c2a75159988e06e46b8515787660ed440d4b3b8d4e2cea8aac2b514f9454e63481b91b0545468a8914d837645328a8cd6f0372310a8a7c2830442436a8a6c1b7184d27ce46f844511c527b64f989ed088227c2034c04300d1452e021851500d300a403481949ccf0e3476f4e619cc2388c71583e51c39398673083e307f6399a730ce6d07de39828a4c035080e1ed206dc5af01b544660198c14a22f14540ca443d887a445a770cee12231451e3538b22962f1aa458b8f58a28b043c8224de399820d7c6f15119a23224d28a1c0d507b1450628a879ea27f05fc4a2513d82fe1f8a89dcd5307de34d24d6c9ad128a257c2218978a2731aa416551378d52162276dcedb0b0d44d6742892e9d8b05fc35584db1d8a3b22899c6a90b0944c63548585225f1e2c7ab45718ae24436886895ea25b055c0b380bc9dc344640bb88c48de718bc08786f30ca938261dc8aca86d305f4770436186c238241b4837f06f6382a770c089093e3b820d4c049035144ae2b08fdaa2530e9454d40db81b60f72893c4ab0cd14496411882904ce20e23a0c29b0e8143168628ea0a1cb1a2c34790e4a2470344079511f92fa447c4bb51218ac239ba88fc43b12d544761b28d36a237026c1cb4d1b842a346a855c6a521550096012802719293ad60148eb4a23305fc0bc88b8a22f24fc4a08437129110f621e8963086a25b21dfc3bf18d238441908e2ea1e7147487951138a620c427ddc4f92225391e7238fba8c1743bc30551158a2a01b2889c4fb0afd44462ad835290a30eec1d0885080af015c18a510f9db6134a886c43b12b5442e46280e11215442600d80f2874f14a42a6410181260e9c08051078a06141c2bf510582ae10aa881c8830e514406128824f020e3b7287ec68b0d1e07fc87e8254a1c3129c87050ff88a63f0a87ec15f052d43ee1828426a1f306340c7824ea1ef220c31787a10ca543d6294854aa1e714a42a4507f8af241fa302c6990b6e1812878c42b084e042418a50ef85d20b9421350ed831e0ba42d7850ea1d707e412850e980b60952305ce8f0859181e305866d0c0d439e2db8652940316ec2dc8a00a1ab10b486a8426a1cb11fc0af842e85f7024c080c10105f5438e2db85b9120d438632986f38de604ca86fc5bd121d43762dc85b713910e2625185bd0cb10bee17d85e90711436e0858254a1b308546434741841208ca20ac74101fd0e2620a8388a1af11347d750d5820a0f72565ca9f07422b2a3cac7790f29434e35384da89a71a9c26950d1895611f27e6cfcd00c938ce7198c6ca19f032c086406d805201b2866c0c31cf1049e093811f07b9432e0858252a19300dc0ca50c7802e01d27fbcff70df938ce70a83211c6503fe29380fea18b055c21650c39b9e310c1908ddaa18333fc10a8d0ca17f035c85350bd82ee1e123b0c7610e5542ee3138550a1730cfc03c50b78bfa1542376c69d0dd9) (q (ReplayFast.packedGroup 6 0x12fc54047c7888610942118a9923d2130c25f87c7153a2a0417184c3097e2b6655383d510263e3254ec4c3097e2a6422184250f8e0ccc547c8ab154d2a061828aa68f8f2a0408991e91532108c2218a7f05c61094199839522360e5c34787c702ce1ecc2218573098612fc90147c7898612fc3e3889d060a0f547c64a81822647a454c8a639ea2298a53fc2f7007a47bc8f8846314c7298c1ff83f317b9298e5aa83e516a104860908020901b0d6431ac63507f60fdc1f28ba508c62e7231acba107de10045ee846317d1110e26284bf12a5109654c91e9098a12fc2128a63176614b425f84c5084a298c2618a8f153247a40898315001a18d487885ef153a12fc2628a63150e3a542218bdd07de2e8231ac315001a426c54c91e9078e3a547408af506562e82212c423153247a408984bd097e10941748f9507aa2b644068a6f20fe3e34210830d0c76143c1a5870902da026c34b88810c6a29f61de8a7c8c6b12f425f86350d662a042db8a7e9f1b41fc1ca839b0696059c8e6850e95b32a648f48ad917670bc457ccaf917420c745d94af986460ca45c84ad9884a108c7ca83d505d22a648f48113097e0c3456c834b08c60bc4287881305da47d45d04ad9a3d20bc47ca830d084a108421182e923d22b641948e811faa1c2404d854d15aa12f47c64ad99f2a0c34212842108460ba454c91e9097a2b645d0832b15f23f54384809b0a9a3e362a786b30d2e3e3431d4fd58ae60e9a7cac4c3097e3e52212c4c3097e10947caca73076a0edc55c81e511393df67408ba106562be2740c32f06522baa5a2c15f02ce41f423f442588462a6445584250d1e2b26345838d14f73f542154425953222ac18682e5084647a425f84250fc618ea212ca99115629ec21284bf128a47a425e81690d2e2b2417a912d0b224222564ca992426477254bc4bf0fc529ee54c88ab061a47a421585ef0a9d29de0b0838f08fd22ae214842702ce1a3c1cd44238846484243fc1811ddd108e4a18a7708462a648f4811314f622ac5578a97060a0c342a484eb0d72061443f4aaf81da17bc8824a7b94ee2a642118113159210ac213815701da3a8435c8a7a950b3df41654a7b89822a145578305076a29ea564ca990d02138c75f8a7709712b1e7ca82ca91530edc4544a779532108c8f481130d623a840ab8943115610ac2f785f714ee0c142a74a77898a13044a844238846250e26084c312cd108e26084c50846044c54c921111560c144a848ab898a1304455815702b210b4347839b12a122ae0768ea10d021a0c358842d237a2a12445c089208921fe25c84e28847229c260811315324844564842310fe22ac750815b23d2222c4a183b71129222e26284c1076e222a4a1c4bd0ae6471c5a248a78982250a43fc8a710fe29da453c3b7076a229a211c4bd1f86061c34186870d6a1ac427280d5150a12e41ec83dd07320e6c28384231d0205c2455c6b50d721ac453d88ab240e0f0c56351238072448a903d20714d92b2654c8113098205640768ea10d721ac453d8a85013622ac1e18aaf158f2b1c2db8ac8950b13142608a97150922ae44a88a90b6e22aa43fc3bd10fd484e194836f17d92d161768f2b05e22e841ff8b44a42312fc2608970855b0ab425a520f872a0e5c347920d82ce10ba40dd07f10360ef43e3520b898612fc55c84c3097e446c1de889c9f5b20341db87c69f530e541cb868b1f5111de23b84790d163eb2534d1e905e10d661ac8a68a413130425f8aac950713142618a829633224c1de8aa8952f13142608a9686b30dc41ac8b18972b0e543848417061a058431d847e94d32e541ae8ba894cf299c2db8a68a1cb43941ca5207912a0f0c557463b8c7618fc28752058ae61c228f1d1e31749480e1de8ab8a403026c1cd4a8395062a4c2db8a94a3ff228c2db88a094d729ac1db8892a3fb29d41da8ac2a3f71a3c1c6842e94f729b453d85b714f144260079108a2af455c40651e18a5617cc2874a99953247a480091e0953347a480091fa952f2a5c2db8a98a3f70dbc58851f9882e118c848850707ad47de0ec90ac965b0dcc1bb8b2ca3eb0fdc5d251f38d6a138a8f8cb5907fe2fa28f7c3f7080a2d52599c375166547868f08ba8a01b0cdc80651ed8d62138a57ac31121362be420b8af4a3d7005c0794057871e015a8f4c51f23bd3a4601e8e90a3cf003c03951dba3b62e948f2c3731751478e1b78bf283df165c10a81eea3c30dc459943cb8982130c2ca83caa3bf476c8eecba916230ddc58851db86e20dbc5994bf7898612fc1f3844717ee1d3c3ac4bf78982130c06283cc96731ae4271411396720ddc5fb40818e1a02040e181130d8116762ce81f0a3b31a9c18141cb8126072a510c3c5076228828ebc2c10be21a5a8e8c05d23a147562a0853b0a1d474e35c857309d205641cd4e759cea06d2689c21f042a344a8e8c5390629473e0318822a39b17dc21651cb8a0213ec2a751c98b52080a7f1c5191fc5437e2db90dea38f16ac2d38696a38b14bc0d947958f2a3c5a8e1c5a10b3e1a5a5c5c22d0c3a3c325c4cb8b171205c22f6c5ed0bd6143a2c4c567076216228e0c5ef237f0c143d991bd82ce0e6a319c53f0c65136e35384da8c67151431951bb8d5a19a28dcc3051f6d46de33c858a89b705f41e284daa36b17bc21651b38d6a114c2714ecb8ad2) (ReplayFast.packedGroup 6 0x158420e90e092cf01d44a148a985ee38fa453cb2d16662fca1acc359114b12fc03a84c312d10f861f0880d8f5a0b3639982cc883b2f8c1f88ba886b301d426084c306b210742718ebf1f8625b44b3848100ea044c2d98677029e19c426184ab101a23044188fab1fad203626188a3077a151c55f441d8986114c4b6435980ea0d6403a84c3076e0ed441881e512d50d662618940863b14b48054075898201d40ac816701360d6418e841d1d42113422788a914f1107626084bf114a2b141c983b714e90e4e2f784510f650c761ac921100ea05640898ea1089a174c1c9807502b23a8422683590136229c20e880d063a01ec577480d80f62baa20ec32b064a2e421c9c07502b23a8427485fd02da044c25e8393083a470c34b865b0f890d6603a816d02b2044c25e835923862034750844f09d212ac3e24a67a082180a523c2e7022629847c6481b97d20dd4593480d86b201d41868423072a0d2c17385f702da12f408991c3097e47a43f1850e885f29f444044238d12108453b430d813605b40b384bd0d2e108c172830d071e0c1425f8fad0be618ea211c42f08de0e521acc0750136059c089868f07260e44216842f05d2168c211844f06b1108e347807502ce0e4c21781130b460ba41c8809b02c20d6486885f30ba90d662b984bf0be6206a03ac0750226186c4068359084601d422d8113060a0e5c1cd8a4709fe143415585d8948f0b9c0898a4723f6168c2318a63a0fe298629091da948f18dc089815f0836199c23d480d86b2108c03a8113101a114418285d70736477c29085d50b4646244d5c2a9097525c642983bd1409203603a81130c360d6422d807486b3108c03a8113089a113c2e983590f860e6c20e880b90160db48f2480b8c6a12f434b846923c518d656a836f15b5108e03a84c1097e108c31a47c58a3a175233dc579061a0e6a31ac0750c6a1f0c1cd830d0cf51f0e089857321e519ee03a86351e5a044a31ac4c1097e113c4b84423889a25c21f0c4a30ca501d608984c1097e0f84211868f0ae601d42d188ab08560c140ab8ea123f901d634790ef0aea044c86a8305061e0e3403a85211d2a004c670407580ea17cc83f442387c2044c25e870907361094182830d061e174c03a851d0226174c21182e7097a143c2ae86351d42056c07d854e8c6b130425f8a7505da2c4203ac4c1097e004c40588191efa3f0c03a45d38a420bc2211cba917da0ff41f18b5b1e562f8a1f0c4230e120e6c18291e905e20f841fa4425a386168c21243e1884647a4089836f07c110962cf816908550f86384839b060a0bc418684bd15aa2e841f08b9d084211bc34b43e1897a2b548e183e1174a11a434b85ef0bb2174c2ea43f597522fb41f183f517c6118c5f944238226147408984250b461a3c87785750af2108c28745f3822614841ac44258d1e2b2445544238d1e004c17b8a971d42055c216838d1c7d044e08991e91532108c212880d0cf63a840ac86350be62b643848397060a3f522f9c635084a2a6433d8ea102b605640ab84231f8620348f484bd13560f563e287c3111217cc347907f07aa10aa2f9c63b0d2e1c242f9834b0a1d26ae31a8425153219ec750815909c6120475f880d1de20ef41db89ab134228ec7d28a4a9357267c7d289aa9343053c338888a8c6b109454c867b09c6120475f8fc31de213140a786710c6a28fc4d0888b110d18d62128a990cf63a840ab842309c612ac4068113098a18d48da8959098a16dc4ab4635a3d218d44d2c33305e118d608991e91532108c212867b09c60d642318a630c6919ee406842508462a6408984c50d0219fc35c89a514c219ec272815502ae061c23e842d148e0ccc31a4a479512268e1de88868cf72a6421289a50d621ae4778867b098a05244d18a3f151a2a242b091309347108c21284ad0902269435886b90d6a2a647788113098a053c3388a6914ce15841bb8a47208a268a533c4c50226109435a86b1134a1ae45348a991de2299c5238aa313f619ec0a4826b22e9299e2628113084a1ad435889a50d7229a454c8ef114cd29a655085b7153d299e33d84c5029216dc2b091311489298654c8425134a1ac435c86b5022613145348a6114ce2be45068f7c94c3297c1da8a88934b2a6440689a514931a0c34091be934b47a454c8423101a1a048778889084a228635c86b50a9122262818505061a3e32406c42508462a6408984c509862a0440686830d6a1ae43588a9315822af41de85611142061c1cc84e508c62f8c5558bec901b2a6421284230226131426184e31f8612ac4068a8311120ef41db8a910a8e2982406c4251532138c2408ebf1f863bc40a786710986203444989a511162922406c42515323a840ac842323d2044c40682f114fe0ccc1cb4a81884a108c54c91e9022613142618a8f153a16dc54084e31d4212ac0ac8a9515b21c22540c113153a16dc547842508462a648f484c509861ae43588a9515020e6456cca7f0c692a76261895a951f17f421284231532044c261868309c63f0c2558a830ae62c64540c5fd0b6e47fc3e3c3bd157d109621284430f8e0c1426184bf12d11f1e22181131532108c3e38a810c6a10941ca83970d1e15cc0b387b324152a062218425098612fc5408a9d08862a6426184bf151d2a762218423153247a426184bf05d22b6422184250986)))) (q (q (ReplayFast.packedGroup 6 0x6dc11b81f109ea1664360804702a604b4751415382a61cc43ba83d514663d5c2b143d58d3e1a6413743d387a60f541098215041a2d0c5d6909716f90f561e98b0505823f745be81b7046e27021e9c2bf05820af45b88ff11ff23fec7d88203173600bc5a1859307e6087c8168fe2817f02fc15f82c11ff208041128b9b018a2d0a1c7c2eb0f260dc41b68cf886b3186c796433182f620d217dc56d05f50c3603f86c085d3132c266833300e90b9600a91e682db186c22d414f86763ce20a4c3b923b104960c284ea822b42b405291d08227123408a40ef8bde109a03ac52d0621008e07780750226130c2628023024a174c8ef4125889a253a03ac0ef0226477c186807503da148427284e302aa1ad4801816c80eb0ba408991df0a4203bc18682f7001e008c03a8ea1024a1a0433f85070b460d4c53d4075822603bc186848105ca07b401185b30cee13140a781490ce2061c45e882d12b2022403a430d89821314011895085d3008c26284c3129d0b962568e0483db1ac425584e282db11ec33f84e2824b3a8427280ed0cc21752090c125024103be011844280eb3dac3294023a3d207b403a868105ca43bc524816d01de008c34184bf11120ba48ab850f06961c2404d9089085d0ba603a802305d2044a172c2e5098605b425f8815102e03bc01180750d06044c1748ab9077a0ed444e8a7301363f4a174c6b30d5e1752172c16d098612fc03a81130a4203bc0f691db0cc22aec2f98aa707ea15841b78ab917421acc74241ed822601d430b816d01de008c3418681114e19842ea85f308c6116c22b830503d905b6089802300ea1ac435a816c81df01d490886b101de17f4011811302db47a42ea40ef80ea05b403a80ef0d06044c26084bf158a185c35991c123f905b626086b512e503be26084c3097e2ad435a8ab681d7061c27240238046250c03a80eb0d721ad408985a309fa140c341868103da0c142a440eb897e008c26080750d021a0c08985a309862ad40f6830514ea0ed42c88ac28047044c2d180750cfe1a0426184bf004611ec847815f01de03ac215881b154e26bc2528bdf07ce0f8c5ac8f4f174903ae03a867f0d06044c2d1802308f60584075839a81df01d433f86830226168c011847b02aa05841cd84e501d7476c19885d2804701d408986610cfe19dc0a48671098612fc01180ef02da03ac30b845682db2aec55385b302d903be03a84dd01dd05b635d83e114a103ae26184bf15722aec55385a3146e1584075847e81df008c03a81130cc212042d18683029e19c426186b90d7a12b407783950736026c0b682e514a626c4445889e85cb044c26183bd0ac203ac449416d8f8e228a077c0750226198435c8023095a2a7408985a30b6603bc261896f083a2302077c4fd134903ae1fa8bed17c63d3c1f38b5a804701d408985a30a1a142c27e85030d0619fc34081ed060a29dc384834d02da10ac74788a10226174c33086870d0619fc25e84bb01f604ac01185a30b4a164c26185d7135a082c0778b7717ba2e845aa80c307e20f3c37180ea82db185c26e816c83db48341cd416d860a116a03ac11300ea0d641e9816d09fa16842d1859f03da483c1829209168a29dc21587090ae640da0f6c35900ea130425f8aad069a044c0b685a30a1a142c1c783d306b201d425f81ed0ae60e448fd8ab102ae3a3c1de83b5112e29bc03880bc83db169425e84bf238610941608b0515a228d411b81ed15a505b61e9835900ea12fc1ea82e502da204c8f4907f172a0d2c28785f7061a19ea0b6c1130a3a0f4c1ea82e506b201d425e84bf102605b2172c2e905ce0b94872416da0fe22247c6863b0a1e0d2c384816d08461a5a1eac35900ea48221c7c35900ea130425f8aad07a60d6403a8113097e0e3c23b8fa90b46108440983d5061a1c221eac1130aea1474670438f87a60d6403a8113097a12fc1ea816102da0e441c791c3061a1a2423d84191026291a1eac34b07a60d6408984bf0cf60f54344868b0b420e6c18284e922ae07947d644e985ce044c287852110150f5625e811307a60f5433d834b05ce13a4530850e89d30d6403a84bf10250f562d1847b02be058c8fd91c286b30d641e9c07515390d661ea83b709d2113c226811306b20f5403a84c1097a29b425585d3077a29c42b983d289d33a840ab81590b1a13a475f8ef107aa0d642408075133e268451d44e9876e0f5603a8113098212f42748ea11f86055c0ac815b112a14741ea4635860a22aa274c07509822574089844d0ba60d64255844f097a1f0c1e9c51d0baa18d48e1435986b2138c22681130ba6476a1acc0750982130c5528f1900ea0d64261889286b313a40aa874b00ea3c640ad8159022612f426183bd101e2aa4535857323a614748e18f670e1101d603a88a502260d6434583d309d205544a1874b08f6168c78f801f14c50f4e1e9866702250d661e981130cce01d41ac88a50bfa138c27481590736116419891da87a7130c1e9807512dd0f4e45280750986259c7aa88c102260d642fe91e90baa167c2d185a10b2641dc2eb820b098212f4261896b0d2e2c1456b8ad101920f4c3a9871903e208dc1168ad292d7229403a84c30ae625b47e1896b077a20c24b6c3590bfa01d422c857323d2044c1ac85fd0baa168c03a81130b660cec20ec677029e052433884c312d6) (q (ReplayFast.packedGroup 6 0x78c14145a1838a16823dcc731058d1bde34f87131ec21ee20e4c1c90ded131689e87d48823079427f85050fe10e2e262874911061b24208838a8fe3152c87f854c8e9b1d347bb478b821e0da2250c4a11e8d123e899878b1641120e2418819091e1fd2241c8110fe6120c3f848118912126c408448f891e204a53dc71708b11f36135871e803b00743e64a79831a29de64f81b9180129b60b381d4915300640098072803b29b4284801d06a613fc00988a894db02942be91b08b1b0ef42c64659893e3d1a2bbc57703a9195e32c866b0cad25b617191a71e1d07f60fe8296843b15f48884035806a145c10e479d9c321e744b5896c94d71a7c58a82c8877f0efc5368a6b06520c7c62e4a7585c618f432091d494e708547f14a7194e20c9c1978e3094e331ac1918c6094db29ac626832318a129ae193832f065a380223cc47f08f218dc25d4a69a10a0b1a38fc6a916551bee1de83a3105904062b6810084df09bc34ec71f0df5134e2b084d289af17c412944138d3a135a0a5c3c90826052c22f4a65a13a338c706836b19a129866638a6119c9298e0448cc694c30fbc6764a5387de393a528c56919bd291e3a6872707460d148d1866e94831ad42734a378d52162a043c02f010d28ce044907a93ff17c431449c18c5a1a7c32949b19dae0a324d7c1650d2d269e28d90c8934b17c412749a19b5208546fc499f8cce176a4cbc2150f6925ce344867f0c5106a629381a892db356c1f88e6292d710c48c740b382fa02cc18142e7848a06ca171c2e705c5259e2b98394873b02941ce495d83ea02fa4a8c3b90ac23bca4a1cf71130924be6ec82191a7111be34b846f0d75231e7088e57080e3522460cd4f07e23942242c485093e125c4d348a7830e03b239dc51b0e7522966ad82151a31228e22088d89143231c070890c913f1ad475f489d84320ff43e14895820a20522e6c5c90b9a143a39dc0370e75224e2f785fb0501222e69c83f71a6922264448d5907f6357a444c3fd080e39b240dc377194117167a285c4902f17c412a48158bde10aa407c463096d202e1d28a408ff70e944fb47f7813602541a947eb89b624ba3e3c3e71fe91f0e28d90288ef71ebc75547758d6a113c7e1474b877a299238cc64f1e02161238bc5fb21b51bf623180da805b0f9c01642b986fa0ddc15c8dac8dc7157423483548db315042f646bba38e0f72278c46923550ae635d8377201e345a043c5951fc500b606282e1005a0114193840f0db213c415c87430dd21b5c00580e5010e019a36cc0c5005a011420783cf0db21d4a365c21f0e2d1aee35d80110d83147c17b46bb8d961b041bb86bb1b7a031478987171b8a08645c58da68db31ba436b80e50112019a35dc6cb0d760ddc1b586d88d970ddc1bf8dc08d831aec1b5837f0d961b8c1bb86c10a4237141f98dbc8dc73ffc6dd86711b8d1b2e35d837706d60dfc1f386cb1b821b663388db88d970ddc6de46bb86ee0dac1bf850709fa0bdc00786cb0d760f9c6e08db9212236f2365c3770d8340046df46bb89fa0bdc007850706ee0dac1bf84311b8236e44d2909106a636d46de88ab081e256a33bc5a30ce3118c1ee4617841627fa2f9c31b05e1167e2cf8bea8b4302a40f3459f964a0ddc5e441a38e2a165c06184f70d82068c3bf459d89963e3a104c5a90411163634d8ea6828f16540628f42816f073476e40b18162051c05b45638d421cb439787970efa46dc304450b8a1625dc1d189528a170e8479144e98bea094c12a81f9050911861818f9908c1136e27488d909b60784417858d12be142c4b182a5117e05d415389650d363b2c2b1459988a63bc22c6c1e1105e0f1415288bf02ea16348ec86a703ae3e0c478458d854a127c45f45639de2114c49f450b89d21a840f0882f054a22fc0ba81d711e2023404483bd1eea3b421b4c3bb06d113d634d912a89d3078c4b044e589f2140c2ed44db83ae23c2260c3c51db63bf225ec6a709b60f14591447788ca0f5a22dd16122d5110e2bc900a885f140428382072201109686e89ce883b107467d8cd106de33b2171c2e31c7d108e1ba8373199d0326064859c883b10741b8837d1cb9107671583771c2d0fd68678170871f0dbc1c743e1853a08021e9cd131b66084c69c42b3805e065c36c808a8517374c6f783f11a4509b611c8e551c460dc467a42399dce0ddc1b78cca83e309ac49b41c7838e337471d836b19cd071e72a8cf506be390a0cfc50109f6152a0a9c50509fe152a096c2a90509031e7d790ad219502fe2f882508097147c29683330a9d011e15e82c105662c1456a83d304160aa41558b6d161e2e9c81a802f0ab23ab477d86f90e02072438687150386011c5d6804b017e2df41158b4301861dfc11c819f03361b1c3f587f70ff604b4163864b220502fe2ac8ead0df21c340e186fd0ef61bfc39087010db61c5477d81c70392145401781b7018d012e0238bad161e0f4c1058ba71d5a1be428a8b6d0ab200bc81a8b05057e0b045b88ff9044a02fc5cd8b4305c216541f98e790095031e2ac82890516165c11b81f10012001406386cb02a60f840bb826c87c3022c0bd8996808f2db45d38559161e40d41e9820b1d5a1be438681c30dfa1dec37f87210e2a2c1477d81c70392145401782ab15aa0acc16082bd044e08c41168b7116862df4144828b0186) (ReplayFast.packedGroup 6 0x9644144aab84160d6c5978aab155a199c10c820d167e14747614aad8432086c5af4aab86b62cbc26384c91553050c25a4aa7898e132c8864aa59c8e2e22551c2171b1529e611b80c894e714b418c4a4791aa0994495495392a62bec1908ba2946722a457d8325179903c601c80f094030a5c1584953864e0c7c57649518a5e1532454c32706462bca451c4cb099a01d2403c61d20dd201657d8ae315ee200e2078eb88fff132426587d50e6e1f645a947fd8996133419a80748fdf146410a915e8fdb0d0479c47e997ce3bdc5db47e78c363c923f2c5930b2a165c7908b748fc718a488647dd8c4e115a3edc62705091f6610f8be68fab1f545af8215167d1f5610f821316f51f4e36a85cc888f011422343678b2a165c5cf897516e50d6e3e9835b06e60d9c5dd435b977e0d6c5eb47d39eba1f4c5d5837f16251f4e1bc837b16691f462558f188eaf1744314414b8f561c9c3d3875702951f3e10f8d1a8f97133c70445d18ba2172c0e447c991e2110447c47c191be228c4714759a15a3eba3a7c953127a151c4ab843b129d111e20780c5088e1d64361874f2029171628d803707de17123dfc6f9222d1ef6661821519551ede10f8d108e971a6c2b0874a8ea317bc31447318d4e162a24ac561226d117e24a845e8e5b127c519471d80261f2a37bc51d0bb5016e02d908a8887151429f81c8873340641cc844322361a0c19b8fc28887026c80c839908860e5a36ec0890db91bc624e81488db3045c0a246cd8146008222fc11108be1d8485e4461a15a3a648e840e9822205e4230400180020014074463b8d9a0c02319cc7b1c460cac72a461f8922159c5234619893a25422f6c03d1fcd1736013806a8af714c450042e385c617322b7c2e30db1154e171863a8a1f0b8c8f0412185c6048208bc2e3022d143617186328a130b8c8d344ff85c617b2273c2e31ef1136617191a889870b8c8ea448385c641fa0fbc2e303ed1046171857a86930b8c7d142c985c615ba163c2e31df108ee1718e8c80430b8c01041c985c6143a03bc4910ace158434d862d148e1eac327401380ee0d2411a8013045a416a009c349046a01dc1678013050503e601983c080270d2411a80770392104407c905b059e095c155829b0faa1f2406f850d09fe14240c68505002605dc163872d0e3a08ec3ee87db0fa61fa431784a714d60ffc79f87e3089e0bdc68340f9882217f403b82cf04ae07240c7818d090603e41158d0b1a1a33fc6428cfd1d5a14442cb86f90dfe1c343bb8fef0b7e0dfc32587d500ee095c16487310de23cec3e440f98906007c0c6801301f21ffc3f68d0b190a33f40bb8ead058e1be4398870d0de23fbc1bf8f3a8907007c009820b01f21362208c077069208d4154905a8783165c5394349882201dc0e4834920b6143427f83c10aa6186430f84c32046143427f85db102e055c0af818d031e1c5c286801f0cba199c78f847b09ce120c6b382131a11154e0e4801f0026154c07b84d88aa7063c0c6821f042635aa26cc18f031a4302261c01f002603da1e0c41100ee07243e7834984161314115822d09b20f041a4441180ee0724208820b045608b426c834906ee130a1a4c18f031a32746428349195113660c7818d1ad2342c6c8834981860d243b244c38392063c0c68d87194635946818d891d5a030c1a4c597069110463a88077882201dc5524411839200640c6801300e645ec53c915103760ddc5fe4077831e06344d280770fa10f063fe82ab0552201c3f783c103ca158440243c181121efa03bc1c9031a0f0403b825b04be10440f087d488231ef415087c080ef02a42088077031a22a48a640778152072400c818d0026130c65381bb17fa01dc19e836f1941130e05480af06e2072400c818d00260ddc6158d7d067a01da208c1c9031a0f0664f8d7306ee35ba0e4c3c105360f040e482ab0fd1072620881e3078200740cd84d90faa1f9c1e0841103ca0aa437b8729031e063455387170f921a7c391801d0576143427f85090a0a1f743e984c30bc218bc0e4828e882300740e283c10542079c15482ab033613fc282854b0822131440188070fde154c40244d98fa213160c7818d04ea26921e0c01d038a2a8c1678aa9078213140f386b9050a205c0ab86271d4113161e08aa915460b3c142881721fe464c89643c195460b3c3ea8aa30fca13143db82cf003a07140f387e307820a142a387d8898b2a8c16787e504ae007426282c70e621b7c3db81b909b11f9655587e51d8a1f8a3f2c1e50fca0ee43f14aab955206340c787170a1a13fc28485050fba1f8c21987da9553416c5514aa7803a066c3e84aa3803a066c3e8818f031a26945518aa583ca054a551c18d031e269400c84ff0a0a004c039917b0a96078c53c87d504ca1f3a53cc18d00260064039915106ee29e20f9c0c30b2e07ca550c019002642e24d7c7170505058e0b189ae902f063c0c68816953f05ec1654a9d8d3e3f6a51bc569146d040621c810083fb047c0fe495d84ea257223bc5ab08ed0cc60bf833094b7113c55746ab8d56296a011c02316992a660118b96952f008c5e74a9580462c72549c02317a92a460118bb8951f008c5e14a8380462f62540c023179529fe1758c6494fb12948c3481987fe3992408cd63037230c23facdb1057232b23f9c09b0e111e36388878c8fe3))) (q (q (ReplayFast.packedGroup 6 0xe42ec43e98f220fa46aa84011a610fa61f483eb1a711e4689d8d5c8eb708947a5405b843e4682005c00b00b51d0e0058fa08af7002c2bd473f801625b2374c00b239111be005846e8d77002c35d43f580160fd2372c00b1f391b5e0058e9e8413002c10446d38016450a362c00b0fbd1a8e00591c68d2f002c8e14691801639d2342c00b23ad17660058e9a8b8b002c43d45a980163c3a2d3c00b0b51166e0058f8481ab002c06a434980160d222b8c00b1f2113360058eb683a7002c0e944cb801631e2264c00b1de90b1e00582c681f7002c07d44c780163b02065c00b01950f3e005869682e3002c0b843678d32439a1adc177158e3cea17cc935086624c2156c4ff0c5108be28185a71eca09520e5c52d2019002e00581cb06e20dbc59a41cb80162f5c1be8b1e818b066c0e5400b818a3f94005415d855a12ca078c7cb22ed03960f2876c818b2e6458983771755024628184fd0a99002e1ad8b2f1f2e024400580c515f5002e79287e7209617f4078809100162bfc19d8aed01ca2c244ba8ae10fca4522072c09115fe03c457b83cf0b2a0392078c31b209602441178afa8123024418d904b02b902460ae8fff02ba2ae404881bb05f203c426384cb099a3c9422a854713e62f6a078c00b012206ec4d386ff0eee146c26484c706b62cbc259864702ba132c26680f11e4a11542fe85470b7e27cc2c98f2117890be626484c706b62cbc259864702ba2ae404881bb0052002c2658baf06ce14640ca86ff0eee230c2df415d8d22024412b8685157218a40dd800b06b62cbc26384cb0992443425a8bf102ba04ac28c82f916ae3f441e6c0051d450be61ad8143165d03c62ca85c4818b024412b8685098e132c34887e28123031404880f0818b03145e68b2906ee2fba0aec31b114628cc5da40c581e205740628aff0c3a2a9a062c4c709960be457083ff006615c41e685970b2a03121e6c00b1fc508be18d822e85f314640058b0915ee16541f282f90b861e44381800b15be3ab457e40e595da00dc07242f9898e132c2b8422f914622a4578415d81e2166c0ae8aa682df0b3c141416589fa152a0aec16500160f3413a815d05f213bc2c985970b2a14fc362816f04422dd20b7c4cb099225d41ef906116c105760ae861d0a8e3c445ed415d879a057411786a31eba2fe20aec5d907ce2c1c5818f5d02de0574266861d0fd22f045ed80bd1ebd176630e8b5e85f317f417c86d307ca0ffc7ae85d9169e2d2c1ae8b5c8da717f400580291fc50be62d9816500161a8c8b280290a32170c3c88703032a06e417c8b648d472c1c3518baf16be0f8c5848be68d472c1c1fd83e520922d1a2eccb091779166e0b2893f098e132c0b5c945086625020b2c31b064e0cbc4518bb081e305bc0b5815d02ca2ba4078831b20962e2419388a3170103c60ae816b02de132c0b280f120962e242cd8b0112822e1c451905281e303c45748029001605bc0b5815d02ca17645bf86a30da61b9419d8b890dae41a45c346d78d0a131c265869116021f8a351c02915562d8c0228067170a02bc58645d98016146c7858b87160225d45c785d916dd03c6574816f02d6131c265815d02ca2d040788b890d46115a362c02903723f3a351cb4116122e1c014800b0bfa186c3fe80cd171e2e045bf859506423b62078cb09170e10c43518b7f07c603c40058f888d473d745c18b8d06ba2e122ecc5171545166e0b7816b0d0a131c265815d02ca1a443148aa4879f2bfc57b83ef15d90f3600584c70996241c48583c7886624221d7cf3704a903c618d88a301e10d1e7b181db1e6d0ba628185d881e3254c5548bb481cb002c57687b515fd031626584c915ca1cdc57b400b8016267c048c4c709961f72005caaf00161f641e38ab9098e132c04888a305d20d1c3ce910d0a8e3c42048cab915862d22005cab904160d6c597800b1e961ffa005c7d901e222a4105835b165e3d2c00587d910060f1c078840f1572267c3ea834701220e1417f8041008a0392048c99f09921334062821f167a2d2c1d78090818b2ae426484cd018a2f041d7c01506a10d1e55d8b4e81cb024440240c59572267c5588b7b01222daa005c20b06b62cbc7a5873f0eb61b143a186d70dd21f6420782dd01e22ae41ad84c7099613343ea8ac116be2bfc06283e7004e0394022832700160f3c1e68969129e019c22583470b360ebc35180e89583267c105821f0a322b84560905d16792b0601487430e062af60dc819295530c6c4518af1065a2e4a4add05910051f661ad8b2f098e132455e8aa916ad1b4601486d11f7d03c6558820b06b62cbc3ec895b16f22d5c067814301e1256e56087d915722abc3ff8b5f07ca256a560c20b06b62cbc7a587d916ae2ae426687ff081e28345a447d9878e2ae426687d9157a2834560840f1587087c5db4ac195720f1c3ec83e712b52afe2a3910c92b7132c4ad4abb95722aea55ecab9043e2fc255dc21f17b52ae61ad8bd08da31b445554ab7865a1cea555c029008606e403543c7878e2c0458487fe933f2aac4cf86910d0a05ac55b862902ca05bc0ae8aa717112ade555899f171e087c5a080cd20e22dfa4cfcaab15622dbc28e85a504160d6c4cf8b2e9563084c5584ab5906a20c421d8838956307a4555835b165e2abc5a08b8b0fa92abe1ad8b2f155b082c7a54825904a) (ReplayFast.packedGroup 6 0x24c449c84370fd52e261ff8e50920b3f9471f43ad92160eb44824b87a21a071a5c2ce17042a36b25c1c18f047e045a148c23f052205c24b6c96d111528867f1841c9027006c45280851c7d20265af819682834434136413b828204ec0b84801872e48042ba90748ff3288483a47d9803a20243fc88130fb22002131c25709ae246211dc5f10475035e48782631199034e06980d6954f3a9419b88c887d3154c1e74379954e0fa420283789703233c12c88d2966b0a4409d82b0934f2cd43ef436386c6269c1b5837d1a592d865b0918296ff25a41a74b7da122141c3384b7b92d20d5248fc25b123d2456132825b12292de62ad855d0992067a23dc4bb07b611ea5bbc5db220e1a5a4b4c55b12d12db68888b6c953745c473b8a9a9447120c9004a218ab61574454497188c60f62430c971077a0e8c430497190ce0e94511485592e20eec1dc885490cb42d45108861075a2192581ca290742288a523ca4712052ba65818ae896eb2ac413d4b738d0a2aba5b8c2650fd5098e13188fc96df2d7c79e83c116dd2d7e01b8b5e96df327415c8d6895a719d47bf459d95a61672490c25f12412db639a83ce96d73c7c3ce4b65a2221b8c1e741f78be207da0f8c8e103e225f25b1c50109f615325b0d18112ed2d7e017803319152d761ff80f8820b10b421381050ced2d6e347868b0b62120a0dfc1bf0f69059628181649233236448c87ea96b3120c1cd41ff83fe23523f1c0111e4d122635987e281d31224074414b891a052a542c49f15092cf619c8b3c845f16bc1174035880e00d2101c5ad04051f4635887d096af00dc7df4b5587623cca18ec33906392d4e23184fb06aa006c27e83dc899706642654b518a6e0f3a38cc69b0e31051e1f98146969f1a8477f4b4d8bf642c20fbd0f903ed029e053817092db0e3c3c9488b969a25b44454b4d9c4238942028d3295672d3468e83e71ba10db61b68ab2969b0f8c1fe8d2096972b8c7ec4b499b9e347c2038dec968f428c11d4adf95be24d2580c26512752b7e485826511bd25e64bc88de88072b7c0c6824c86f30fb42018e1e86db0de41b68b00968b0d3c1a88501002a3b724abc26b12ad2d0e39d8dce89cf43e427343799bd6373c1bc8de896030dd465947578d4610aa06bc0d702e115be29d86b30ade1d5a48cc25f12312ace5808dd4950b12942548ab293c705dc4e8c69f150911b623684b68203278c4ef89d1020226da553cf31154e386c1f44b4181aa1aea59fc1e905192cf67b490cb063916762ce83ce8a1314242644b359a2a0c7c1e942038526080a599c08506a12cbe3ea8edc965b150c0e44b2b852608843624b2988ca12ca593c6971f35045e0c080b900de01c408b4b05a25a135a319c6890c652b9e58281b715cd2c960db8c24964744b41264ae7960a06e45734b1f9ada310258ecff7032d2c660dd81b718512c560cc81af09972c142654b1198be2c42589d0ad0a5a43a418b4b11a15a3f1c18847598eb21c5a587c5530b512526042802083ff24ac135894883f707ec0ff827a86af3b7400a8356817b061c05e49899f822622583c49d160d2c361ed879c84770b0411d802102e2035c12a48a5899a22924c7c49b0932263a584c6a522892c1e254898a96072c0c132826912712c0e487826b12012c068cc8de906e232fa57fc0291f992bf627c85030ba92bee8a7828495f3086c3e14af79c8e2a942a74af586a638fa579c0c722192bc616081c90bf2169c880497992f224d2577c1bb18d92bb665b8de295d727747c589f0883f002c20f817095d323344698ae584ce238a571c2190436353a570c1670e112b7e2fc825095b734ac1f98e028873237c21c88da8c7b190431e844295b31a843044ad7916a03844734a79852e18f453c4ad58d1e1a0c3144aa58a5a4732263c2bf079e131c5524ad38d2605a421646338abe143a194c63315a631641948c6c95a70cb41978e1495a318f414b4ac98c8642ba086c01502192b1e3518f1e958b22844b0477b8ef63a92561c7d503592b0632f863723560d824f9c65f13e52aee1298255157308841424ab18d5a1a12557c4cb03652aa612283ce8807100c1f44aa787d2101c7984aa58c7a07222cec59d0bee0722551c40719ed0be617c87ea94f319040e4457b858615ec7754a7587e2101c6784a3381aa3c7a505cc8b19360fbc64949f38cca0f3a4d3d11d1a850d8e6458c9906c6323a4cfc99f080610146ec499f9baa101c6fe4975880234924b6c3fd07fe0fe471443158af60c522fcc5f90bea07224a9c3b912a525a62ae83ce92a70eec456494f9112388a4a0ccd707de3352086c01b0219230e10a8cae9153184c31283ce85cf14dc173447988f212d2452c10d02e1228e2748282883f107c1894117822e05c243dc82f1046038440e45499ef6080c081854886af154c1ab4805810a05c2401c2870f5d1ffe069810c8a93135c129852b0a911c9628c80330e491ff628a85191abd1fa634986870c5110e621c88d48fcf169c102447588ea0d5a3f2c58f074d0d5e2ae835682c711cc0b147d984be066c3ec447d8aa611f23f1c2bf14ea0f3a3efc8a5043e084c6e547dd994606dc65c412381aa008208fc123023e00823ecc1bd0e1639c21b3c4a706cd08461088a788fab016402a81708f97432c1ed45178a2e3d223dac21714151e4600d80f68bb3)) (q (ReplayFast.packedGroup 6 0x25e413080c710a645fc40f80250776394c24b88d8804b07940f18547103e05f40ed85910b1e14f438e854304c22bc42aa84bf06660c6c240900f077631a45e38e2f19ce367c6a484d5004a02ac16e8045204e1d9c367830d010203043644853918a21440ed854703c609840638abf0a86269a428c8c5124221446238df7066637740228de7063632f428a80af1d69214649085470f811fee42887fb10a52486462854303b624844d3c2f7001a3d8c30e49a386fe32e24a4cc431bb6379468f802d197124862a381db221a04243e5491f921e110448549158392143c3518426918b151c0f181db03ca0d04856919d12f2098406388c522fe09b246dcff70325231630e915107762ad2094c01702511a761b58de084e709cc34e8194915f24ec49088e49117132c5974099830e026229ad1d10a6921d646c88db086e238a1fbc3f71b4d09664e989e104b22722407c6670975202e1e7857f8b8a15fa2bdcf410af615da3fcc39b01463d8a3eccd971df632e23e5d15122f61e4e1bb8a768a03140468e83ff1bb11bde8bd91510db30dbc58f46258b8a072230ecb1922b1184e28f8f368a6b432c1888c5f0a6a094a2ecc57d014a0752094c01502521f522e3c00d23d517062fc824e8af3440478d450187f60ff469444ef8a3a152a243c7cb1ff111d649c823a88db42b41a0442fa16610b2211c5c709de170212ec8e304ba233a20fc67522e90fde10a8dec87572454480825f11f90e666ba8c4a86c3040c26b43158faa3d8a17acf63002e10ba11dce89216646d20d6c6150c1a06b2117cea51d12109c2148537216506b616386970ded042606381ad215a06bc08491cc834b034c10340c584d2247a037c0c514dd00ee01d82c104f608ac7f28047034a0dc41be8bd2807701bc7cf803b045e0a0c037823b0e2e1164148c43d04d908ee037807b03b24294856918b1eca48042808af4845f2ae401dc61d0075049e333838e80a70eac12a403b80de01ec05d80b9232e42948c980530076176409b83488077014c13d85f100de01ec0ec81e5232e00ec093829f0c4e2d34048831d1e3e081c3ce823a824f014c13d806f00f6076405d80b90c4e0a44752810b169a08bc0938170852301bc313805304f617c401d838f04f601bc03d80bb0172465c1488e3f083a25c470c831d047708ec49f403b80f602ec05c9197214a464c01d82f50042411c5a384fd214e133211dc9a7120d014e155806f00a60aa403d88a71f3e045e25d838e80a70aac0378f9f0c4a09d403d80bb0172465c85282a9022e014c1c784bb089e0e643fc88a480a7014c7cf8487083e0c54227846d08ea0d8208bc06f00f602ec05c9197047612ec08b844f1002229211dcf9f071d045e0378f9f0c2618948528b651c7d031679f8a3a80df01bc837861d00df031414285471fca01bc19c81e71f6e0b945c68e3e818b01bc19c8117018a08ea1c7c793069b0e3c1a6423b850603d47d741bf877a44a208bc1170b220cfc19e80c500de0c6c11d8f6908463a840ab81bf050613a411a820b0fc63c7c3ce822107ed108e19f833d018a05021f4c3e907760e8443743e9901621d21a6c4231c4e0ddc666423b83b6045a0dfcf2900e23e9a08bc0c500de0ce419e819f03ce3edc1728af481ef0e8c4d140eb89ba0fa425c40c58a8e0ce403780c503ce1ad4308853f1f6e0b942a28b6d067a38fa062c54705563f9419c806f05ca079c7db8b8d13560d82038c039027e04e43a1406f86720314142827b12720cfc0ec81e5017202ec0378071120a0314142827b21fe1c742f880eb055e151429f850d1ed20b1c8dd823b13f23b7a075c0b9017601bc0388905018a0a1413d825721fe1c740f280eb046a0ac45c1834d01ee1b640df87df090224342b08a1d1e7e28aa07bc0c504f60a1438e80b9017601bc038890501d60ac408b810301ed0d367f280c504f601c4142871d017202ec037890503ca03ac158811702062e0c2fe8b790886164c1a680f70db10d360a1834d12e225aa1a6c34d07a628bc20e836f0f9d0d365af8a20852308fc59a817081d70a4431e829703fa2522062c90500e201bc05d80b9018a0a0c075810b154e1c740b880d5129103ae19f80c50672079405c8905041608841158283069a03ac7e1868307363f942bc41bf9cda35646e481bf0ec915e611a831b033e0d3c231879d07ef10745af8f890a32065c37c871507ee03243fa43f79b5e1ed4698434d85520aac06284bb221a0fdc090c8af150a2312062d0ff0bfa08ac110890500e2079419c82ab0552031409084510bde03bc38e860b101e0fdc2bc850b069a069a2bccd491cae36fc20280f887ef33cc729812386ee39a2062d0ff05520aac13a85fd0456082c482807106720c6c02f8431024217bc07780c5240215d42bc833d0a8a203c3c9843107ee1f6430581c9069a164c09184d1102729f44d443f7871e222a091cf8916be3f8c71440c5867210c409080ef05520aac0ec827521fe17f41158221120a0d0c409880f02460fdc45780c4902743fc2d8c1e50a150fde1fc83f71a9d03164fe8a351426031454341239cb6352c5ae8dc0824309d4110807100de02ec05c83390e3a048490085750d1e1a2c221833d0b62204c09141218e3a09d4482807100de02ec05c81e5024205c40868b8d96f20d4a090c121166524e62288fae9263) (ReplayFast.packedGroup 6 0x2caa0dfcfb9037e24522eec1f90bf2094c2088a6c86130c24484428d8bba0a324f5cf3f121527a673f8dd887bb036c1eb83dd0e2e073406a491f923e241a018c03122c517d628185f5220123165a188c51bd9021e72d8ce9010e39324bdc97b1901276e044899293af325467b83f319dd0c2e1858426913f114c44f412f980e04bc63349d39dd63d040ea49c9839a09524ddcbfb043e3042051ce99215a028a440d089110126ce6ab8e6b07e6397a305c5ef0c1526ae09e8137099926a600890c6911f0ed41cf83b7111d269e2d584269213027c1cd46bf9212243a15fc2bf04010c4e0ac8ea085a30b4435f400b80160c4a032c02900c9263e38b8b1092a70fec1fe8d4506ca326a44cc0f711320e945444441886e20c221dc8f5087623e20dfc441037d22b64c7896e910339ec1de83b9110122361eb879c887710ec479481395760a0a245c15901d904e609c85c6890b1214245881281470e5c1ca80a322d1029e3ea8243014d1d364a981be8d9b1d343c441bf837e22341d188ac813f027c36647ef98de06e46c4473d8e7a14640cb8b670fdd267e0f08284827f15a42b389ba827304fc09c817090bf287c1de885e8f23003c3c8498d837230ba4c5c519200a065a4c4ca7b05050b6e16d82e11c1d242621b8908852b05c414a81a48627114c227831292ff059c5ac43af8bf20eba4bdd16d18a60fac62d4975893a289a4b7c98913f9204e24288128917122c25289b292d7316c0dc8d7e92c731540dc8d7a81b303646644957811202c24a4c5670b19250e76a803a92433edc74485d8923719ec1b28d41080e3912219c3c5086620c248ac0f71fc1185e7848c5906fe300a23fc55308fd109630b8425121d244e5058a7517ca3342462cdcf07de379243ac98501122132429c4a71315214606786c4904b258c3f58267120d1fb60088ac68f97078c0ff476d904a208a1eac5a51349093653684d681d712ac4f54025a33a009412680750a8e078c07582c1008e2464176891681d70e3c29d860f0b1e0f542a082ab0e3a0aa407543d581020b044d284d7020605aa126c1e503c6467426a8261058208d4574820b0d92009435c858f071e120414d82a90556093429a873d0322239420e86ff0b6e1c844f4898d13b60f54044914487e30dc472783f11a99135626a881e88df1064237443d9e3e116a209c92304be244a0b5c6b30e3a12243624025887a151c012876d03c605ac11cc081233905ae0f1843d0b1e1c74012860f091208e415587cb233a22bc0f18ae711be0aa47708b0703ca18c4209816b10991f2e21e858f004a1c74307853b0a820aac35983cf0aa612cc1c7476da19611523b3c37d18ad1d5e60e840718f919ee5518c948c67267c68e89751a5115be0418354887b01d40f184572196451a0b5c94313ad035e0ba8834818b05ac06280d6849b45ec8a8836f1ada2c9211cc43100e907d64b7897b087625fa055c1db215901d60fa85470a8214ec03a8e95001a10f405540f3934a0202055c075004a07d42a385411d2a00f4008824d0d721c740f18ea102ae135c040856f0a0e174c3a0407580ea09340fa853b0a8e00940ed81e3215a3c6c1df85f12202291c1138fca80eb09340fa853b0a8e009435c81e30b1e3a842718ebf02ae05640ad84d7122e0efc194891901560c5c03a800d002a005c384823901e62b1c37180fb12d502ae35c8ea102b614ec2a0871d0bde2c3c055443d83b63b72126d19d03ea151c7fe40ab8d723a840ad815902ae163c2a085470e3a17bc52d80ab064a25a43848a0883eb07d480780250d7207d4750815709c6078c0ed919d04c2031c136843d0a8618cc3ad824c8c6742b43f64325954a0724287875683eb009435c8ea102b2055c75f84e30b1e078c0ed81e50cf6147c1928261018e10a41308ae900960e6c240824d03ea18cc30e88e31166234440f88d301122c22319c93110ea255c26a83a522a10c9633d851f03b60c94214c52f202e3b72192c58f004a1ae475081590cf6012c1cd851f02b6079421482f700220c9456387cb1292235c1d2881e8853009435c84e30cf6147c0258ea102ae3afc2c78429085a18cc750815b0ecd18ce28f871d0972118c319476783da1bde17b80110d7519ee0f181db233a19ec8568341077e07fa33dc1e3004a467436481db04c2031c35c8ea102ae093433d8b0c8d9323648cf87ea8cf700940f1919d15d2098435c8ea102ae43ac27186670f89155635183d68a6b1a5c3e244d5905209ac41c44bf92ae24b2217c21b041a30fa178cda5042a376212ec0110e8105ae12e80d682133ebc2174025804a078c0ed81e502121504178826d03ca076c0f1802502121504178853b0b1e164438e816b215a135425f82c10be22bc429a825312d22b8226ac1db004a07940f181090a820bc48ce41098e3a472c81d81090a3e012c74a854f1e72003c29584d5064a098412981c702ce2d641a94325988e37dc6f38ddd1ae232f419280af2281135679c854f13da391c57b915102ce19ec3b6410984da391c08480c704c21bdc4f644bf922e246421f830d91be246c49a416b877e03048da8169015503060b5893e815714ec2a0858f0b221c7448a91b502d2141c29d85910e3a17bc8da90d5015625a40af847c815717bc07790d508ca16a2040c3ab17023f7a012c54703c6076c0f288c510a2))))) (q (q (q (ReplayFast.packedGroup 6 0x196e35b827713fd18962ca90668c4321f41dd8a6e854729c4729428185060a8c14045d18fda0bda2e7c89107d209ac3fd4517880e145a2e1c5c71ec5039e0dd821901cd065628c8029043606ec0ca457f803e0ce403d45758c4e4022279c04514b5133665882b91b9903d600f80f4892b1ebc38b44218faa471212dc51d0c3610843e2425984b60962225c6610cb6173c2e2854a8843198432d86970c490f8e0ed8f62863b43544464317984606e46bc4313808606e452d430f80f60092161c51511b50af64ea839c84df147c4a842638456051211cc4fd09f24192082c71d0b22147c199852d0d4607244b48421203e0c5a03cc079020908be2328b40821b079403d4105889a0c145248313073503562b383a3092902ee6378407183101e618286830d1e1134862401f803e0ce44a180bb003e0ce4506831d061e01e401c81e5234a147404891971fca07843a0823881970ffc1e040bb803e076459e40b984ee00ea00fc01f1fca26c48ce40319aee206c6be401f84ae09bc7f280bb01720e3c71f826d006214740658f6901aa03b43068105021a0e6c40085290aea007c0eed0f9049e16940e4401f817602e434a8171099a15d42948257114a1ffc00f85d103c203ca086c6150c1a0794278810d02a60af40b4804701020aac2e588af16c2098c818856107c62f820a9c96910150436160868512d215fa06ac51d04ae07942a88165033e054c80e854b21ea2d6483a835301aa14ac18584f102e204341e785c10cc241da065c51d1c7e0e3c12b81e5038a0b0c0ee8fb7003a0354235822f02e2032c0cf826121ea3cdc2b885c0819713c40e2801d05861474306861501f62d940e78411021a1694127403183b23f94137826d04ae032c018844b15e60784130444b9ed2095c7f28ef11f86098434080c7049e2c34364403181963da412b826f00623bc47e1826115d21a041aac225049d00c60f280cb02ca3f9471f838f09e609bc136803101e322ac886403181963f94137826d083a17fc0f280f103ca032c7f28e3f02ca0e3c2798f6904de07942a8831b04da10742ff821b00621f0412b81b706aa1f72065cfe51c7e0e3c12b826f017602e407687e915aa480423584cd0b62112c01c906b0195112e7f282570fd205c426680ed1ed209b41c7838b089612ec57185c30d6e0aa431089c48b87095c07687510c4241b2225c25715aa25cc0768fe504da10742ff86ad15621d443ff8b6f036e41b2065cfe51c7e0e3c12b826f15aa480423587e9017602e406587d10d5a02e405d826f04ae3f9471f838f15aa480423587e901961f4435b80ed0b6209b480380ef20da09b420e85ff1c7e0e3c17c82650896118c56e444b8a26107413680310896383c1be8ce488970f942ca85c30f1e1d742258cd306fa3802018ce611c9e33ac0188e148fa32b544b987e90ea21a144524621836e1f746c3835586fa35da137c1e5067e2d8c3e885510c363f9450d80bb03b23da40f086210bfa42ec04890a5232e2a8405c919d071e38fc20e907521221b8c1aa835304360e6c2b2869506922d7c40486f90e0a29f43ba8f55114a286411a81e904de0a6c4a089291fc627845258a3b0b2a06dc1da8d80928335e40db81a912822b6a137c1e5148e09bc4b289cd14422c5c4c14a7d83c21f4419f84bb08aa0aa446480808fa3079419f85510c42183c30d90bb214a3f9405c8a7d0736446c34a907305562dec23187d108aa23240f0823894fb3f940f2833f16c6429457a4a1d859e00ea29ac0fb0a6928661198a0081e703cc574442795aa43d2117c22f1f0e109a4d8c1e10075259650e890684df09bc50c492992ca22fc494896f93623d82137c43d1af2065c0db826e90a744bc51b47bf8e0a1efa32ac69f0ca919de429896e81ab035433b4a7b895a3f1253ac3cf04821ba252dc0292025027e0b0809e946b09140d7413182ea0224098498fa15a263a298c5311ccd28c665280691815106e20d8a3294572ffc15c8c3c9453186c513c1651f352896339860285172acc145497b837625ea504ca7f14110b4633282d081e303c4565476b8ed62b624a0c94106fa38dc1f78e38942b12d41c7425b942a099412d8a3094430ed44e64a1f88b628760db8d788f9f1f3c6e682131abd286e28d8eec874f3eec1d342e989f20ba2503c1cf1551281650d86311451280e7f483be875b07941d6446b88d62cca39ec2150e79275617e81d50bb2444a080c10115d50eb67778a9a85f70eb4581410185f63e2c08042fb937e280c4ea82fb13ed03765028561140d027e0b380dd013d27164e28f4713951f9e0388f4c88db3da4236433186621f9c49a409d85822dfc1a882450139284e1b78c0e88e311c41a84473962a11cc5614a0b9a160df46424a0998b2313c1b58c02934f33b410f8c90915b05ec41747e782fa20a215fc2bf0fcd167684288b88a1f143c4d3859c90a722b44298a06825b0a9409649fd8b96110a4fcc6990c9d27b60d791851e0e2d42443c887112e0e94543488787420eec443497592ea28942518a2a92eb125c4ba491594e60d022fcc4531f950c1e1838b588bef02041b6406b8daa0014035444787ce111a0fbc27503ed152633f85f8861717dc185409d813a07521c5c481071d0ade15b838a842f16942a441a3842e068a31dc2dd0c750d5e0c6835683e7085c0f945f98d16) (q (ReplayFast.packedGroup 6 0xfe61fc84051bf11cde1ed90cb1d750f660708902809f0f6439b8555002e040c8b48254809b013402781388e63443c3984a9394661e72548c7330cf903be07785a321a92a3e0d782f515e10c8e5478c0706463012547c32f064e334a4d7c2cf044226ba4e6c2cf15f5272e1e78553149526d668f8ded0d1a3792287c5070a1d11f6014911887e332fc0578de882c741541f88a5f0d7611f420c8162931b08644c644d3939626d415789cf093a134a4dac9cb139a0ee44da8983093e1cb442581e11389134e4e689b50ad2134a541c127044e169414f820700223a4a39fc5f10e7d2a0628e85c50a99039e7278deb1a9a38540738c6c911710c48c889ac8a6f092429b81b30413005c10442c98e3a0b22208c1c5003a1042011c02321ed220e011888281fb008c07e467d804619f2331c6630cba0f3a0e9c1d31115281e6fe82151b55225e50382828c4318841d983b7112d17ce26f84ba8a4308f458a41c98a3a1a5c0e443cb80522af2011ca9500460df4549402387962a6429085f300451d4e2e2854e828b12b408e81850289008e3a98a951532008c54a8a9706fe2a4a011c0231ffe2a045fb8a8f05ee2a441b58a928ea70f2c7a78a9887972a5454983cb06fe2a5a1e5ca8315260f2c1be8a9887970f2c54782f706d62a421e5c37d15320dfc54b8fff15020f941e587530e061d947568aad00452abe0388f28852b113c35a875084a31a2414a82509553020405f8ae8806329d40184aa7854a079a48ec51d0c36152a12fc1e5126e079412f891c954739f40e784c895433124621837718010fb61f685d69513406c1eb4a8786ee0d7466d4a8589464482513cfe907351fee04885eb0ff5286619a833b0ff20cfc0124637879e18dc51247b18d361ec23eac7d5143124a6513858f07db289c357892887d70fac1f68d5310091ede3db8a7f900a26ce10984cc8f6f08543db43eb87da26cc40283eb1aa129f611e820294eb29d41b8837d1b0d29d6653836f19451c460b0846b20ea141c5ac4047808e1c42010c047004126ae02389aa820b011c08245d1808e1742117c047045d002e023800a84b7011c12d444b808e112a210c0470841054e02381528a6b011c29a46f7808e1bda538c04714e9106e023841a940f011c50347e7808e1f9a239c04708e529be0238b2e93db011c4f64139808e04e21f8c04707e121460238850864b011c1924555808e1552445c047111506b602381ac94bf011c56341a5808e0692038c04700e104a602381289497011c5bd413b808e04ea51ac04716f128ce0238a3292d3011c4b44a25808e2dfa510c04716e514260238508914b011c45249f3808e27ca50cc047155d22a602388a88fab011c3ea4743808e1d0a39fc0470e7d1ba602386e88d77011c35d43f5808e0fd2372c0470dc91b5e02386d68413011c10446d3808e1b4a362c0470d891a8e02386a28d2f011c34b4691808e1a422e2c0470b8916a602385a88b4f011c2d3459b808e166a1a4c0470691132602384c8858f011c16340fb808e03ea1e7c047079d05c60238170941b0e3c2358e3e93ff073c8c549e9878a3b124eaca5f074a21f24e8c1db1ed126c678f8047220e1a8a4c6c21b100925968569169240103960728a9a92a730440dc8ca882d7011c2c7816a9283011c5bb43fd87f60ff440247f98ae63edc3fc4929808e2c9a48dc51f0a5a0ccc2a646f38c5e1a7c379825713a11bce7ed86f30f42037c3918b3f04651a4e1678cb88d0f007c896459f949e1584525459d89b622cc07088cc82d31bfc3bb862482b71464035c21f00d5011e0238ffd008e0ccc023833b0b3a056c0b486930b3e10b455f8ee28b3b0cf4023415b8d0e011c0ad833b1d4105de0bb859c91b70794012854700f5038e06180e290333fac0a185c6808f011c40c8b3106e22f4a40cc04706fa2c6a18ad011062915e62978578901701443e3c01f1e691dc668080f5037230523afc1e3050912ce15784b28e93105c4b8801b23f11d0623b879c87db202c40c840507da398a31dce411cba0dac6764073803e01ca2abc2b9190d0e161c285570c751c6e2c8862302c91c461218ac282a31c4438d81508dd709d426b466b8cd6289217bcb5305ee003c0088b7c86030114193830080d700cc3928fed00d61c02346c4710ec9177611a81b48b5b3fb40028afe8003000457f454980023aca238c7010066087c3e3430985c240ca15ec0a50579006600c8308852b1a3414a4447864e111a098c6b1026102de347874080ab015405b40d782f2035a042c08508e111d634685488583007c03d418f831e1772053c2c1014d06b628e81ac85eb0bd478d42178a3a085a1eec2c107b911be4a9891a87e311bc563438786fa0fc2184c00d06110a562d68294868b114423a41318c6e449a088c08f02220d1409886eb0e921d7c1c386750ee105de0ba81771051223601480331831206e35b81e6901720644d9480599362b3c6af4801841a13323ffc7ff13d237f23ffc7ff1be20fbc6ea47ff9cfe0fac6e847fb8d6618a23f6ce1d1c560fcc69b41f192f20ee40f847e99896085461b469d931a3582069caed0d3900860c680d3048e2014010469d9bd61a7465c47d1894613d23c7c4a909e91d1615582a9022d07e60fc85f489971a2434084cb14691d063408241057d1a560dc8d908cc30d145aa8745169d) (ReplayFast.packedGroup 6 0xc3a140c58f0e3a1424357831b0c7e192432f87530a3e27cc14885fb05010a4618d82908c933ff41c7463f9ffe0e3c155858f0cbe0b3c55945898c3e1e242c445a5886241e22cec07d158a2a5a09ac0890269160e4618cec8aff0ff4463455b925625bc4924425884a167440241df879e22a426581df112d0f1e32383c68a27164446740098e2a1dfc2cb800909ed122e03e887b152d0e461a584b88693160c324867c843b24fc0c1c8d900c620ba0a0c44f23e503c679c8f1b0d6607e4164868481731adc156407188ca16a2002c515000a445a028c01f05ca0b0419c833f00e23bc400f81e71f6e02e402889ff120a0d4c1a8819f0c7e1ad451040b99fca38fc1608339067e01c4778801f03ce3edc10e835303aa122c0cf4071803e15fc3f1801f00f63f941c78e3f003e1c7419f80710a0e05942f5907505ca1b8c848835311563edc7b481e70b4a1adc15383cf0722060c45240719fca2154406833f04da0c6c1c78e3f003e1c7405c8ed3006203c42a284430e2228d42ae855b233a03ec0db8513083a064c38086e704360e3c03887d3113a0ffc0018a63103d01c6172871d069201c43f382a1031503c67f2833f04da0e3c71f801f033e0b9484880f106a502e67f28855101a0cfc1c78e3f003e3ebc05c8f691f6e13c44ff8141033e0b941a941419ed207147f285fd01f610744058f1f0fa61e743db40b99fca38fc00f871d0282151405c853f09ae110c2f882e502ce15dc2ad881b139505067f2833f0281060e0c184ba857332bc15c8dc290ab007c7f2874d11020ce47db8f69143a467401881b710a916962a282770be2196c12784d70b4a25fa3a1c16102b21d0a48ec2851d5d139e15584b88357003400a81ab09cd112e28e8a2908962472561c3bd224926ae85687f889131c74308848880e700e403989ab0f49299e160833d083929064a8915094273d8c80b846c923b186c57e891c9343443475748dd9806284c76747cd8bfa1892101c23d04062a8a3dbc21f0eca3f8c37c85950e1a33946ce90951c9d083e3db821b041d1ec60ba80890f610b2e56b88f084d709ac3e682cb0cf2299a400c801055e23724c4c4531481237647284a311b1200645984a511b11d863998f588cff3d843b08f5a851b239446e828d11a5052e2f0814a826b12a409a443d887a2ba21d7c19f075d185e30b867e8ecf1e1c4c4467f981a1d9c63f46418e1224520bfc17f02fa21e229bc801134113e6320855e89271a0429b415f8d423b42023c15f008d04461d28110845f19fc117430789f20c1a23ec5470581106e3548ac2806f00dc23e43cd82ce106a00cc0170031018603083cc813b382c04e411189260442178c80105e108be345822e81e7095c0794a038636280a183c503060d19ee1fe867a8837055c20d42bf857e0924149420f900a133410787b6959f055c0b381a48f7b20043de4acd903e02244594acb8ac2128c55fcad322e5240e55f8902953f07ec5684a83808a3f42503c0e5240222024f5c5190a2a39723d8c5610f6127066bb81a91c01099e49b890d04ce25f2209c41311a126b6227877a9347113c7e4494f8a7a2cb2280c5011d5d22264a788891a6e0ffc71548cf8b1e07221fbc80107ed203601b802f198d182e00f8eee89eb200450340c1935a182c060428d8d3e20344e041eb919a239446788b311a212a40f5828d09e905a60b48724809b01340394957934637aa4a6c2270b4a2a0c2ed427d835e077c13e44178a32086c2ff8b6903290c462968417066a3fac18880171e3e13f42d5903b1faa1b5a0a7c627029d1b9629686e488ab161c3708956887b135c04043f980fa2a5c1ecc3d9127d0f8e03e9083152d0f1e2eb90df1009016600b91c4807b016401e91c4849720bc4b087eb166e253201ec2470206042c12583c715962a7c01e8e9d0c26059421e8233120d0f1e02c83e2849701641f1803d078e241c02c91c51d3a2b2c1fc82950496040c5658a9f1d3a0244137843c87f3092c5658a9f02ce055c1fc810b08aa09bc54984fd12a10fe602c91c4878f2b2c54f80591d3a08cc12391c484972b2c54f80591d3a14bc7b181b30496091c2fc81d7046614bc02c81b302162b2c74e8a9f007a2a5c483890b078e27ac24083f9067618ca0a7c51f029d2b2e28e80591d3a14bc0c6834722ce185434480d2953f403c74e919c918b430c46246e5866a42a201ec52f00b206cc1238f6304163a740e783ed0f6e082c74e816702ae1b9403e803d02860db21f6c52f031a06b41f6479b826e04f40b846098d4a18243cd8733153d2b1e78385c495871a9434f8acc957f473c466495b83ca246a193c049064e256c2e64abd9192418a149c3cf05261b1255cc225213d2ace5ba82849003086c40046fb8df625541d28836955b24342b08910953323942b088e0806b06dc6b28d771a0600d46c447d3992234bc1be8d4c800b3fb438080050fa52a5e68f8c8906ee349a201d0ed0805265e2cb8037132d2a3e00b82068d1318344b481c887b30f6445d43619c96395c1f98d4882d70aa40b5825d83c62ba20b5c58f0b221c7412b853b0a82097424482a903b61a24547858f0e3a12242c886e906c205aa344c25703c6076c880808084bb07942a3807b0a82164412b86890be217ac30681e303b6020458a80251d2a46b412e4a958be202024f5c9eb1201))) (q (ReplayFast.packedGroup 6 0x12e210bc6fd071d07ae1d28f92805b2b0c133402781a62a840138ddb1972255c6f48f5105ee07aa013c20105ee009c7a88a96804f009c0168cbb196a111c207804507420eec5fa82fe840308041bb83751bf508066608373197d00b61bb8ddf005a37ca0f5ca97005a379209ac10f026907767fc88950401041e1128e9082073abc54b83e707fe37d2052c5450a7e2b543ce80a503ba3aea052c501014a1d4475586b7010102964b6879d0a0215144b98ad5014a020435b86290aaa1c7427f84630abd02964b6879d0a7e2b542f880bf2202041c0818971014a24520eec96d0f3a2c34085877b08061bf427c41c9920e2dc446c41ad8d6e18a42f58751003e1d0c26d82d3152506ae463857f1c2e0ffc69741a787a60ff43ef41919ffe3a82094c07d0849046e220883881df156c4a540a181de0282079c561093a1302050c0a115fa03cc05084ee81f70d042a840f38b22163c34b80a10a3a1754077c0a1055624a2050c0a10a8e174c30680a10a8e0b0438e851d0c2a163c29d84c7100e076c0e488db04b6089c17a40a1900e028407d82a503c203bc78d860d0c2a045428e82a705320a8427285db128201f426d854d0b46166487d80f31d5e122c54b828b20da0f9c19e8a7722a202bc62240f38a3a176c2d1811500fa014409084bb01e606ec0f588e081f7028430a851d03ce03ec15782a90302182c4a040fb825203bc40380fb0666046c15586670bed046e05081e7003e04a407d912d066643fc077860d100e04542d9919d1dc202044578919061a0a6c3558499082618bc0c886530f661eac3b7850b060503ee05081e7025243fc77080ef0c1a04542d980fb05560a6c08d8413115e18bc0c886870859046e07d85cb0252183430a88070e3a110c4b480d281f7046c2b280a103ce04a487f8ee101de201c28e808101f617242ce83e30e3e1c74511850a81f7046c34580a103ce185428e82b1129a250407d8296823702840f381292402183433190ff01de046a0c8c8af12320c3435584990ca63b1c3d682cd05f1046e0f3801f1e36201c2859151023504a605081e70a3a1f942a6852d24020454453860d0cc6007c077880709ca0aa454d8a4102373b84470813f0cee2cec186871f13cd03ee0aa860a81df201c30680a101de14fc28e894d220103ce6388c1e81df201c28e8951134a089c403851d12a215344d286151502085c31c84e481431834403851d014203cc077895114da094a079c411039e0f52052c0a50e1103be050853f01de0454403860d0356014407980fb049e3aac02a81cf0c8103ee28e894c81e714744a68807014218340e2801d0a7e03bc0698115038e0ccc1ce893900a2076412780bf039e055c0d680ed04161d3483681bb1a7903be0e2801d0c1a1854403851d0d1225a40e781dc8143071400e851d061e0764050863d01f6074420881cf0afa03bc2d18f15023601f40eb808105f90286028851d0c1a071400e830f0a7e09440ec861503ae028402a81cf01f61a5c34485530e120fb410591c5002e14fc08a823b07be0104006831b0a3a40941548e7305fa05dc0948919031603cc0d381bb204206420d3cc7b186a302a079c0f31a7a069c1f38c0918ea3bec61941a7982e0d7461040f3822a16cc8f9848103760a32077c1c5003a15dc4fe40a1861e201c0eb851d0c1a071400e853f04a207642ec894d014207542bb841113fa168c15880f305fa166c7a9919c8143147408a85d9061e18340e2801d0a7e076430a81590142074407d8689035a154c11882a901de071400e853f0a3a03ec2a9860d04a2045418c91af05fa03b40d3874d096e088c0dd8c6a861f185440381150a3a16cc16087e512a21534540809103b218ac0eb865d03aa17640ac8167154a176c154817701da0ea48a884390cee239476388de81df03bc1998e3e85fb201c08a8a971d5e092c1f38cbb1bca0ddc6f942e98b1e43d212dc807004a076c2bc42518b9210441634223890a1d347188e4d1a96361463583271ca5083636e87b8813f027c745416d8a2a2c7208ac1150c36154408a83590c360ba429485052396140c12d852f041a088c3b3811502d9083608a83590a5e0c3a08ac20d04a20bf408a84b285fb0834128880e822b0834225853d0e3a186c257811484a3094419d8e3e84a31c7419f83350676147410684df08961c4429e81db14de2e2c012420d86760e3a08ad03d0a25030670a914d18a235dc6d68029046e08343df89c080df094417e8f63002e00540068f1b215a095c15382ab053e147c27e818d055e0a143d286ad0a82189c2a281e7169a2dac23090731f86120408a80c100dd118612882fd0a3e132c4f9838e85fb0bf40e78251048a27cc28f838e85fb0aac12882a704f50946128851f2339094615382ab09fa13ec0c68251022a0a9c1558a4684a3110c57441418be23c6a08ac31b050209bc18d82c106360a042a886ad055e142417e8e89215a045402e853308c217bc5108639054e27cc0a081d90556042c2a8818b02e2094406c90bb102914262fd801706360a041df82ab0aa2183c85d8091053e081c2bc8fb706360a041df8551039e14222fdc31b05020efc2a88f631f6e459c284cac10dad0a0618d828103b6142479c851f23963d8c00a89ab15e9142614081db1e361c7439f430f81ea174c012428186360a04148c1e51ffa) (q (ReplayFast.packedGroup 6 0x6dc616405f943e03140528035152e032c03d805e806b00d454b80e3080e04ca052d0cb07b6269201aca1f01d2031450f8233041e0eac05284531216243401a83c503c2208a052c6b715aa02943a88a5f002206b2074c0e90e6d031650f855102ca040409780c50267140419f8b1e825f287c08080c5152e101c0714101a1960f6c7d98f1e818b031411980e98536121a071c5011aea0cfc62540cb952e007c02fcb1f080e0e62005c0cb025e074c24081c103b2078407181c30052002c02f826d065a10e48be80c7122d017e07181c100be07840ec81d3025e032c0e1800b0052079447084810aa244b421881011dde21fc0b9813324021fcc36b91f7068618ac23484d701d226dc4c28a5113cd03a6354813f0ad226044df80e9137904fe398830d0e3d04ce0f2812f11c207640f08565211a04ca080c13f0e6227c44df89f713ce0c843668a36801700a40f2855100be028489681a1030e40640768775062a002c1d386d708ee135c462891712320c840da40cb8382017c0f2812f01c6154405081d903c244b412b90bb114e081c175891b04de465406591b5240210e472b8d490202087c37584d2840f079407181c103a6120409781e104ae154485d88a722fa00a4196826c825f074c24080e30382017c0ec81e10342081c8a891f7062a061c10481bb025d082600382eb00be06ec8614207800e0bac0e9848103ca038c0e0805f0aa207640f082572176229c097832d077e47dc8a9412f825e081c2b48a0f056a2842097c1e522aa04ba103c92b227e1c7a0e9c0e30c9107060e080290387038c7fe41c1803e3b320dace2d07de38d2071c01f063602a40ec80e3036a0bac00381c11a9a306428a879f1d6a340c02290ad1a7507060da82eb000e007c0e08c6d180e0dac1bf8c6318d60bdc63381c3014231ba0e1c01f18da456c37f87770a2a0794470821f07e615848ae41c1863602a405089eb00d906d6071802906361f4c02d813981421072071c01f03b244b40da838f01c63d8c04b813881c7007c0718029063602a4767879f14e906d6175801c835f028467641a3807640620cec5030a5e3ac20cdc6270f3905b603e8a972216257a015c02b05dd053e2b08a5c826726fc42989e6825f079449b40e38142286a06cc5f101423f2a068c97b0ffd032e8d680288193147c2a74007800e0076807802880131e6c03e400780523f9400481c5000e02845a580c11a7a06ec3ec40078012071401480a1000e03248bc8811003a06e4637821f1a7900766c4821f1df6328a003c14f0a5e073c28f81c5003a076c79b89511236188c26483450c7a03640508a2f003a147c2978f370992154c31185fd111a038c0038c3b18de032c6344007945e038c4f5888d032e1c0437386f90e1a03442668dbf1b86364c3cc8559000e0702068ca2f01c627ac44681970e021b9c06880c307821e642aa836081c7343c6a68efb1921036611e8209142d01ce3b287010dce087c1ff8548801300a47f2802900e60022068c88d1cba31bc6d18e3519da1334517807f05ba01148668eac816f0b3c1108b0a801300a44469151014245e406c8011026602dc6138c3118de04bc6038d3d0ab201fc4f581970336067437c80090e1a038c61d40b7819245448bc80a1111a27ac0dc81971ac6362465186f90e021bfc2ac807f0e1a1b9c3bb81c3050e02dc6b280c30f323ffc8a940b7844202dc23a87af040e16a406887cd02c904ce06480a1043e1fba064c0c91831038e110880303850366360802881a306e46c040c98372340a060caef1bd501ce28f8428805300a46cc4041858a09ca014ce15005231440608041198e3fbc38686f91d5a082c0394029998e00a406080410a2a3fbc38686f90796064c7568d770376082c050852f1b9e2e14067823d08ea06bc1678aa2818334bc02080a11c2e1d9437c870d1fde331a020ccc70082028470b4041808236b40718d2f06fe1d6c709404181c634bc03f802f0ab2145410a8597032e3bec37c8703038a1c541bf8e13209e373c06082db1c1e1bd418482110192148c02085dd1aed030610a80e31a5e0dfc70981430346034477d81c5051207a41438dcf02da04cc0b98e3f08c603643388971097212d42818eab0cca3a8434891230e9203020b6c02f042a3bec2cb85590dde1df40b686471fe638fa0b6c515032e1bfc3bb816d02be16fa0d1c02f0a2a0dfc7098efb00fe15641598e3f08c612e432382a7044605b2071c5150ab200bc03f821f1df6038c118812b038a1d941bf8e130e061c0437c80df0b660a1c11381b503a636b406181a30d960b7416f81ab1c021d2470341d38b5e1ebc7fc82210556373c2ff8e1101b6121c25d83cd08ce119412484df09ba074a0dac7650dfe1ddc10f802f0a2a06d42df8e3f0b2e1bf46d641b582561d9437f87210e061c0437c821f050e191c158823703460b7c3eb8e070cfe118c3f041a3843e1c54061877f046a165c36386f50346010429181b51aed08de1438dad12de3fe4110823504e2373a113c7650df21c5416782d505a60a9c1508dcf044e08c67898e0e844f087c3d78dad01861dfc11a82371aee11cc4f640e38ab201fc10f8efb005e145415980e302da088c15282a705422652111c5810b41038e143821f0eca0dfc709802f0e021b9c7548e0f1c7e118c32382230f5e038c6d642238552) (ReplayFast.packedGroup 6 0x296c036808900c2082c10c8b4b12ae3c341f8400580ca016c003802b22b61bfc3bb851504ae00a438e851f00f600142fe85470a76184431289c7055609e42d489f513ba154c4f782a908be22ea002c07b000a016c003802b22b61be438a8057059e0a141418221046a1ed461d400580ca01ec02d8007005600bc05683ff000902b601581db00b600a4003915b015a012c03d86f91c5e1fc438a8705046a1ed40d48dbf047a360a056c8e30df21c1412b81e508620cec064884f1372148c05681e313ba0a0c81f8609046a1ca433c8fb50f1901ee050805b000e00ac8ad87010daa00a402b8c6f00f6012c8138e3480f7151c46a406580b6001c015915b0e021b5402b821f0426028463785cd00ca010c6c44065816e0ae202dc2eb02720bac02b81e500b63b3c176818280b7016c28d82eb00ae3b3c66c8065062629d2032c38f03b626ac26584f10b51016e175805703b600ac01289ab00b60df466c838f233a2d14060821b08c6294c3e1405b83b60bac02b8025215a00ac1be8e3280af079481c8a1d1fca015c8ce8fe50052076c7b4847d00ca17fc47181b714e9015e7f2847d00b6015c13640659fca04e202dc0f51d5d015e19f87ca809b1acc142404186fa00ae0d7802b043632e42d98109134d00ae0268c070b660104061851b05d6016c03287010dfe1ce43bb90930056339c18d8321050233641c78cd30e921b94296812f00ae17f409d91cb20ea17cc0b840658186146c175880d032d016e0268c070b66030c17583fb080e10045308ce7192233a48278cb902662064669404d81d203d467385ff04ae010423e88e313a21f72020c05b19da0134061851b05d6203403d8c0701fe03ec09981bb032a334c38090ad0daa328c0218aab00ca0c6c054855103ce17f402040fb809a002c07d40ff8016016c676821b009a03ee34981e680f7016c676807b043603a203dc01f00f603ec02d8ced01860c6c00f8f8908022abc67440fb80b633b40618c91134e101c160831b1f11016e028811500b6030c6038ce7065a013428d8313215a328a02dc0c3180e339c19681470a3613cc669404d8142030c0268ce7027e334c18f80fb1922016c67640fb809a339c061813f19a60c7c0e280ff01f6028467683fb15f21f0c65c80b70b0503ee05080fa828f06ec4038cb881f7013467380c3027e334c18f82eb19da0fec0a38c0702b60d0485b80fa828f013409f8cd3038a202c07fcce7194603fc0dc81470fb903fe061831f01fe1054383840d081e1ce46728b5718e60fec676413f809a339c061813f00a2056c1fd81ae82b732e40618ce7180e06ec55b413f827e00ec12b8692827f04fc0268ce70186301c196851b0626328c29c8ee909de33b42c1919a827f01344038ce719da04fc0a3ca1d180d04fe06183fb0bfa0cb4368899719463ba4657404d809a189c02685fd027e051c60380c30a3632e408a8ced0436065437f8777062204ba0a3c3371e3a32444a18cb9022a0864061851b05d6203467681470396339209fccd3009a030c08a862719da32e409980f5180d04ce1908a82809b013419a8550809b334c2a8831b022a0cfc6768c07008a3f440998cb8807300e402641339d2e33b4061805b192104be67680c305d6339453090568213030c175904f071d03ee0618997037232bc05b8ca2818703ec673801d1922028467683ff000e331c06185fd1fca012c603832302b5030e675801d1922028467680070e4a1c0437389a701f6339c1ff905f018632bc001812b0dfe1ddc3ae847119ca108c323864d19d20f6c2068449099e12ea07dcfff198d03a650e8cb881c702240f540cb8c5e0d9a062cd4b1cb6393428c816881771ccc1a440a5800e28bc4e2407187ce0f94402405f880e0fbc6a3405d8416263422d82cf03360a12027ca1d0092363c02e804f1e3647140e7801700be18440ed80fa80bf14bc3ce810900be1c6c78f404f809e25b41228faf04ea1d042d480fa809f14bc02a879d12da029403880bb048a3ebc02f81cf22ce013c00b8463072e26c205dc0710f3a3c6c8e281cf002e017c4498a5e814b14bc2c8858f00be0914308827c80bb02ac29c90a11d1242b43ce896d00aa0174311816505a213840b8846707b901c631182d90509017629c8055036201741738e891dd242b4052818d0f3a25b41e78465045e1aec008801b00e20f3c0fb89f31e6e0a6c782407185ae069c14280bb00e206aa05dc1d91205029605d8c5b182a0ffc62a40718f3a25b423b850d060a18f41588181030a219202fc79d12da1a8c1e7846506390126052805f033206e40248a1d18aa45bc4b54049943606e40cc8a1d0ee20c5c4b58c590c4e0c442028c4d18ae00a42938049018a42ec0b2831b00e210644e6407187b640c461c8071189d03160dc802918b2163c2c886a3018a40c450440c58372163c2c886a3062231340248527033210642d4846501b630e42cb80c5050e197c7828ac70c8a153c2ae831b070a313a062c2dd03e6156434e405f814a066422d85010c6600d40658133163e163c2c889a900bd029605280c503722874071840706de3082071c36f190503160cc8a97006a101c5338024814b06e40528b4881770ff43ab40a5943a02ea038c5970709017e52f86bb083201c201aca1f018a029401a805f03760b0407181b7184a101c60940e38376)))) (q (q (ReplayFast.packedGroup 6 0x114024811680db007c005809500da0efc037832f065647dc4b1406f80da025400f83290016007c1bb88dc80db02540f2809100260124005895b0a3e288c8c6406780da2382022c04900ba0aac82d804500ce007c04b912d013246ec839881700160794286895b140d019e022834d0015011600f809700ba0aac82d85f1225a205c35685fd053e076432381a100920794333865f13e6189c063807b008a026c0374045818e017400f800b03ca02a47a591950666147c18d80ef008a30843fe835f0f3e350c685815305ee02f2022c00b003e079405480fb015a320c71c8e6d09da01141af8e4900ce054c36783830d860c02056c05d003e02a407d8c831c721e7c0228d911d6602b43e740fb8016079410f898b0b26120c17d40ef803e02a467a8c9919f6303c28c8072818f017400f904f1ce501ee155805d20b601ec063806f803e0a7c0ec805d012e189c5a685f1225a0794048809500de280c5478254818f007c14f82ab00ba416c0ec80970c4e17c44f981a1225a01240f2809b88da026c1a040bd815a2d6a03dc0490c8e007c0ec80970bfa1ab4155912d00ba416c40b86670be227cc28a81e5232a0ccc28f831b1e96028c03d805d003e02a44028bfb191a1e7c0228c851d6602b486c407b80ba007c054807b1822335c88a804512a63acc05689b280f7087c4c5807b0b26288a051c3770015026e29882550f5e11e204cc80700b9025e02e82ab133d01260f08048812b079404d89468093017402490ff01460a0c1108097003e02f404a901903ca3ffc0774097803e02f404b912d0132406487f81e51f861d6434089150c260952024c04900160ed404d4049803e079480c8049128e002c1cf81e512a9012600f81a10132061c02e825703ca43fc051822b045a23844b080c71ffe0c540248030818f017487f801f050608b4115912d04ae07947e1804f0d02184c55d40a3850a017204dc09b00ba07840d1800b074624f204dc9450772002a03dc00b03ca0bea02fc3b9137d01760f2800b03c201741da80c7076625da02ec07b00ba026c00f912d0342076402f80c70016079407d887f0a15017e063800b15d202042d88aa9087a0e4c2f8805f017e028c4b29201002a1a0c345847b1495026e04d805d055203ee063800b0976080205fc01f10fd026e03d80bf013503a645e895912de249a05fc0c7001616c405f84c501d2151402f8a2281d307640fc40bf8016079418683b904be238202ec07b017e0aac02e409b818e002c0f281f080bb2ba415780fb00fa10c435680c70016079456f80810b6207241dc85f121f203a404d83070146125c4b482e3066a0cec28684431f6e46ec2fa86fd00ba281207dc6ad010203c62f880a10c5102fe15582af018e002c0f2816d0772167203dc1e5018e251c005801f00f621fc73b407b80f607942a8407b817e03c400f81d9001602a41fc820b11aa3c6c03d837722f502fe078801f225a02fc15583f880df2544050806e817f02fc0f4805b12ba0fe2078c01f225a07fc48b8a47017e25740f482a90556016a077c19f15e9034625f88d6818f031c0c3801f03b2068418a40c7818e0794470800b0746007c80c88d6818f031c0c386b50322031c00f80bd21fe07945b187f71c7d031e0f2801f018e002c804917b0db20794063900903c2079400f8165014209843648101062e03443ad8b2281d3007c8968252818f007c0f2818701da154418d8fc30d02078430e80c7203202f489680971576245453982610a3e009a063c18701da007c0f081d9018e09848bd87930015039647089cf1096260c3d889c2818b028414a40c3992a0ddc6ac40c198160ddc63d40b7823620ba056c22114fa1482052c6951905022e0a0857880ff0994572407b9802327c8a58cc080db0ee446f40658a2a28c2030c7d3080e107202fc01f23ee2c1202dc0ef1175015e02b810d055200bc0f281e3055e151c82885d70fc62ba40ed8eaf221a247c06383e1041d015e19f810c80870394000402f9fca043419f8b390d723afc086802f03ca0b948ce8e3f06a213c488881ed08c614d42a38f2900671e74364402f94320ce427581591d15001602f88c08007076c23680f08003016c003880100b6001c05089eb003a015c0008e5918d6352c001831b0a8e001403040038002396402d8007014227ac00e8d4b00ae31ac01481db03ca0bcc0068f631b0a010c0018005109e40bc1f8400380b6001c00e80a1000242040158e5906d638f42c88029000617f429d80c50a3e015c000871d0b1e04140b182a2800702840008e5b1cb200ac02d800713d6426437c8029005e160402580c911c638c429182dd1b4215642da82c28003015c000848103ca160401580a100b600bc4f58029000e00740c98d4d1832201437c87010e1a1b6c1b58d3f05ee3ffc6a38d4905c20f942ca84171a1e078c2ac807f212a3fbc27b82c30c96000c4f0856b0e2636dc39485251105000e426835b0115000602b803318da00ac0508e5d13d6016c10f87650052001c3808fff0dce39541ff800301120002019c02b06fa00a47ff836b014200cc6d18d9b1b3e0bdc3468d9c80671454015837d000e00cc0c986f90e1a3fbc14380650b22163c0f180291ffe001c05080df09020aa475f80a5138a1b145a5821f003629c4371863a80cb00ac1be800703ca2b32030c0df0056) (q (ReplayFast.packedGroup 6 0x12ac08883e3100e20142de893a822305dc5808065117224b4143893681d724042a3808f00fa114c35a80a101d60f8c7e585f1075503ae2a38611144a11bc1008006811f04e44ef81c311c22614047856702ea03842c6811101d62792144c07d192d0a1e04482728167127c04480b306d10a0625e90d30cf21daa13ec3a5000109ce047894883f307e400042678556099c18d8ffd055e01f405083b7005606ac138c089117d099e3138267055e3ffc1db802905da097c45f426781421ab431485f112e619a418d82af00fa05dc2408ffd076e099c45f87eb04b20832133c0a10355097e044802a84b728842ec42518082001a127c66723d9038e0ba80e2849705ec4954245800205ca11ec68f0925011e0ab804683e3299c641418f831e07c211dc42f0fd108de3fd903a8447095c554421b87621982108c2d50525077e1de80fe835f22841e181a883370634111416185a604f40b6415d8d421612059c14d0165048e3358f1681f70e8c08340cd8e6a132203ac8011e8d009e18d919d0666009a019c0330a8e078c14282ab0a86048c2b9801900ea2ce409284eb02ae056490280cd068e228a066c391043501d603a80330a8e078c3a2828480eb048c2a3803303c60a0c8c882850002012c74587f912ce05840ac816709d213ac10d834b221a05741318485019900ce0f1812300662ce42a185470ae601d4886888b0c6a0c1452482610d46259c10d834b0dee0db203ac12300662ce42a3800101f63aba019c1230a8e0004019804b1d16259c0f1815905ee13ac45580fb134100ce2b980190a8e048c2a1819b0672259c0508591005e06bc03a8033115608443384033a21a297c0198eae83370d1c012412380d2286207dc979077606da066c12319e501d62a38e970ae6006401c87c700e901a606680690676113435c858f0d4603d671f9031071d0336034833b0c4e115c20c85a903362ca41c740698c4e1d7c19d80f5000201a404fc0fb11ba0ddc62c40698b1e189c3f880f500720cec01f81151436082c19a85430a7a0c6c0008abd0d72088404f8e3f0e6a077c018806903720e9446b4039819a0e3c01c81db209e4674012816b0b8503ee46e83711d9d02fe1db83b5017d039607d8987138e05d414d82a1055627644ee813513e9002e00580e4837f002c0df411b8016046a016c00b005908c6005876c813f1c7404f422f8016240a05cc71d0171089e005888e8447002c245417f801605fa10ec00b2111086e38e894e84331c7415642138016092a108c71d0a1d082638e89ca840f002c553420180161bea0ffc00b13a907f6005821c82ef002c0bb41f98016173a08fc71d023d07de005862083eb002c45641f380160cc206bc00b01ad07c638e85c083d7002c44341e7801622620f2c00b1101078638e890883b3002c42f41d3801610ca053c00b014d072e38e83248387002c43a41c18e3a11fa05bc00b016d03de00580f6836f002c26a41b58e3a2d620d8c00b10c106be00587e2835b002c1f441a9801621ea0d3c00b14d1068e38e855283431c74286419b8e3a13620cac71d09850636005912483171c7424141878016421a0c1c00b1121060638e82c682e7002c0f3416d8016062a0b4c00b105d058e005883682b7002c42b415380161eea0a3c00b10c50506005885c827f002c434413b8016208a09cc00b109904ce0058826825f002c41e410d8016216a084c00b1059041e005886e820b002c41d4101801621f207fc00b10d903ee005884e81f3002c41540ef8016226a06ec00b1569031e0058876817f002c43340bd8016207a05dc00b110902b600588588153002c41040a5801620d2051c00b1061026e00588388133002c43540978016210a04ac00b108101ee005881c80e7002c41f406f8016211a036c00b11610196005882880bf002c438405d801621e2024c00b108901160058848803f002c419401390e6002e022801303020174005801f05520eb4024899e808b011487f80130016079405f850a8093017431388a6808b004c096805c80270764024805d0026078477081e511c2011412b800b00be15a41dc89e701ba45d2009c01300ba07942ba806e8027007c0f0806500ba201c03982210456004c2fe827503b23c6c036807b181633144a9407b803e002c03d8377014901ee005801f01820ddc1ff8c2080db007c739800b00da0ddc51583c1190501b64a98bfb01f22ffa009c01f002601b40f0806500ba01cc115822104160124770831b100e011489682570506025428f8341009e07648fb87591576177c7c4801f00f63162039c06d00260784039806e80cb01b4009806f00ca01ce00f805d03b2201c13d895b225a147c04a91b50a7e188c02281a10092002c0f282b10c7a2a7c53c84c903fa120c0838f03097626c41f54065803e004c037851f012a017413a820b100e01b418d80a903b23c6c04b809900e6028c03240738636007c05480a312a61444039409980ba08ac00583770372321204bc05d003e004c037851f012a09d40d0806d03b23c6c29f822114f2256c89691b50092363404c809700923b8402e8807008a002c47d88f511d622d447484d10de502660f28b60812f012402e82570ad2123c17c409580ba007c89681e5050a0a0c11083ae80f7017412b800b003e07944b58963087607d489a911f05761e1434f80ba80df) (ReplayFast.packedGroup 6 0x4341de816882db0aac08c845302da05c4013c4db021a01f40138267076a06a43e94027821a01f41ec8027020105c60b682ab023201f40508131089e05aa0b6c4531ff905ae1c78e3f09be038407a86d30a0e15ba070c913070e00a41bb87ec80670174019816d14ba03844ce816b0f6228e2070c03301c205b452e8a5702fe1bc43b48779149a0a743e88a3882db038452b82af133a0a7c01986a700ba1e2c51c40e182da26740b58a39006601743d88a5d055605ac51c803300ba05b44ce87b114ba12ac0448901149a1294070828882db00cc08c814f14ba12b452684a30552175c86f8e6e82d700cc02e83bd053a097c4ce4163a12a0a840b1411f823e0a5a0b2c34b054e12da022c045074a00ea02cc059040903be077810d149e2cdc5464163838a00920adc1150c4e083a036cfb700490006000806c817f000405f4153800206ba09ac001128d002e000800a806b000401a412f800206fa016c001005904b60008aac824b0004113410d80022582028c00100a103c600088e081cb000410e40d18002106a066c001158903260008a98818f000410940ad8002081a055c0010401029e000859e8133000421340978002079a04ac00103c9024e00081d8812300044a8408580020242041c0010a1501ce00081b080df00040b240698002067a033c00100cd017e00090ba80af000479b40538002152a026c0010aa101260008162808f000447b40458002290a021c00112f900ee00080c680730004486403380022962018c001145900be0008936804f0ef43e94025800205ca001cc77015e33c2000c0250a8600bc000806909d60554001853d004e2ce42c785910a8e3bc4141804b1f5e17440e08285024a139a017c02f004a151c013833b00062e1a017c001004a151c013833b06663ebc3f84027800638fa000c1e3004a00cc000800315da03442a380258002000c7fe87628007000c01982c1004e009405587f90005009e0f1800104ae000c01982c10ae6009c0ed89ab00720a14105812d044200bc29580c9013e00c40dc80e5076e02f201cc6b9000615cc01984c90a76184431385410aba3a84104815702b200540e58a26804f000c0ed89ab0b2200e415482ab0976009a01cc0030ae600cc142827b034a14ec30886270a820684104800f002a006c7f481e0804f000c01981db1356164400088070ae60884115802712d20f3c01781950c4e16ac1f581f6805f05bc57d8abb162646f2013c6110a5603241c74003809a000c12b81e3055205dc013831b005e00ec01c85430a8e14f42c88735000201a42d484e30bbe06b43a790ab030500ee0138003009a076c15481e30a8e26bc0b780470156232486b808502da020c053403980720d0c026800303c60aa414d82ab02ee076c13e8043007601242f085e900de09d4039404380be17842f4805d04ea026201dc6790ce619b412b81a70e521cac3918779007602b40ad810d02a6179c2f2810f051e12a432a87a30e1e411201dc7290126028c0828133021e0ada01cc04d0006078c154829b0556076c12b827d007202a4082813300ca0aec2b6869f217a18bc5484039825e02540228097057615b4317869f1522069a017c4f1004e000c2a385a903b6177c02681e3055205dc155829b04ae00bc45e892d0212256409a8926805f00041d280a900020e94032856d00020e940d387290136041409986a51105009e00081db000601341108027131e09d411581e3007608b47fe91cb20760d4c00a801b1ec61c5c22c83bf16d607fa013c00302de14ec001858f0a820332001c003004e0a42012cffd0049009e2a3802f004a009c0f181fa805f00bc7f281e303f24672001c9d1009a00e42a180430676000a021c0390a86076c50940398072076c0788f632396266201cc04301423ff402680390466014c26f838e80a71ae47c084f108d616a412487d4809b013402b82c11ffa0094050858f03b6015c02181e30d72014c5a28f630262005c15882bf1591015e026854704ba015c7f2919c80af01342a3825d02e1014e026805302d6015c0b8d19d004f150c19d802680a7010c35c818502d606448ce404d83c60a1413d86b30be225a41a9879103c60a14359827b0be225a41a9801b144a01342c786850c6e3af414984f100a60ac2041c08302e101360f181db0996084402689688423076c1a980151ec507ee00080d1836e0e9406841f988fa07e2013c0271d5d000e05081db004a14bc78d83570b52000c124803904650696142827b0a82122487e82c88343125475240f18d66076c0788f1a804305b401040eb814203aa0c5c21f152d04e6112807c8117022c15282a7022e022c09c81e303c904e61798011000215448ca826f0be22694150821081170a8404581e30272059c26b85508273062404581e3053215444d280910349022e0f181890542022c12380910a5e42fc02a81708117078c0eb808b0aa1048e15282a100f9044634c81110cf219d43ca860282231a642c587830f021e5c3bc812281770ef42dd80ba80db02fc1da83b70b7601b2075c1a12375023e8d984530a8e023c07584b90142068408884c90afa05ca088c3e3152a3f2a075c6b508a6023c75081570a7e151425581a3056203ac1f18081044617c476185f881d7151430884c904f6062c2be81fb14260952047c54700fa420c480808f01d6))) (q (q (ReplayFast.packedGroup 6 0x122007c0490056041400f80a9002e01ec007800b054200d2007c01700f600ac082802d014a012400f80a9017a003c01ac0650ac23db2007c0490006026c0af85b904d21e0c007879709021694303402d8056041400b807b005a00d414c8132806b1bb4018c2a1001500b600b807b09420192015c2a70092000405283b9002e01ec32c806480470a6c099401f8046041400f801700f6000406b80a5093e01240a487610ee5008e0168023014a05a400b807b095201242b086470062026c2db8e5d0bae0a840154031802e05a4024800300ca05dc565402d809200b41da80f8805b008c052801700f601240558561095215f400c81d700ca05dc0158f7f0d6a18ac12d402b802e05dc032807b009206dc20f89e2804701241dc801700f6128400fc1d700c9005e00f8017054a0abc082803100c9007e1578105054a00b400bc02b0046000c00082a90bae05a40058105013616e400b80490d361584251864f1cde12b400f8077021201e4051811b029500ae011800300020aa42eb800b020a026c2dc804901f215841da8e5c804705a400081050552002c0328017053a008c2de802b003e12345358257031a26b4118402b895a000408282a90016008c2de89a30055005e00081050c5e005a018c03502d100ae02486470bae12b454240238092158401185bd0552002a011c0a3004600c435a829d026618bc024869b0ca21eac3d487270efa044c00f8a7b08a600ac7de810880470a74099862f00921a6c04d85b70ca21e9c3cb81b7004500d602480a509323d1c3188083012a46e40e9403180920ed444f80f8805b01240548569014a07cc30c402b894601242b0802b0eaa1e9c32b402b814603e421a82ed094601242b0840908160f2406f801f00561d1c3d48656805703e417684a300ca01241da856107020d0c0a2807b1eda0af40544017853a04ca008c0e30dc22d3a007c5b90221002e0058011054a2402005c017000200444808003120e002c00b80010022240400185d7121e003c0154011802e000448880110071008e2f084370c090046008813b07a222da008c023027605ec00b8001113e243c068802b0072438c008826b119900ae00b80011221008e01c8011002e000411782c1025a31b200bc017028e008c012801709b5008e01180170056264c15789748057127c48540238072242c0eb8022804f02844b94017802e2404013803900223d1c48540239ede240200bc023002e0a940eb8990804f125c48540239216125c09d803912161a9c0088f831df9005e011890b00721cb4013890b093605e401c801123b21da42f1812b002e0502013c90b09360a64485803900223d1c480402391ce008c0eb8901121605e401c8011093647643b987331ede24047b0813e80470a9c48581790072004424d91d90ee61ccc7648900801701f4005401783523cba008c3bd0275003e03e85fd078e003c0eb8257059615a42b085fd21be057445b8783094e1e5c3358718801f01f42fe83c70352437c32386a1116e129c0ba81290532075c47f82cb0c5e032c0878569011a1e8401181510bbe03f447e400b819a0f1c01840038b32136c7788123010a045400787870006062435e80c50002009c23b83db1e3e0f5c51985c502b608cc0088017095a015408f80350015009e00782c1022a000c22d8c23131a0a84117400f83121af40c8400d82ce0154129400384f2416c13b80d908a6022a000c00123da199c00082ab1de200340018825123a000400682ab1de2000c412810d023201f48f6848103da003c01380db0056025c1de83b500f20402015ca2f0056276c0a3402780fa3a9413f819b077a26d2007c825021a05dc0b48931117e0ef41064003801a000401386b11d42055c155811900fa07b4028802d0d1e012c215800f00e21afc05b80031712351a001c3bd0086000a007c07d06c2275c060800f015e06a2025ca89009610b2016c001004e1ac40f6802d0a3e1bda016c00d0556000408c807d1de200b47528e8704fe040a016c0010556046403e800d23da3bc4016810304fe01cc35f80b713e609045178a7f077a010a039c0011de20034155827f004e1ac47508159023201f48f680730fbe09044f9407380fa0d8405f807301260ccc1cd402d931a00b435f8360801b0aac000811900fa07b477886b1013a003414a862915aa15542f880810205003e0618360801b009c12b809d023200048f6865f0d623a840ab82ab00fa3bc40bb81ed00a23ff419986c10992184404791b5001a003c2b291671512292c0e380710176123c543871e817701f406680f1183606e4682409d80020aac77881190d6207b47508159004e02740bb91ed0cbe095c08682eb1ffa0ccc36084c90c22003c2b28a4b072e025c01580070e3e070a04ec6291ffa147c19986c10bd617c40da800f04b20d4406940278d620004155811923da07b47788051017601f40988027104a0a148ce402780fa04c471f865f004e0d040e4919d004a132413d838d013904c620e826d111206ac1fd83ff024f0ddc64540bb849e00067ff8000808716ec021400182a60004155811900fa05c40b68127026205ac20e844d026a02ec04941539ffe049c7ff82ab023201f40b8806180c200a2000c17102da0aac08c831b05da00047fe8028800301f40008153022a20120b8c11902e200ac138816882e3) (ReplayFast.packedGroup 6 0x600f800111be000c46a800f0086238a007c00311aa004c00088df001e03c413388e51ee622cc00c89e88007004c078800f0002237c1e28ec51e8e120401080eb0f8100060008011000600860108012803f075c00f4021801e05ec47280f1019220041de8abe802303c400088e50d36003c0108011003e004c389872f0efa1d2a010c1d711c603c400088e50d36003c00987130e561de4010829b0552234445980cb11b1008600780f10002239434d80130e261cac3bc88e3001616e406488010cad007e15380f10042237c00f80110ad218644724021801e000400880f111ca12c415288b28023232c01282a711f600940088047000600cc47a401191f2003c0128047002223d407982a711f50046010803b001e23b402383bd0d42009400088fb0ac2161c3c18797002223bc03c8ef111e610c42f086010b6e23c2008c047001e0ef40128011054a22d2010c02111ea17f43e48047001e0f1400f8025050209a40184021808e008400580270b7200042fe85d70ac207c2013c00111f500861508024803f05f40074019887e00b200bc00d003a050c152802e801b007429f80a100a2006400b80ad027a050c4c482a505520a74009800b00962b5400f8681205600842ec81d5122a020c00681dd07ed008609b813d015a02840e684210f36042c2b8803d0a6e0994836401f80962b54005801d10a21ef4178837b09e9005e00c801f00960a8400f84530032012c30785c702c2114429f8545003a00940158021039e074400b8a0d07e9008600e86d70346285200fc01f00a2028456a80270032151400e803f004a0a8435b80b90ea2157c01087a5122900fe00e801f014200fc3a886ad022d00fe028801d0682007c0508ad5004e14fc4e98921156212ec00e838e80430d2c50a401f80a2009c0508545003a000c35a80d9018a009410c8341124215ea00cc055014217f400e8019066a114c22882ab0416007c15082a907b6009409084bb06f23edc0f580868033015402880a1003a0aac00f82a1055200fc00c80c5022d006600e8051068200940508ad50a7e3bac4e9870903aa248400c80d900410156050800b003a00d64c6919c803b147c02a805300de01947fe833b06663f9417580a1003a002c01a805700b20a6402e801f04761ef429b85ed015e0c2c06e40599ffa0ccc19d806500aa028400e805705d6002c01a8013004a01fc7db812f1d5d015e175800b006a3bc4031401d8142147c02a805700d201947fe833b06660a6c15082a90556004c0128fb7031e098400e823303d23fe400780e902062cdc086401d85d602ac00e405580ca3ff419d83330a3e028404c805505360a84012805901da3f2c0ac81d5047a403c00f4059804a3edc00982eb0106001c036405580ca3ff419d851f014202641998fe505d6002c01a80550106019c7db8019072a00940568f6301720a6416a865b02ca45ec374837309e901560328ffd0676009c0008ef101da227c02a802500ca3ff419d851f0142026407686b501b205642d3805903a901b603a88de80cb147c0388057059e019412280530a5601b40b3881280e30b3c7fe801305d6019400380f10d520ccc1228fb70c2214fc12b851f16421cbc3be858b0b0e15942b381810ac227ea032c2cf00c901b602b82e903a901967fe833300c700947db80aa80b7007c0f482a90536016a02ec52b159e067202ac1551401012e7a58fff071d01264e4879a808b0c6c0264043802611140728ec48077018c007403983e2087c6104035803a2d2a00dc3351f6e114c218800103ae006c36480ef002607d4364810d2272035407b85631515006e19a8fb708a601a4037833b022a113471f834f06a6006c78f838f095a4424070402f850a2ba41b6402d821a061c26782af1dca12747b78013805e00b449d8013006703cc007402d801e0abc009802f11720f1435380b280570cd40364013926a00ac009892b11a6018c032402b802600ac016803305d6000401c80ff1296092c2b080350b0e266c3c486df0e4e0b0451d80b1016a128c1b2814d0cde28f42568616807300cc1768013005600b40008051014e31b201ac02d0ac21152019c02b0026234c003802d876a077a015c10d002604d401d88d3076e0bb40034013800200b40098079005e24ec498856100560ef4007402b848a395419a8fb6802700bc000893b005600cc2b085870f1200d4083861f002500d6015893300660004015802d006a15842c387810ef2086c316849113f216dc51f403594ba053c52a805d148a1a6c2c4403380720112016c02b113e000425c91b2805700b40158079006a010c0194035806a00ba021c00f005e22e40558011125900e61de80fa805b00bc01680358d6a00ac0bb8001001e24ec45c80890f6200941398923125a190c2be85d900322882016c02d000200cc498802f1276158403787c51cda16dc3f5402d88a600ac226802500de01a419d8115066a03d471f8fb706a6442407086c9018d00ae0c284ad131200cc25685fd005600b40a2900f06d900b61548ae8805712b408e818504c60a12011c98d031637fa00fc233041e002a00bc22b06a9003e024800f0046005c03d802b020a007c00580490d3605a40d4807d078e000c0328f610ac21cac3bc8388803f0a8400f40238772029200fc0230056041400b807b00ca3d8439587790f1e)) (q (ReplayFast.packedGroup 5 0x82001c00f00160004167822b045a009400e800300be0cd400d831b1f6e020c00380611f11000e007800b04560144739822d003a286c0cb86f90e1a0b3c01281c50002095c02780030bb200147c48009024a34f2002c051005606e400640038022188c308800f001609d42fe822b003a095c000822d009e0b3c012801300a239cc1548005033214bc0e781b3000600540048f8903fa1fd42a283c104122992008c00f001608ac00e8257000208b402780511ce6286c0cb86f90e2a0aa41678013034e1cac3bc8005008a3e240b78235000e1fd420e838b0e7a1ed40f781271539003e1058001000a0b3c012800f00963a5c13d86110c46005c0a180491f8a090c0084017a09a003a008c5d900a2020c1289178801f201c00280110f9e201410a8556801b014434e8d7d212a3282004c03b0001001600e8005044a002482d8009059e009400280cf08ea089411f800d0f360a140e884c8801b04e40024009800a089402580cf00120b5414c822920861b1427e80988013001411280091d062ae428184fd001e0034029400f809608da004c005044a002400b807c8013009400282250096003c0e682470011003e01280a1009a2b54126400581420064002822100160b3c013831b004a00a400f800f0372080c0114029800a0b3c11087da804f001400c82210016000400f81b9004608e404840239416087c654837d1b21007e028803906fa26ea00cc00500020b3c110800b003206e401282031afe087c680401980a2305410f8c5a800b009c00c831b000a007c028845d1f121c04014873903760db401686fd08b5007e4c68023152e087c00f400f801e1cea002c51b0636014401b81930e761c0439c802d042e0012016c3630a2e2992014c61714121bf46114027805a002c0008a1b10121be43868026804300a4010402d931a062c4974019806a006200fc37d198500660058019143600041508809004a1be438081c50e1a1ce400f802d037600ec2808b56805b0144010401f80a200ac01d801e8057300c62c9095185d008604f8ece803f0a84155805a8033007c0058a1b10121be4380870d0e72009c01480510c2e00640108b56805306ec8ce4027804e06ec6598dd702c63652013c051180631640b18c2e803f007c01387c300320e3a013c38f004e322c69b83770051009e00f8a1b00a200a400c841d00d6027a00fc38f003e0086010836f008100860288e3f00420cac719874901cd008604f8c6c803f0e3c014801f19160ddc69b401f8052007c50d8019076e16b200fc02900a2027a002c00506e2244a00cce3f0dfa0382008c21f1365003e33d837d1111000e0de870b034d) (ReplayFast.packedGroup 0 0x400e800300a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24352 : (runProg 6 (evenMask 217) (s24352,get4 s24352 0) p24352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4442 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1282,(R (R Z5297 u84 84) u106 106),Z1282,Z1282⟩,⟨Z2153,(R Z6719 u70 70),Z2153,Z2153⟩,⟨(R Z3092 u52 52),(R Z7734 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z211 1),Z4864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5785,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2348,Z6880,Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z4968 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z6030 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z7058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨(R u79 Z786 79),(R Z5058 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1945 38),Z6460,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2859,(R Z7377 u104 104),Z2859,Z2859⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4736 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1315 94),Z5562,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2229,(R Z6746 u118 118),Z2229,Z2229⟩,⟨(R u116 Z3114 116),Z7759,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4892,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5836,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2364,(R Z6922 u70 70),Z2364,Z2364⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z4990 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R Z6078 u70 70),Z1822,Z1822⟩,⟨(R u113 Z2575 113),Z7112,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3585⟩,⟨⟨Z936,(R Z5165 u106 106),Z936,Z936⟩,⟨(R u38 Z2032 38),Z6551,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2943 113),(R (R Z7470 u85 85) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4756,Z88,Z88⟩,⟨Z1371,Z5728,Z1371,Z1371⟩,⟨Z2254,Z6819,Z2254,Z2254⟩,⟨(R u127 Z3165 127),(R Z7802 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4915 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5862,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6980 u70 70) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R u94 Z713 94),(R (R Z5015 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1866 u104 104),Z6124,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2684 116),Z7147,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3649⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z5222 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2048,Z6628,Z2048,Z2048⟩,⟨Z2988,(R Z7614 u104 104),Z2988,Z2988⟩,Z4006⟩⟩,⟨⟨⟨Z147,Z4818,Z147,Z147⟩,⟨Z1401,Z5762,Z1401,Z1401⟩,⟨Z2319,Z6852,Z2319,Z2319⟩,⟨Z3215,(R Z7835 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z478,(R (R (R Z4934 u12 12) u76 76) u84 84),Z478,Z478⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2496,(R (R Z7014 u70 70) u118 118),Z2496,Z2496⟩,Z3399⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),Z6244,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R Z7297 u85 85),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3735⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5261 u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2137,(R Z6666 u118 118),Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R Z7660 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4103 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4526 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1287,(R Z5312 u84 84),Z1287,Z1287⟩,⟨Z2157,(R Z6725 u70 70),Z2157,Z2157⟩,⟨(R Z3096 u52 52),Z7744,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u38 Z262 38),Z4877,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1464,(R Z5820 u106 106),Z1464,Z1464⟩,⟨Z2352,(R Z6889 u70 70),Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4973 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1798,(R Z6050 u70 70),Z1798,Z1798⟩,⟨(R u113 Z2536 113),Z7064,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨(R u79 Z794 79),(R (R Z5066 u84 84) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,Z6474,Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R Z7382 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3831⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4740 u12 12) u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1324,Z5581,Z1324,Z1324⟩,⟨Z2237,Z6774,Z2237,Z2237⟩,⟨Z3120,Z7765,Z3120,Z3120⟩⟩,⟨⟨Z353,Z4896,Z353,Z353⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5840 u106 106),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u38 Z2368 38),(R Z6931 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3273 63)⟩,⟨⟨Z669,(R (R (R Z4995 u12 12) u76 76) u106 106),Z669,Z669⟩,⟨Z1829,(R Z6084 u70 70),Z1829,Z1829⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7117,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3614⟩,⟨⟨(R Z941 u17 17),(R Z5174 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2036,(R Z6563 u118 118),Z2036,Z2036⟩,⟨(R u113 Z2953 113),Z7573,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R Z5732 u106 106),Z1382,Z1382⟩,⟨(R Z2265 u12 12),(R Z6827 u118 118),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3182,(R Z7817 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4920 u12 12) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5867,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6995 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R u15 Z730 15),(R (R Z5019 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u116 Z2694 116),(R Z7153 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3680⟩,⟨⟨Z1142,(R (R Z5228 u84 84) u106 106),Z1142,Z1142⟩,⟨Z2084,(R Z6634 u104 104),Z2084,Z2084⟩,⟨Z2992,(R Z7625 u118 118),Z2992,Z2992⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4825,Z164,Z164⟩,⟨Z1409,Z5767,Z1409,Z1409⟩,⟨Z2329,(R Z6864 u104 104),Z2329,Z2329⟩,⟨(R Z3224 u118 118),(R Z7844 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4954 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2504 u104 104),(R (R Z7018 u70 70) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3420⟩,⟨⟨(R u79 Z752 79),(R (R Z5043 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),(R Z6286 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2815 63),(R Z7330 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩,⟨⟨Z1235,(R Z5266 u84 84),Z1235,Z1235⟩,⟨Z2141,Z6675,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z7669 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4118 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4654 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,Z5469,Z1292,Z1292⟩,⟨Z2209,(R Z6730 u70 70),Z2209,Z2209⟩,⟨(R u116 Z3106 116),(R Z7749 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z317 15),Z4881,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1479 94),Z5825,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u38 Z2356 38),(R (R Z6894 u70 70) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4978 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,(R Z6063 u70 70),Z1812,Z1812⟩,⟨(R u49 Z2546 49),Z7095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z5088,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2019,Z6535,Z2019,Z2019⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7397 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4745 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1333 94),(R Z5601 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2242,(R (R Z6786 u85 85) u104 104),Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R Z7778 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4901,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1549 94),(R Z5847 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2390,(R Z6970 u70 70),Z2390,Z2390⟩,(R u127 Z3293 127)⟩,⟨⟨Z693,(R (R Z5006 u12 12) u76 76),Z693,Z693⟩,⟨Z1846,(R (R Z6094 u70 70) u118 118),Z1846,Z1846⟩,⟨(R u113 Z2632 113),Z7131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R Z966 u84 84),Z5180,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2040,(R Z6576 u104 104),Z2040,Z2040⟩,⟨Z2961,(R Z7595 u118 118),Z2961,Z2961⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4776 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,Z5739,Z1390,Z1390⟩,⟨Z2276,(R Z6841 u104 104),Z2276,Z2276⟩,⟨(R Z3199 u30 30),(R Z7822 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1645 94),Z5903,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2465,(R Z7000 u70 70),Z2465,Z2465⟩,Z3352⟩,⟨⟨(R u15 Z735 15),(R (R Z5031 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z6147,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R Z2698 u84 84) 116),Z7158,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,Z3703⟩,⟨⟨(R u88 Z1165 88),(R Z5236 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,(R Z6640 u104 104),Z2108,Z2108⟩,⟨Z3006,Z7646,Z3006,Z3006⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,Z4853,Z180,Z180⟩,⟨(R Z1417 u12 12),(R Z5771 u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2339,Z6869,Z2339,Z2339⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4959 u12 12) u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5996,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2515 49),(R Z7026 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),(R (R Z5047 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1937 38),Z6410,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2837 127),Z7338,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩,⟨⟨(R Z1259 u17 17),(R Z5273 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2145,Z6688,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z7674,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1302 18),(R Z5535 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2218,(R Z6741 u104 104),Z2218,Z2218⟩,⟨Z3110,Z7754,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z334 79),(R Z4886 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5831,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2360,(R (R Z6899 u70 70) u118 118),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R Z6071 u70 70),Z1817,Z1817⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7102,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3561⟩,⟨⟨Z917,(R Z5120 u106 106),Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z6544 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z7446 u85 85) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,Z5661,Z1356,Z1356⟩,⟨Z2247,Z6808,Z2247,Z2247⟩,⟨(R u127 Z3154 127),(R Z7796 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4910 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5857,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6975 u70 70) u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z704,(R (R Z5010 u12 12) u76 76),Z704,Z704⟩,⟨(R u116 Z1854 116),(R Z6099 u70 70),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2636 113),Z7136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R u18 Z973 18),(R Z5212 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z2044 38),(R Z6603 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2978,(R Z7605 u104 104),Z2978,Z2978⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4807,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,Z5750,Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6846 u118 118),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3203 u30 30),(R (R Z7828 u104 104) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1650 88),Z5935,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2478,(R (R Z7009 u70 70) u104 104),Z2478,Z2478⟩,Z3375⟩,⟨⟨(R u79 Z744 79),(R (R Z5035 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1925 38),Z6155,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),(R Z7165 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3725⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5248 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6651 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3015 u106 106),Z7651,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4857,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1433,Z5781,Z1433,Z1433⟩,⟨Z2343,Z6874,Z2343,Z2343⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z510 u106 106),(R (R Z4964 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1765,Z6011,Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u15 Z762 15),(R (R Z5052 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1941 38),Z6432,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2849 127),Z7356,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨Z1265,(R Z5289 u84 84),Z1265,Z1265⟩,⟨Z2149,(R Z6712 u118 118),Z2149,Z2149⟩,⟨(R u127 Z3062 127),Z7681,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1283,(R Z5299 u84 84),Z1283,Z1283⟩,⟨Z2154,(R Z6721 u70 70),Z2154,Z2154⟩,⟨(R Z3093 u52 52),Z7735,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z233 65),Z4865,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5817 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2349,(R Z6883 u118 118),Z2349,Z2349⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4969 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,(R Z6032 u70 70),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R Z7061 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨(R u79 Z787 79),(R Z5059 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨Z2862,(R Z7378 u104 104),Z2862,Z2862⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4737 u12 12) u76 76),Z35,Z35⟩,⟨Z1318,Z5563,Z1318,Z1318⟩,⟨Z2230,Z6747,Z2230,Z2230⟩,⟨(R u116 Z3115 116),(R Z7761 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4893,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1539 94),Z5837,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u38 Z2365 38),(R (R Z6925 u70 70) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4991 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1823,(R Z6080 u70 70),Z1823,Z1823⟩,⟨Z2594,Z7113,Z2594,Z2594⟩,Z3589⟩,⟨⟨Z937,Z5171,Z937,Z937⟩,⟨(R u38 Z2033 38),Z6552,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2946 113),(R (R Z7473 u85 85) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4757,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,Z5729,Z1375,Z1375⟩,⟨Z2256,(R Z6822 u104 104),Z2256,Z2256⟩,⟨(R u127 Z3166 127),(R Z7810 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4916 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5863,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6981 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R u94 Z716 94),(R (R Z5016 u12 12) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u116 Z2685 116),(R Z7150 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3651⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5223 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2049,(R Z6631 u104 104),Z2049,Z2049⟩,⟨Z2989,(R (R Z7616 u104 104) u118 118),Z2989,Z2989⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z160,(R Z4819 u106 106),Z160,Z160⟩,⟨Z1403,Z5764,Z1403,Z1403⟩,⟨Z2326,(R Z6856 u104 104),Z2326,Z2326⟩,⟨(R u94 Z3216 94),Z7836,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4935 u12 12) u76 76) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5968,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2501 u104 104),(R Z7015 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3412⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),Z6248,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2775 u22 22),(R (R Z7300 u85 85) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3739⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5262 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2138,(R Z6667 u118 118),Z2138,Z2138⟩,⟨(R u63 Z3025 63),(R Z7665 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4570,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1288,(R Z5424 u106 106),Z1288,Z1288⟩,⟨Z2162,(R Z6726 u70 70),Z2162,Z2162⟩,⟨(R Z3097 u52 52),(R Z7746 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z268 u22 22),Z4878,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1465,(R Z5821 u106 106),Z1465,Z1465⟩,⟨(R u38 Z2353 38),(R Z6891 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4975 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1799,(R Z6054 u70 70),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z7066 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3510⟩,⟨⟨(R Z810 u76 76),(R Z5069 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2003,Z6476,Z2003,Z2003⟩,⟨(R (R Z2884 u24 24) u52 52),Z7387,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4741 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1326 94),Z5583,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2238,(R Z6777 u118 118),Z2238,Z2238⟩,⟨Z3124,(R Z7768 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z354,Z4897,Z354,Z354⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5841 u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2377,(R Z6959 u70 70),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨Z671,(R (R Z5002 u12 12) u76 76),Z671,Z671⟩,⟨Z1831,(R Z6086 u70 70),Z1831,Z1831⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7128,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3615⟩,⟨⟨Z960,(R Z5175 u106 106),Z960,Z960⟩,⟨Z2037,(R Z6564 u118 118),Z2037,Z2037⟩,⟨(R u113 Z2955 113),Z7574,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩,⟨⟨⟨Z113,(R Z4770 u84 84),Z113,Z113⟩,⟨Z1387,(R Z5735 u106 106),Z1387,Z1387⟩,⟨(R Z2266 u12 12),Z6828,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3188,(R Z7818 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1629 u30 30),Z5869,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6996 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3328⟩,⟨⟨(R u15 Z731 15),(R (R Z5020 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6140,Z1911,Z1911⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7154 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3683⟩,⟨⟨(R Z1154 u24 24),(R Z5231 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R Z6635 u104 104),Z2104,Z2104⟩,⟨Z2995,Z7626,Z2995,Z2995⟩,(R (R (R Z4054 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4827,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1412,(R Z5768 u106 106),Z1412,Z1412⟩,⟨Z2330,(R Z6865 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3232 63),Z7845,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z484,(R (R Z4955 u12 12) u76 76),Z484,Z484⟩,⟨Z1712,Z5991,Z1712,Z1712⟩,⟨(R Z2505 u104 104),(R (R (R Z7020 u70 70) u104 104) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3451⟩,⟨⟨(R u79 Z753 79),(R (R Z5044 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z6292,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2824 63),Z7331,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩,⟨⟨Z1236,(R Z5267 u84 84),Z1236,Z1236⟩,⟨Z2142,(R Z6682 u118 118),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4658 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1296 18),(R Z5490 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2212,Z6732,Z2212,Z2212⟩,⟨Z3107,(R Z7750 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z320 15),(R Z4883 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1480 94),Z5826,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u38 Z2357 38),(R Z6895 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z4979 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1813,(R Z6064 u70 70),Z1813,Z1813⟩,⟨(R u49 Z2547 49),Z7097,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5108 u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2022,Z6536,Z2022,Z2022⟩,⟨Z2912,(R (R Z7416 u85 85) u104 104),Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4746 u12 12) u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1338 u82 82),Z5607,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2243,(R Z6787 u85 85),Z2243,Z2243⟩,⟨(R u127 Z3151 127),(R (R Z7780 u104 104) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4904 u12 12) u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1553,(R Z5849 u106 106),Z1553,Z1553⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6972 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z694 u30 30),(R (R Z5007 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u116 Z1847 116),(R (R Z6095 u70 70) u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2633 113),Z7132,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R Z967 u84 84),Z5183,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2041 38),Z6583,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2965,Z7596,Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4780 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1392,Z5740,Z1392,Z1392⟩,⟨Z2285,Z6842,Z2285,Z2285⟩,⟨(R Z3200 u30 30),(R Z7823 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5907,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2475,(R (R Z7002 u70 70) u104 104),Z2475,Z2475⟩,Z3355⟩,⟨⟨(R u15 Z741 15),(R (R Z5032 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),Z6148,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R Z2699 u84 84) 116),Z7159,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,Z3706⟩,⟨⟨Z1174,(R (R Z5240 u84 84) u106 106),Z1174,Z1174⟩,⟨Z2109,(R (R Z6646 u104 104) u118 118),Z2109,Z2109⟩,⟨Z3009,Z7647,Z3009,Z3009⟩,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4854,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1420 u12 12),Z5775,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2340,Z6870,Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4960 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6004 u104 104),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2518 49),(R Z7027 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨Z758,(R (R Z5049 u12 12) u76 76),Z758,Z758⟩,⟨(R u38 Z1938 38),Z6412,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2840 127),(R Z7341 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩,⟨⟨(R Z1260 u17 17),(R Z5275 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2146,(R Z6695 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R Z7676 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1303 18),Z5539,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2219,Z6742,Z2219,Z2219⟩,⟨(R u116 Z3111 116),Z7755,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4888 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5832,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2361,(R Z6900 u70 70),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z4987 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1818,(R (R Z6074 u70 70) u104 104),Z1818,Z1818⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7105 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3572⟩,⟨⟨Z922,Z5138,Z922,Z922⟩,⟨(R Z2028 u104 104),Z6546,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z7461 u85 85) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4750 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,(R Z5710 u106 106),Z1366,Z1366⟩,⟨Z2248,(R Z6811 u104 104),Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R Z7798 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4911 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5859,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6976 u70 70),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u94 Z707 94),(R (R Z5011 u12 12) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u116 Z1858 116),(R Z6100 u70 70),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2678 116),(R Z7138 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3641⟩,⟨⟨(R u18 Z984 18),(R Z5214 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u38 Z2045 38),(R Z6604 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2981,Z7607,Z2981,Z2981⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4812,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,Z5751,Z1396,Z1396⟩,⟨(R (R Z2294 u76 76) u106 106),Z6847,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3209,(R Z7829 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5947 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2479,(R Z7010 u70 70),Z2479,Z2479⟩,Z3378⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1926 38),(R Z6163 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),Z7166,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5256 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6652 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R Z7653 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R (R Z4094 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4860,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5782,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,(R Z6876 u118 118),Z2344,Z2344⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4965 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1770,Z6012,Z1770,Z1770⟩,⟨(R u113 Z2526 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u15 Z766 15),(R (R Z5053 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1942 38),Z6448,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2850 127),Z7357,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩,⟨⟨Z1268,(R Z5291 u84 84),Z1268,Z1268⟩,⟨Z2150,(R Z6713 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3063 127),(R Z7683 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4251 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1285,(R Z5307 u84 84),Z1285,Z1285⟩,⟨Z2155,(R Z6722 u70 70),Z2155,Z2155⟩,⟨Z3094,Z7736,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z238 65),Z4866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5818 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u38 Z2350 38),(R Z6885 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4971 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,(R Z6038 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2533 113),Z7062,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩,⟨⟨(R u79 Z788 79),(R Z5062 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R Z6468 u104 104),Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7379 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1320 94),(R Z5568 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2235,Z6769,Z2235,Z2235⟩,⟨Z3116,Z7762,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z346 79),Z4894,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5838 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u38 Z2366 38),(R Z6927 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4992 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1825,(R Z6082 u70 70),Z1825,Z1825⟩,⟨(R u49 Z2609 49),Z7114,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3591⟩,⟨⟨(R Z939 u17 17),(R Z5172 u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u38 Z2034 38),Z6555,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2947 113),Z7568,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨Z3175,Z7811,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4917 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6993 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R Z719 u70 70),(R (R Z5017 u12 12) u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1873 38),Z6131,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 Z2687 116),Z7151,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3661⟩,⟨⟨Z1129,(R Z5224 u84 84),Z1129,Z1129⟩,⟨Z2050,(R Z6632 u104 104),Z2050,Z2050⟩,⟨Z2990,(R Z7617 u104 104),Z2990,Z2990⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4822,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1405,Z5765,Z1405,Z1405⟩,⟨Z2327,(R Z6861 u118 118),Z2327,Z2327⟩,⟨(R u94 Z3219 94),Z7839,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4936 u12 12) u76 76) u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2502 u104 104),(R (R Z7016 u70 70) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3417⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),Z6256,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,(R Z7325 u104 104),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5263 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2139,(R Z6668 u118 118),Z2139,Z2139⟩,⟨(R u63 Z3030 63),(R Z7667 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4110 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1290 18),(R Z5436 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2189,(R Z6727 u70 70),Z2189,Z2189⟩,⟨(R u116 Z3099 116),Z7747,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1470 u30 30),(R Z5822 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2354,(R Z6892 u70 70),Z2354,Z2354⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z4976 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,(R Z6056 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2538 113),Z7067,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z6488 u118 118),Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7390 u118 118),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4743 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1327 94),Z5585,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2240,Z6778,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z7776 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,Z4898,Z364,Z364⟩,⟨(R u94 Z1545 94),(R Z5843 u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2378,(R Z6961 u70 70),Z2378,Z2378⟩,(R u127 Z3291 127)⟩,⟨⟨Z682,(R (R Z5004 u12 12) u76 76),Z682,Z682⟩,⟨Z1833,(R Z6087 u70 70),Z1833,Z1833⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7129,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3616⟩,⟨⟨(R Z964 u84 84),(R Z5177 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2038,Z6566,Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R Z7590 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4773 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,(R Z5736 u106 106),Z1388,Z1388⟩,⟨Z2273,Z6839,Z2273,Z2273⟩,⟨Z3194,(R Z7819 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5872,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6997 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3342⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z6143 u104 104),Z1912,Z1912⟩,⟨(R u116 (R Z2696 u84 84) 116),(R (R Z7156 u104 104) u118 118),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3686⟩,⟨⟨(R u88 Z1161 88),(R Z5232 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2105,(R Z6636 u104 104),Z2105,Z2105⟩,⟨Z3002,(R Z7632 u118 118),Z3002,Z3002⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4849,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1415 u12 12),(R Z5769 u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2331,(R (R Z6867 u104 104) u118 118),Z2331,Z2331⟩,⟨(R u63 Z3233 63),(R Z7848 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4956 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u38 Z1723 38),Z5992,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2509 49),(R (R Z7021 u70 70) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z754 79),(R (R Z5045 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1935 38),(R Z6310 u85 85),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2826 63),Z7333,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨(R Z1256 u17 17),(R (R Z5270 u84 84) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2143,(R Z6683 u118 118),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z7672 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4678,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1297 18),(R Z5514 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2214,Z6738,Z2214,Z2214⟩,⟨(R u116 Z3108 116),(R (R Z7752 u104 104) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4884 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,Z5827,Z1492,Z1492⟩,⟨Z2358,(R Z6896 u70 70),Z2358,Z2358⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4980 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R Z6066 u70 70),Z1814,Z1814⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7098,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3553⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5114,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z2024 u104 104),Z6539,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7424 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4747 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R Z5634 u106 106),Z1341,Z1341⟩,⟨Z2244,(R Z6788 u85 85),Z2244,Z2244⟩,⟨(R u127 Z3152 127),(R Z7781 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4906 u12 12) u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5853,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6973 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z695 u30 30),(R (R Z5008 u12 12) u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u116 Z1852 116),(R (R Z6096 u70 70) u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2634 113),Z7133,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z969,(R Z5208 u84 84),Z969,Z969⟩,⟨(R u38 Z2042 38),Z6584,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2966,(R Z7598 u104 104),Z2966,Z2966⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4781 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,Z5745,Z1393,Z1393⟩,⟨(R (R Z2290 u76 76) u106 106),Z6843,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z7825 u104 104) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5915,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2476,(R Z7003 u70 70),Z2476,Z2476⟩,Z3357⟩,⟨⟨(R u79 Z742 79),(R (R Z5033 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z6151,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,Z7162,Z2700,Z2700⟩,Z3710⟩,⟨⟨(R Z1181 u85 85),(R Z5243 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2121,(R (R Z6647 u104 104) u118 118),Z2121,Z2121⟩,⟨(R Z3012 u106 106),Z7648,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4855,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1424,Z5779,Z1424,Z1424⟩,⟨Z2341,(R Z6872 u118 118),Z2341,Z2341⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4962 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),Z6007,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2521 49),(R (R Z7029 u70 70) u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3460⟩,⟨⟨(R u15 Z760 15),(R (R Z5050 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1939 38),Z6428,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2846 127),Z7342,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨Z1262,(R Z5276 u84 84),Z1262,Z1262⟩,⟨Z2147,(R Z6696 u118 118),Z2147,Z2147⟩,⟨(R u127 Z3057 127),Z7677,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4733 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,Z5541,Z1304,Z1304⟩,⟨Z2223,Z6743,Z2223,Z2223⟩,⟨(R u116 Z3112 116),(R Z7757 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4890,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5833,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u38 Z2362 38),(R Z6919 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z4988 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1819,(R (R Z6075 u70 70) u104 104),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7108,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3575⟩,⟨⟨Z924,Z5146,Z924,Z924⟩,⟨Z2029,Z6547,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z7468 u85 85) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,Z5712,Z1369,Z1369⟩,⟨Z2250,(R Z6816 u118 118),Z2250,Z2250⟩,⟨(R u127 Z3163 127),(R Z7799 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4913 u12 12) u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5860,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,(R Z6977 u70 70),Z2401,Z2401⟩,(R u127 Z3300 127)⟩,⟨⟨(R u94 Z709 94),(R (R Z5013 u12 12) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u116 Z1860 116),Z6108,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2679 116),Z7144,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3642⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z5217 u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u38 Z2046 38),Z6608,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2984,(R Z7612 u104 104),Z2984,Z2984⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,Z5752,Z1398,Z1398⟩,⟨Z2295,(R Z6849 u104 104),Z2295,Z2295⟩,⟨(R u94 Z3210 94),(R (R Z7832 u104 104) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z455,(R (R (R Z4932 u12 12) u76 76) u84 84),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2492,(R Z7011 u70 70),Z2492,Z2492⟩,Z3395⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1927 38),(R Z6164 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),Z7169,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3730⟩,⟨⟨(R u88 Z1216 88),(R Z5258 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2134 u106 106),Z6655,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3017 u106 106),Z7655,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4861 u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1442 u84 84),Z5783,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2345,Z6877,Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨Z512,(R (R Z4966 u12 12) u76 76),Z512,Z512⟩,⟨Z1785,(R Z6024 u118 118),Z1785,Z1785⟩,⟨(R u113 Z2527 113),(R Z7053 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R u15 Z767 15),(R (R Z5054 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1943 38),Z6454,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2852 127),(R Z7360 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨Z1273,(R (R Z5294 u84 84) u106 106),Z1273,Z1273⟩,⟨Z2151,(R Z6715 u70 70),Z2151,Z2151⟩,⟨Z3071,Z7684,Z3071,Z3071⟩,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4466,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1286,(R Z5309 u84 84),Z1286,Z1286⟩,⟨Z2156,(R (R Z6724 u70 70) u104 104),Z2156,Z2156⟩,⟨(R Z3095 u52 52),(R Z7741 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z249,(R Z4876 u106 106),Z249,Z249⟩,⟨Z1447,(R Z5819 u106 106),Z1447,Z1447⟩,⟨Z2351,(R Z6888 u70 70),Z2351,Z2351⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1797,(R (R Z6042 u70 70) u85 85),Z1797,Z1797⟩,⟨(R u113 Z2534 113),Z7063,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨(R u79 Z793 79),(R Z5063 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z6472,Z2001,Z2001⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7381 u104 104) u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4739 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1321 94),(R Z5571 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2236,(R Z6772 u104 104),Z2236,Z2236⟩,⟨(R u116 Z3117 116),(R Z7764 u118 118),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z349,Z4895,Z349,Z349⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5839 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2367,(R (R Z6930 u70 70) u118 118),Z2367,Z2367⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z4994 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R Z6083 u70 70),Z1827,Z1827⟩,⟨(R u49 Z2610 49),(R Z7116 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R Z940 u17 17),(R Z5173 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2035,(R Z6562 u118 118),Z2035,Z2035⟩,⟨(R u113 Z2952 113),(R Z7571 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4766,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1381,Z5731,Z1381,Z1381⟩,⟨(R Z2264 u12 12),Z6824,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3177,(R Z7813 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4918 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5866,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6994 u70 70) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u15 Z728 15),(R (R Z5018 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,Z6132,Z1886,Z1886⟩,⟨(R u116 Z2690 116),(R Z7152 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3675⟩,⟨⟨Z1141,(R Z5225 u84 84),Z1141,Z1141⟩,⟨Z2083,(R Z6633 u104 104),Z2083,Z2083⟩,⟨Z2991,Z7623,Z2991,Z2991⟩,Z4034⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4823,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1407,Z5766,Z1407,Z1407⟩,⟨Z2328,(R Z6863 u104 104),Z2328,Z2328⟩,⟨(R u94 Z3222 94),(R Z7842 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4952 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2503,(R (R Z7017 u70 70) u104 104),Z2503,Z2503⟩,Z3418⟩,⟨⟨(R u79 Z751 79),(R (R Z5042 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),(R Z6266 u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2814 63),Z7328,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5264 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2140,Z6672,Z2140,Z2140⟩,⟨(R u63 Z3035 63),(R Z7668 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4650 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1291,Z5454,Z1291,Z1291⟩,⟨Z2191,(R (R Z6729 u70 70) u118 118),Z2191,Z2191⟩,⟨(R u116 Z3105 116),(R Z7748 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1471 u30 30),Z5824,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2355,(R Z6893 u70 70),Z2355,Z2355⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z4977 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R Z6062 u70 70),Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R (R Z7075 u85 85) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,Z6492,Z2016,Z2016⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7391,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3848⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1330,(R Z5591 u106 106),Z1330,Z1330⟩,⟨Z2241,(R Z6783 u85 85),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z7777 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,Z4899,Z366,Z366⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5844 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2384,(R (R Z6964 u70 70) u104 104),Z2384,Z2384⟩,(R u127 Z3292 127)⟩,⟨⟨Z689,(R (R (R Z5005 u12 12) u76 76) u106 106),Z689,Z689⟩,⟨Z1836,(R Z6088 u70 70),Z1836,Z1836⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7130 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3617⟩,⟨⟨(R Z965 u84 84),Z5179,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2039,Z6568,Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z7591,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4774 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1389,(R Z5737 u106 106),Z1389,Z1389⟩,⟨Z2274,Z6840,Z2274,Z2274⟩,⟨Z3198,(R (R Z7821 u104 104) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5879 u70 70),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2454,(R (R Z6999 u70 70) u118 118),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u15 Z734 15),(R (R Z5030 u12 12) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),(R Z6144 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z7157 u104 104),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,Z3697⟩,⟨⟨(R u88 Z1162 88),(R Z5234 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,(R Z6639 u104 104),Z2107,Z2107⟩,⟨Z3004,(R Z7645 u104 104),Z3004,Z3004⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4851,Z174,Z174⟩,⟨Z1416,(R Z5770 u106 106),Z1416,Z1416⟩,⟨Z2338,(R Z6868 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7851 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z502,(R (R Z4958 u12 12) u76 76),Z502,Z502⟩,⟨Z1736,Z5995,Z1736,Z1736⟩,⟨(R u49 Z2511 49),(R Z7022 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨(R u79 Z755 79),(R (R Z5046 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1936 38),Z6404,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2834 127),(R Z7336 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨(R Z1257 u17 17),(R Z5272 u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2144,(R Z6684 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z7673,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1298,(R Z5525 u106 106),Z1298,Z1298⟩,⟨Z2217,Z6740,Z2217,Z2217⟩,⟨Z3109,(R Z7753 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z331 79),(R Z4885 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1499 u85 85),Z5830,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u38 Z2359 38),(R Z6897 u70 70),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4981 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,(R Z6070 u70 70),Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R Z7100 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5116,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2025 u104 104),(R Z6543 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7427 u85 85) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4748 u12 12) u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1343,(R Z5637 u106 106),Z1343,Z1343⟩,⟨Z2245,Z6806,Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R Z7785 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4907 u12 12) u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5855,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),(R Z6974 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u94 Z703 94),(R (R Z5009 u12 12) u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1853,(R Z6098 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R Z7135 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R u18 Z972 18),(R Z5211 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z2043 38),Z6600,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2977,Z7604,Z2977,Z2977⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4801,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,Z5748,Z1394,Z1394⟩,⟨(R (R Z2291 u76 76) u106 106),Z6844,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3202 u30 30),(R Z7826 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1649 88),Z5931,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2477,(R Z7008 u70 70),Z2477,Z2477⟩,Z3359⟩,⟨⟨(R u79 Z743 79),(R (R Z5034 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6152,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z7163,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3719⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5247 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6648 u104 104) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3014 u106 106),(R Z7650 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4856,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1427,Z5780,Z1427,Z1427⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4963 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6008,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7030 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3465⟩,⟨⟨(R u15 Z761 15),(R (R Z5051 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1940 38),Z6431,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2847 127),(R Z7355 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩,⟨⟨Z1264,(R Z5288 u84 84),Z1264,Z1264⟩,⟨Z2148,(R Z6711 u118 118),Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R Z7680 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4211 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1308 18),Z5548,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2224,Z6744,Z2224,Z2224⟩,⟨Z3113,Z7758,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z341 79),Z4891,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5835,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u38 Z2363 38),(R Z6920 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z4989 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,(R (R Z6076 u70 70) u104 104),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7111 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3582⟩,⟨⟨Z934,(R Z5150 u106 106),Z934,Z934⟩,⟨(R u38 Z2031 38),Z6548,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2940 113),(R (R Z7469 u85 85) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4755,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1370,(R Z5725 u106 106),Z1370,Z1370⟩,⟨Z2253,Z6817,Z2253,Z2253⟩,⟨(R u127 Z3164 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R (R (R Z4914 u12 12) u76 76) u106 106),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5861,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6978 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3316⟩,⟨⟨Z710,(R (R (R Z5014 u12 12) u76 76) u106 106),Z710,Z710⟩,⟨(R u116 Z1864 116),Z6120,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2681 116),(R Z7145 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3647⟩,⟨⟨Z1037,(R Z5218 u84 84),Z1037,Z1037⟩,⟨Z2047,(R Z6624 u118 118),Z2047,Z2047⟩,⟨Z2987,(R Z7613 u104 104),Z2987,Z2987⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4816,Z141,Z141⟩,⟨Z1399,(R Z5761 u106 106),Z1399,Z1399⟩,⟨Z2318,Z6851,Z2318,Z2318⟩,⟨(R u94 Z3213 94),Z7833,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z459,(R (R (R Z4933 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5956 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,(R Z7012 u70 70),Z2493,Z2493⟩,Z3397⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),Z6168,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7172 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3733⟩,⟨⟨(R u88 Z1217 88),(R Z5260 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2135,Z6659,Z2135,Z2135⟩,⟨Z3018,(R Z7658 u118 118),Z3018,Z3018⟩,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1443 u76 76),Z5784,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2347,(R Z6879 u118 118),Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z4967 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1787,Z6028,Z1787,Z1787⟩,⟨(R u113 Z2529 113),Z7055,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨(R u15 Z768 15),(R (R Z5056 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1944 38),Z6456,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2855,Z7361,Z2855,Z2855⟩,Z3826⟩,⟨⟨Z1274,(R (R Z5296 u84 84) u106 106),Z1274,Z1274⟩,⟨Z2152,(R Z6718 u70 70),Z2152,Z2152⟩,⟨Z3087,(R Z7687 u118 118),Z3087,Z3087⟩,Z4378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24352 ok24352)
