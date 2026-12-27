import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 270363) (lf 12080513076) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 97865662087176) (lf 1908935) (lf 1908935)) (node (lf 66528037642343) (lf 103366441533496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268778631) (lf 3441009) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 9298167931624653324364) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 972885281047347212) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 8707854102468317904964) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 105015708942372) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711950553) (lf 1062968269248233492) (lf 16711950553) (lf 16711950553)) (lf 14020102025499227422780)) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 945864786217418822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 8707709970787567370278) (lf 778319) (lf 778319)) (lf 3293449))) (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 113261912113206) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 8707809033486695284744) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 8707908139066776682552) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 891817738707189768) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034073292) (lf 1044953870201847820) (lf 15034073292) (lf 15034073292)) (node (lf 16712130791) (lf 129755660517446) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 810733698323546128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1564708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 846774590507466788) (lf 138003407855819) (lf 138003407855819)) (lf 1056887)) (node (node (lf 3959660571) (lf 117658213859356) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 14093639762) (lf 16980091067) (lf 16980091067)) (node (lf 17248821465) (lf 129753513033766) (lf 17248821465) (lf 17248821465)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 15100813465) (lf 136351925076026) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710789) (lf 828739301008506892) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 8560199080687033729084) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112710479093899) (lf 1335312) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619602099) (lf 1004410478438940684) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241804357) (lf 1044916484390027284) (lf 6241804357) (lf 6241804357)) (node (lf 1693423836756508728) (lf 127557442535506) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1677910023) (lf 927853678659469328) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 882810542271004722) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 990895278289027108) (lf 68725718605901) (lf 68725718605901)) (lf 2056383)) (node (node (lf 1286173) (lf 1008905279020367918) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 15570108511) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8707773023381373927466) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 14362214486) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793849541) (lf 97865930522636) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 8117459212916736180292) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 12080930868) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 882810540257738772) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 7305757411287486660628) (lf 119311441649815) (lf 119311441649815)) (lf 8255332411)) (node (node (lf 7896026202252887867526) (lf 810731499300438040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 12617244732) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 118761349333028) (lf 139103053766861) (lf 139103053766861)) (lf 17249018081)) (node (node (lf 88521223348365) (lf 963883575726948398) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 666607514057605128) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986815079) (lf 8117450195821876772914) (lf 7986815079) (lf 7986815079)) (lf 3506479)))) (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 221199) (lf 8043699249423435006004) (lf 221199) (lf 221199)) (node (lf 1908933) (lf 8117414143935113560072) (lf 1908933) (lf 1908933)) (node (lf 16712016103) (lf 8117450199120411656248) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122437) (lf 3539313) (lf 1122437) (lf 1122437)) (node (lf 12550758539) (lf 1135043453861691504) (lf 12550758539) (lf 12550758539)) (node (lf 16040714443) (lf 107761535320076) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 129755526299716) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 103366442524820) (lf 122608700391460) (lf 103366442524820) (lf 103366442524820)) (node (lf 1117015867454570648) (lf 127553281785876) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 139105067180253)) (node (node (lf 119307280490633) (lf 9298167903037351002136) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064504349) (lf 13289119814) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 107763280150566) (lf 1827023) (lf 1827023)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 1826967) (lf 136351656640566) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 1062968268442927112) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 7748515319844572790844) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 122610043125768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7718264915) (lf 8707854071681992327180) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 990910678834053194) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 12080021520) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 11140849702) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 846777889042399268) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007727)) (node (node (lf 3959644171) (lf 138548935098396) (lf 3959644171) (lf 3959644171)) (node (lf 139100905971869) (lf 129757339123820) (lf 139100905971869) (lf 139100905971869)) (node (lf 942115) (lf 8560118005998136262698) (lf 942115) (lf 942115)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 119860458373196) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 909804095509135372) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 115461338054716) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13758472325) (lf 10939662352) (lf 13758472325) (lf 13758472325)) (node (lf 133603213615283) (lf 945860934504169484) (lf 133603213615283) (lf 133603213615283)) (node (lf 186923151409220) (lf 972868788909555732) (lf 186923151409220) (lf 186923151409220)) (node (lf 136904835801273) (lf 15571026024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838659603) (lf 1135019264605519888) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058262908980) (lf 990896933328093234) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389402717) (lf 909834881834975268) (lf 8389402717) (lf 8389402717)) (lf 1958111)) (node (node (lf 51131384569869) (lf 963870381587218478) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 15839518828) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 14496907306) (lf 7315726437) (lf 7315726437)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 136354072559706) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 972878683977482252) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 8117477227315245695044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 1004413777510744084) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 8117414150532183326740) (lf 135804116066455) (lf 135804116066455)) (lf 16980599003)) (node (node (lf 31337759285257) (lf 98966247473176) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 1004413780731969604) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890863261) (lf 1769508) (lf 123709890863261) (lf 123709890863261)) (lf 3195139)) (node (node (lf 121506840682637) (lf 1117015860944044078) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430101703) (lf 828737101985251336) (lf 14430101703) (lf 14430101703)) (node (lf 6912794663) (lf 8117459203021131530290) (lf 6912794663) (lf 6912794663)) (lf 3326259)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 963869283820683316) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908953) (lf 8117450172732132589576) (lf 1908953) (lf 1908953)) (node (lf 16712016101) (lf 108863999754296) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 1548459) (lf 860268901815189512) (lf 1548459) (lf 1548459)) (node (lf 16040714383) (lf 108861046964236) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 972892981521170502) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 122609640030244) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398212635) (lf 909818389160312868) (lf 51133398212635) (lf 51133398212635)) (lf 139104127525053)) (node (node (lf 7969714099905612644488) (lf 7527082315773431414812) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423205656064114740) (lf 990902981514461258) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 12987084341976450695200) (lf 8707755006783841157158) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440913))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 2214830105) (lf 963870383332311094) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 129751499767816) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 8707746011679214305340) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 30240126951443) (lf 12818907144) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953375891) (lf 129751768203276) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 8707854105766852788298) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6641530511650192507012) (lf 13690830864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 1004410480452206634) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 118759604289572) (lf 1810525) (lf 1810525)) (lf 2105595)) (node (node (lf 12550643867) (lf 927827292662120476) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1044956072647655516) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 7453331375972059414570) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 138552156323916) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 9395535884) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676941) (lf 14497054780) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973579) (lf 13087473688) (lf 1140973579) (lf 1140973579)) (node (lf 133602945163411) (lf 1044940126306500620) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 972875385979420692) (lf 1761367) (lf 1761367)) (node (lf 1121531562716496056) (lf 129757136912476) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10268893319) (lf 1117015860944044048) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 14966734898) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 1062957271447273508) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 85837127663780156267462668) (lf 13825065006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369609413) (lf 6936606350433440595976) (lf 15369609413) (lf 15369609413)) (node (lf 7315693605) (lf 7231970451485188653106) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 138553498501216) (lf 1368201) (lf 1368201)) (node (lf 15906611405) (lf 7231970430594467725324) (lf 15906611405) (lf 15906611405)) (node (lf 1657386792662171752) (lf 972892981386952772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 13690830883) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 1044940126843371540) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 972885281584218132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846250203)) (node (node (lf 10330428900450345598984) (lf 100065759117336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 1044942878508122180) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197264028) (lf 15570108452) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3318163)) (node (node (lf 121508719730837) (lf 8264961099116549947444) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430036103) (lf 9127100424) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 990910677223440434) (lf 15638257831) (lf 15638257831)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 1564833) (lf 9298167918430513791028) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 972886380290555912) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255283307) (lf 115461069619256) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033385995) (lf 3187075) (lf 5033385995) (lf 5033385995)) (node (lf 1548429) (lf 860280996443275272) (lf 1548429) (lf 1548429)) (node (lf 1695949) (lf 111060070252556) (lf 1695949) (lf 1695949)) (node (lf 7986896983) (lf 1044953874094161990) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 1135019264605519907) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 122610311200804) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 882798990016725028) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513899808129212)) (node (node (lf 7969822190145161560200) (lf 8264961085922410414108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 13556768842) (lf 12685107381) (lf 12685107381)) (node (lf 141302345474265) (lf 1044953871946678310) (lf 141302345474265) (lf 141302345474265)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 6509830169) (lf 117660227125306) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 972858892767887372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 8117459208518689669180) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878437907) (lf 105012755988492) (lf 63225878437907) (lf 63225878437907)) (node (lf 981902380672499858) (lf 882786895388770324) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 990910679370924114) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 810733704834072708) (lf 15033171984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1044940128319766570) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 12348489764) (lf 53332555816989) (lf 53332555816989)) (lf 2105535)) (node (node (lf 12550627467) (lf 9298167905236374257692) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 14764728412) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 8560172049193664806954) (lf 1990887) (lf 1990887)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 1315106069256880132) (lf 136353267253326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980293) (lf 6789167508031340363788) (lf 13758980293) (lf 13758980293)) (node (lf 7584211051) (lf 8707908141265799938108) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239499) (lf 1335342) (lf 3154239499) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 14966423564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 972878684514353172) (lf 119311441748167) (lf 119311441748167)) (lf 8389615731)) (node (node (lf 14429642899) (lf 8043483061248158040088) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 891817742196850748) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 118760812396580) (lf 68725718491165) (lf 68725718491165)) (lf 8658034785)) (node (node (lf 121506572230805) (lf 917550) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 972854494452875272) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707709977384637136946) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 1188963496369373188) (lf 3342701) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515657) (lf 8265123241897275113548) (lf 1515657) (lf 1515657)) (node (lf 121509793800333) (lf 8707709956493916209164) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 1044953873959944260) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447603) (lf 14966489108) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709622509721) (lf 972888580119150612) (lf 123709622509721) (lf 123709622509721)) (lf 68727732019293)) (node (node (lf 119307280507029) (lf 117657945423896) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001260109995) (lf 13154902084) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232406172) (lf 7231970444888118886438) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 113261777895476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 6936777487219280986120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 129754318340146) (lf 16577781927) (lf 16577781927)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 270359) (lf 136351522422836) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 101164197019656) (lf 1630345) (lf 1630345)) (node (lf 66528037642341) (lf 7305793459875714990136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 1135019264605814860) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 8117450174931155845132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 120959433146436) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 14631329882) (lf 12013707411) (lf 12013707411)) (node (lf 103366442524850) (lf 105015977410596) (lf 103366442524850) (lf 103366442524850)) (node (lf 15101272217) (lf 14496727060) (lf 15101272217) (lf 15101272217)) (lf 114852675792889672121417788)) (node (node (lf 101715631349909) (lf 138548666662936) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 118760544919622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 103365233573926) (lf 1843423) (lf 1843423)) (lf 3326217))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 1826971) (lf 119858981978166) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 115457848393736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 909832137216704520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 1062968268711362572) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 972892981789605962) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 10469212176) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 778276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 882803388063301668) (lf 120410684874907) (lf 120410684874907)) (lf 1056879)) (node (node (lf 6107144219) (lf 123155772080156) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 14966997074) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101272225) (lf 6936777505910978658346) (lf 15101272225) (lf 15101272225)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 123156108116120) (lf 138550948364346) (lf 123156108116120) (lf 123156108116120)) (node (lf 42336231399437) (lf 846753699786424332) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8707773033276978577468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472331) (lf 1597456) (lf 13758472331) (lf 13758472331)) (node (lf 100617462112403) (lf 891817738975625228) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241804309) (lf 1062930883167944724) (lf 6241804309) (lf 6241804309)) (node (lf 136905775325369) (lf 1062970472834891868) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691192343) (lf 963882476215304208) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 891817741525762098) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 1062952873400696868) (lf 51133398229021) (lf 51133398229021)) (lf 2023663)) (node (node (lf 33537051025421) (lf 1135006070465789998) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 15571083368) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 111062083518506) (lf 1990819) (lf 1990819)) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 138552827412566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 6936804511016068513804) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 8707755023276515573828) (lf 16040943823) (lf 16040943823))) (node (node (lf 113259295359110) (lf 12080144436) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339638579237) (lf 1004410478975811604) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 7453331363877431509012) (lf 135804116164807) (lf 135804116164807)) (lf 8255135803)) (node (node (lf 1253401) (lf 819738698689396760) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 14966816828) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733389981) (lf 14093533220) (lf 121510733389981) (lf 121510733389981)) (lf 141304157634784)) (node (node (lf 103914654638229) (lf 981897974504865838) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736546106338197510) (lf 6936642379230459625480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 8560172053591711318066) (lf 7047274567) (lf 7047274567)) (lf 3522863)))) (node (node (node (node (lf 155659) (lf 3326269) (lf 155659) (lf 155659)) (node (lf 516123) (lf 8265060178308352278580) (lf 516123) (lf 516123)) (node (lf 1613961) (lf 8707709954294892953608) (lf 1613961) (lf 1613961)) (node (lf 16712016103) (lf 8560172056890246201400) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253513) (lf 3252619) (lf 1253513) (lf 1253513)) (node (lf 15772115115) (lf 107764958093380) (lf 15772115115) (lf 15772115115)) (node (lf 13893197967) (lf 7453376395475658784780) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 972888583474593862) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 108864469516324) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 129752305074196) (lf 1794139) (lf 1794139)) (lf 139105067049149)) (node (node (lf 119309428007061) (lf 10469359644) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570860085) (lf 13288333382) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 7453376409769309945894) (lf 1843297) (lf 1843297)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564815) (lf 138550679928886) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 14496628744) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 972885284268572732) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 990896930509520904) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63227757748243) (lf 120955675049996) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 1062968272872112202) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 1008905279020367888) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 14966636582) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 882806686598234148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974959)) (node (node (lf 6107389979) (lf 8043699236229295472668) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 1769535) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8707691958588081111082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 123158993305676) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 118756651335692) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484331) (lf 990910677894529084) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758603405) (lf 10200834072) (lf 13758603405) (lf 13758603405)) (node (lf 133602810945683) (lf 118760074739724) (lf 133602810945683) (lf 133602810945683)) (node (lf 186923151409172) (lf 91269397528596) (lf 186923151409172) (lf 186923151409172)) (node (lf 1153058410315186392) (lf 15839461484) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3691175943) (lf 113257214492688) (lf 3691175943) (lf 3691175943)) (node (lf 12416639157) (lf 1044940128856637490) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 118760409694244) (lf 6510321693) (lf 6510321693)) (lf 1958079)) (node (node (lf 85837127537679366701088780) (lf 12482723886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 5460866824533992112136) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 7231952437086679138354) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 15503515783) (lf 138553095848026) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 8117396131735627300876) (lf 14832738501) (lf 14832738501)) (node (lf 70926084186217) (lf 8560199085085080240196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224988445433233416) (lf 13087719478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 945860935041040404) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 8560136008302017871892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980598971)) (node (node (lf 10330320810210796666888) (lf 7527082313574408159256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 945863686705791044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1062970465587003428) (lf 139103322218653) (lf 139103322218653)) (lf 3219847)) (node (node (lf 121508719763613) (lf 136347495825454) (lf 121508719763613) (lf 121508719763613)) (node (lf 15503843527) (lf 846751500763168776) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 108863597101106) (lf 16040927463) (lf 16040927463)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 8265123228703135580212) (lf 1319067) (lf 1319067)) (node (lf 1777801) (lf 8707745983091911983112) (lf 1777801) (lf 1777801)) (node (lf 1908965) (lf 8117477220718175928376) (lf 1908965) (lf 1908965))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 1400973) (lf 1004384089891045384) (lf 1400973) (lf 1400973)) (node (lf 131405532717255) (lf 972888579582279692) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147507) (lf 8117513257211776352326) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 16644595832) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 14497079332) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1062940778772611108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606910172)) (node (node (lf 7969822190145161576596) (lf 8264952078723155656732) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423205656064114716) (lf 1044946177043005514) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695200) (lf 108862791794726) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 2214830097) (lf 9298122883533751631926) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 666609713080860684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 107764756545596) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3506559) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225610018867) (lf 9127583752) (lf 63225610018867) (lf 63225610018867)) (node (lf 133605092909203) (lf 747678904554389524) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 8707908148962381332554) (lf 2039929) (lf 2039929))) (node (node (lf 702645114753925252) (lf 13825064976) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 891817740988891178) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321755) (lf 990893079265738788) (lf 6510321755) (lf 6510321755)) (lf 2105591)) (node (node (lf 14698127515) (lf 8265123215508996046876) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1062970471157170268) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 7453367404769078444074) (lf 1876163) (lf 1876163)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 117661569302606) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153092) (lf 6936723446222775697420) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484301) (lf 8560280145480326545468) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973575) (lf 10940022812) (lf 1140973575) (lf 1140973575)) (node (lf 133603213598867) (lf 1062954524816015372) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003847) (lf 97866467393556) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 129757942218856) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282175639) (lf 1135030259721961488) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 1044940129259290680) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 13153894436) (lf 8389369933) (lf 8389369933)) (lf 8658067569)) (node (node (lf 85837127663781805736230924) (lf 14362001454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931077) (lf 7231754255613330292744) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 972880885550907442) (lf 6778560549) (lf 6778560549)) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (node (lf 1908903) (lf 16643981424) (lf 1908903) (lf 1908903)) (node (lf 14832738445) (lf 7453331359479384997900) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723052) (lf 8117513256112264724548) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 13691543628) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 1062954525352886292) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 8560172037099036901396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171)) (node (node (lf 10330428900450345582600) (lf 102264782405656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393267) (lf 1062957271447273535) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 15838576676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326211)) (node (node (lf 121508719730829) (lf 102266661453876) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 972868788104249352) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 14496972850) (lf 16040911047) (lf 16040911047)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 1826977) (lf 102266795671606) (lf 1826977) (lf 1826977)) (node (lf 43435877294091) (lf 972888579313844232) (lf 43435877294091) (lf 43435877294091)) (node (lf 7315742795) (lf 14497022008) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 1941693) (lf 860285394489851912) (lf 1941693) (lf 1941693)) (node (lf 15101190349) (lf 972892977628856332) (lf 15101190349) (lf 15101190349)) (node (lf 7986896951) (lf 1062968272603676742) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946361877) (lf 702645106632753168) (lf 1946361877) (lf 1946361877)) (node (lf 65424633258023) (lf 127556167467044) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 909820588183601188) (lf 121510733439131) (lf 121510733439131)) (lf 1139548160517701820)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 14966931530) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890961569) (lf 14496874534) (lf 123709890961569) (lf 123709890961569)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 6509830161) (lf 119859250413626) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8117234002149041668108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 108864268189756) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797105876965343236) (lf 89620666875920) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 860280996711710732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 909808493555646484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693423836756623416) (lf 1062968273408983122) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 810733705035423876) (lf 917520) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651826838) (lf 1062954526829281322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 882808885621522468) (lf 6241869901) (lf 6241869901)) (lf 2056439)) (node (node (lf 14698111115) (lf 9298275991627431346204) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 14967079004) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 107763548586026) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 138552290541646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832738507) (lf 6789203536828359393292) (lf 14832738507) (lf 14832738507)) (node (lf 7584211047) (lf 127555966140476) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239495) (lf 548910) (lf 3154239495) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 105013292859412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 8707691946493453205524) (lf 135804250415315) (lf 135804250415315)) (lf 8389615707)) (node (node (lf 12282159239) (lf 8264843990133075312664) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 118760075132988) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977997) (lf 990902974870536228) (lf 123709890977997) (lf 123709890977997)) (lf 8657969249)) (node (node (lf 103914386186381) (lf 16643981358) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687948871) (lf 8117197971152999383048) (lf 56630687948871) (lf 56630687948871)) (node (lf 129757943210180) (lf 103366038880306) (lf 129757943210180) (lf 129757943210180)) (lf 3408175))) (node (node (node (lf 1188963496839159814) (lf 3285391) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1908921) (lf 981896876469731404) (lf 1908921) (lf 1908921)) (node (lf 130305886822541) (lf 103363488743436) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 1062968272469459012) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570256915) (lf 13826023502) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 105014769303588) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 115458653700116) (lf 16711885015) (lf 16711885015)) (lf 68727732019261)) (node (node (lf 101715094462601) (lf 119856968712216) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109979) (lf 13154115652) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 7305757421183091310630) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 8117414157133615939724) (lf 117659824472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630405) (lf 7231925392399170682888) (lf 1630405) (lf 1630405)) (node (lf 15503777959) (lf 7231970454783723536440) (lf 15503777959) (lf 15503777959)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 270351) (lf 138550545711156) (lf 270351) (lf 270351)) (node (lf 15638143175) (lf 7453331357280361742344) (lf 15638143175) (lf 15638143175)) (node (lf 1621357445551800420) (lf 7453367412465659838520) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (node (lf 10994736874783047434250) (lf 9298276018015710412876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 8560172032700990390284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 8707908145663846449220) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918100) (lf 122608163455012) (lf 101167217918100) (lf 101167217918100)) (node (lf 136904298930329) (lf 120956211920916) (lf 136904298930329) (lf 136904298930329)) (lf 14020088513050138345532)) (node (node (lf 119307817394325) (lf 8265123213309972791320) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227823600260169882) (lf 990900782491205702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 7305793449980110340134) (lf 1827035) (lf 1827035)) (lf 3178765))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 1237135) (lf 123157516910646) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 990910674404868104) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 7305793462074738245692) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 945860934235734024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6107619411) (lf 14496661516) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8117513259410799607882) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 376848) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1826852) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 118759201587236) (lf 138003407855771) (lf 138003407855771)) (lf 1056863)) (node (node (lf 3959644179) (lf 10469900316) (lf 3959644179) (lf 3959644179)) (node (lf 12685058205) (lf 120960776134748) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191840) (lf 97867943788586) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 113263388508236) (lf 1335331) (lf 1335331)) (node (lf 59929625469003) (lf 882782497342259212) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792429645) (lf 111063291478076) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10537246853) (lf 112161125400592) (lf 10537246853) (lf 10537246853)) (node (lf 133602945179827) (lf 909804095509356556) (lf 133602945179827) (lf 133602945179827)) (node (lf 5570600981) (lf 9932406804) (lf 5570600981) (lf 5570600981)) (node (lf 141303956185305) (lf 14765719644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838675991) (lf 981896874993221648) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 909832140035276850) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 12616957988) (lf 68725718605853) (lf 68725718605853)) (lf 2023647)) (node (node (lf 33537050976269) (lf 12214255662) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 15839256684) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 990910676686569514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 123159932829786) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 7231952416195958210572) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 108864805060676) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 891817739512496148) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 7748479269057321205780) (lf 118211661586583) (lf 118211661586583)) (lf 16980599027)) (node (node (lf 13745439023113) (lf 10200924184) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232283) (lf 891820491177246788) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053766813) (lf 120960775323684) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 121506840682645) (lf 1008919572671741998) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 7231790284410349322248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 8707746006181656166450) (lf 7047274535) (lf 7047274535)) (lf 3162419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 188431) (lf 9298077846437966217268) (lf 188431) (lf 188431)) (node (lf 15638143173) (lf 103363220307976) (lf 15638143173) (lf 15638143173)) (node (lf 1908967) (lf 8707746009480191049784) (lf 1908967) (lf 1908967))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 1564767) (lf 15771984011) (lf 15771984011)) (node (lf 16040714439) (lf 972886380558991372) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 8707773038774536716358) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 1335408) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 111063492804644) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 882796790993436708) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 119309428072601) (lf 85769423536156) (lf 119309428072601) (lf 119309428072601)) (node (lf 68723570860061) (lf 14966898758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922204) (lf 972886382303821862) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375377))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 8191210140627507527822) (lf 7896125297933001785398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 8707854069482969071624) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943787) (lf 8117450201319434911804) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1044940126038065160) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 8707908114877520871436) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 14497169482) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 12214255632) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 860285396771553322) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 891813885987192868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 974943)) (node (node (lf 10537361555) (lf 8265060165114212745244) (lf 10537361555) (lf 10537361555)) (node (lf 1135011022429913244) (lf 1769663) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892581) (lf 101166478721066) (lf 1892581) (lf 1892581)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 13691125836) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 990868890009763852) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726093) (lf 1044953873423073340) (lf 15906726093) (lf 15906726093))) (node (node (lf 918820095354028164) (lf 10939990040) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816619585683) (lf 122610043158540) (lf 102816619585683) (lf 102816619585683)) (node (lf 186922480205844) (lf 6936741465019331723284) (lf 186922480205844) (lf 186922480205844)) (node (lf 1153058410315186360) (lf 8707908158857985982556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 1008926169741606928) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974297) (lf 1062954527366152242) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057741) (lf 990899676335603748) (lf 68725987057741) (lf 68725987057741)) (lf 9445859000902036996286)) (node (node (lf 85837127663781805736280084) (lf 927843783054671918) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 630578717038575624) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8707691962986127622194) (lf 7047258149) (lf 7047258149)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 15033303136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480325) (lf 8707691942095406694412) (lf 15906480325) (lf 15906480325)) (node (lf 13577380161132323242088) (lf 8707773037675025088580) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 12483584058) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 118757188427796) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 8707709960891962720276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315739)) (node (node (lf 10330428900450345598996) (lf 8264952076524132401176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 122610043617348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053652125) (lf 14764703780) (lf 139103053652125) (lf 139103053652125)) (lf 3227907)) (node (node (lf 103914386137229) (lf 100067638165556) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893165191) (lf 882780298319003656) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 111062620389426) (lf 16577798375) (lf 16577798375)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 1319063) (lf 9298140896832749518900) (lf 1319063) (lf 1319063)) (node (lf 1044953874094915720) (lf 107761266884616) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2040041) (lf 8707773031077955321912) (lf 2040041) (lf 2040041))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 1941675) (lf 105012487553032) (lf 1941675) (lf 1941675)) (node (lf 131405532717199) (lf 8117477196528920117260) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 115462009143366) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893651) (lf 16912769148) (lf 1677893651) (lf 1677893651)) (node (lf 65424767508519) (lf 14967046180) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 11140382756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606910140)) (node (node (lf 7969822186296669536392) (lf 9297969746852769595420) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11658900734477227950108) (lf 1062960575552520266) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1585337444088922144) (lf 8117477210822571278374) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3490065))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 6509830173) (lf 112162668904506) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 6789068428839538032652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 7453376421863937851452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626571) (lf 3539327) (lf 42332338626571) (lf 42332338626571)) (node (lf 63225878454323) (lf 14966390792) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361344659) (lf 828743699055018004) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440295481) (lf 127556905664586) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 810733705035423890) (lf 14362001424) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7010591510958326464662) (lf 909832139498405930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 1044936275599491108) (lf 53332555817037) (lf 53332555817037)) (lf 2105583)) (node (node (lf 12550627475) (lf 9298140883638609985564) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 14764703807) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 972885283060613162) (lf 1876131) (lf 1876131)) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 1315079680977813508) (lf 123159127523406) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12249124504285601153036) (lf 7305658327697637818380) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413930598604) (lf 8707854098070271393852) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 12818939916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672278) (lf 7231952420594004721684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058409375531192)) (node (node (lf 14429659287) (lf 85772107743256) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 12819300408) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241755165) (lf 909835981346619428) (lf 6241755165) (lf 6241755165)) (lf 8658067553)) (node (node (lf 86322065875085) (lf 14630469678) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 7453115184498247565320) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 8117414167024857743410) (lf 15906709733) (lf 15906709733)) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508041) (lf 16912449648) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 972880883000770572) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723048) (lf 115461874925636) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 13690830915) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 1062972117538930708) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101272279) (lf 107762072190996) (lf 15101272279) (lf 15101272279)) (lf 16846119099)) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393259) (lf 1062957277017636932) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811278492) (lf 6936777503711955402790) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 7527109350565335220276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 6789167505832317108232) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 120958225186866) (lf 16040911015) (lf 16040911015)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 1269911) (lf 7527109351664846848054) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 8707773004689676255240) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 8707854095871248138296) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 1941645) (lf 882810539452432392) (lf 1941645) (lf 1941645)) (node (lf 1843407) (lf 115458116829196) (lf 1843407) (lf 1843407)) (node (lf 7986667575) (lf 14497136710) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556974613) (lf 810731499300257808) (lf 3556974613) (lf 3556974613)) (node (lf 65424633159703) (lf 129755190755364) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139083) (lf 118758664650788) (lf 138003542139083) (lf 138003542139083)) (lf 1153060608667254972)) (node (node (lf 1946378259) (lf 112160655638556) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021045) (lf 1062964973599031378) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 120957419880486) (lf 17248821469) (lf 17248821469)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 10805813401) (lf 123157785346106) (lf 10805813401) (lf 10805813401)) (node (lf 1679437) (lf 8559955859918876213260) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 972888582803505212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797112474035109892) (lf 98966985670672) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031319405306755432466) (lf 860285394758287372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 118757188206612) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693419988264484920) (lf 14497235026) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1237015) (lf 16643981328) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 12819185706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 909830483788398628) (lf 8389369947) (lf 8389369947)) (lf 2056431)) (node (node (lf 14698373275) (lf 12080021550) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1062977068226936936) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8117459198623085019178) (lf 1925315) (lf 1925315)) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 119861129461846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906480331) (lf 6936777489418304241676) (lf 15906480331) (lf 15906480331)) (node (lf 7584211023) (lf 7453376426261984362564) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 1597486) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 860280997248581652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 101165002326036) (lf 119311441748119) (lf 119311441748119)) (lf 8389615675)) (node (node (lf 14429642887) (lf 9150287705672744402968) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628740248) (lf 1062952873400983612) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139103322218715) (lf 1062960569982205988) (lf 139103322218715) (lf 139103322218715)) (lf 17249050873)) (node (node (lf 121506572230797) (lf 16912449582) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834057990151) (lf 8707493781512778776584) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 7305793456577180106802) (lf 1892455) (lf 1892455)) (lf 3440943))) (node (node (node (lf 1188963496839159812) (lf 3375473) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1908873) (lf 9298140910026889052236) (lf 1908873) (lf 1908873)) (node (lf 8707854107422429315212) (lf 7305793435686459179020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986896947) (lf 14497120324) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (node (lf 103915996995733) (lf 122606955348004) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 990910675210174484) (lf 14564384921) (lf 14564384921)) (lf 68726792364093)) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010609527555859234970) (lf 14966882372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 972880884745601062) (lf 778331) (lf 778331)) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 119858847760436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564253893) (lf 972875385174114312) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 972880885953560632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 221207) (lf 7896125296833490157620) (lf 221207) (lf 221207)) (node (lf 1777861) (lf 972880882732335112) (lf 1777861) (lf 1777861)) (node (lf 1621361843598311524) (lf 972885284000137272) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10268778629) (lf 3506545) (lf 10268778629) (lf 10268778629)) (node (lf 10994736881380117200906) (lf 9298167939321234718810) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893198023) (lf 8707745985290935238668) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 103366241173652) (lf 107764957872164) (lf 103366241173652) (lf 103366241173652)) (node (lf 16711884953) (lf 8707908119275567382548) (lf 16711884953) (lf 16711884953)) (lf 14020102025498287898684)) (node (node (lf 101715094446217) (lf 9298140881439586730008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1044943978019749958) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 8707745999584586399782) (lf 1827031) (lf 1827031)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 1564823) (lf 12214730806) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1044953869933412360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7453367414664683094076) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 118760074706952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718232147) (lf 8560280119092047478796) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 115462277578826) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 136347495284752) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 12819152934) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 11945787428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 6107127827) (lf 136349911810076) (lf 6107127827) (lf 6107127827)) (node (lf 16980091061) (lf 129756869156972) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 7231952432688632627242) (lf 876647) (lf 876647)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 117661435084876) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 891789696731217932) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 8560235109484052758588) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112710479093893) (lf 119857706909712) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816485367955) (lf 909832137485139980) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241689621) (lf 6936723450620822208532) (lf 6241689621) (lf 6241689621)) (node (lf 141303956054201) (lf 1062977069904658536) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3691175955) (lf 1117004865827602448) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119897) (lf 945860937054306354) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321741) (lf 891820483057057828) (lf 6510321741) (lf 6510321741)) (lf 2023615)) (node (node (lf 51129237020685) (lf 927841584031383598) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 15838576735) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1062968270724628522) (lf 1876069) (lf 1876069)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 14630649946) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629963) (lf 7453313345080875483148) (lf 130306960629963) (lf 130306960629963)) (node (lf 131407344877774) (lf 972888583340376132) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 18143082815497) (lf 12214255651) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834789) (lf 909832138022010900) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164759) (lf 972880883537641492) (lf 135804116164759) (lf 135804116164759)) (lf 16980599019)) (node (node (lf 31337759301641) (lf 1116976278525034520) (lf 31337759301641) (lf 31337759301641)) (node (lf 32439015923739) (lf 909834889686761540) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218701) (lf 129756868476964) (lf 139103322218701) (lf 139103322218701)) (lf 3187075)) (node (node (lf 103914654638221) (lf 1117005965339246638) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 81372987424776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 107764085456946) (lf 7986798631) (lf 7986798631)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 778263) (lf 8265105214304626065460) (lf 778263) (lf 778263)) (node (lf 14564237449) (lf 7453367386077380771848) (lf 14564237449) (lf 14564237449)) (node (lf 16712016101) (lf 107764488110136) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 1053944578863022218) (lf 860264503768612872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165199) (lf 8117459182130410602508) (lf 13893165199) (lf 13893165199)) (node (lf 1126035163082014898) (lf 111063962566726) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161436819) (lf 1597552) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 115461539381284) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 891803990382395428) (lf 67626206978123) (lf 67626206978123)) (lf 141304224522429)) (node (node (lf 6789122479188201341064) (lf 98966515908636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570810909) (lf 118760813355082) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348640) (lf 8117459196424061763622) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408145))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 9150503894947532996662) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 120955406614536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 8560172059089269456956) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 1062954524547579912) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 127552744914956) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 8560280153176907939914) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 12482723856) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 882810541734133802) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 909828284765110308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138689183988937637950)) (node (node (lf 10537361547) (lf 9298077833243826683932) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 1827032) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7231970447087142141994) (lf 1925349) (lf 1925349)) (lf 3490077))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368227) (lf 136353133035596) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1062926485121433612) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484325) (lf 1062968271932588092) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 990896930777956364) (lf 133603213631667) (lf 133603213631667)) (node (lf 186923151294484) (lf 93468420816916) (lf 186923151294484) (lf 186923151294484)) (node (lf 1153058410315055288) (lf 127558113624156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10268893331) (lf 1135026961187029008) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297269) (lf 12819251250) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555702301) (lf 1044942872669356068) (lf 53332555702301) (lf 53332555702301)) (lf 2105473)) (node (node (lf 85837127663781805736280076) (lf 13690830894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 6567671468958578475016) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 101167015591986) (lf 7315693637) (lf 7315693637)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515687) (lf 136354475212896) (lf 1515687) (lf 1515687)) (node (lf 13758931085) (lf 101164465455116) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161132323242088) (lf 111063828348996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 13087752250) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538930286613) (lf 122610043224084) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 103364025614356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846315707)) (node (node (lf 10330428896601853558792) (lf 810731503327019032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 990899682979577924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520908) (lf 1062977062656868388) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293443)) (node (node (lf 121506572181645) (lf 7527091336166825705524) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 118756382900232) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 115460666966066) (lf 15638257863) (lf 15638257863)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 1319055) (lf 1008905280094470196) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 7453376393276635529224) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 111063023042616) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3506553) (lf 2885902347) (lf 2885902347)) (node (lf 15906201741) (lf 122604673597448) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092016033906830) (lf 8707773006888699510796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 990910678565617734) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329107) (lf 16913031292) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508503) (lf 120959097602084) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733439179) (lf 828755793682972708) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606779068)) (node (node (lf 7969822190145161576584) (lf 100066027552796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1423205656064065564) (lf 13557555274) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15101305049) (lf 115459861659686) (lf 15101305049) (lf 15101305049)) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 2214797329) (lf 113262180548666) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 6936642381429482881036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 972886383780216892) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 1597475) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225475784723) (lf 860268902083624972) (lf 63225475784723) (lf 63225475784723)) (node (lf 1089990970954113218) (lf 846758097832935444) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1693423836756623464) (lf 129755928952906) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 810731505810817156) (lf 14630469648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 118760074985514) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 1062950674377408548) (lf 68725987057755) (lf 68725987057755)) (lf 2105567)) (node (node (lf 14698111123) (lf 9150593952646429409308) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 14765514844) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 8117450191423830261802) (lf 1925351) (lf 1925351)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 1315106070263537698) (lf 13825343566) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12249124504285601103884) (lf 972868788372684812) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 376867) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 9396019212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248573974) (lf 7453313349478921994260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315)) (node (node (lf 12282159251) (lf 7526974227183351070744) (lf 12282159251) (lf 12282159251)) (node (lf 12416622745) (lf 14966784056) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 13288128548) (lf 8389369885) (lf 8389369885)) (lf 8658034801)) (node (node (lf 103914386186389) (lf 15033172014) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 7748263089678137262088) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 8560136024794692288562) (lf 15638241477) (lf 15638241477)) (lf 3309867))) (node (node (node (lf 1188959098322862084) (lf 3309933) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733513) (lf 138555109113976) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629957) (lf 8117414146134136815628) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200706664) (lf 990910678431400004) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570207763) (lf 13691805772) (lf 5570207763) (lf 5570207763)) (node (lf 11363464594523139899412) (lf 12819005460) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 108861583835156) (lf 136904298930391) (lf 136904298930391)) (lf 2072701)) (node (node (lf 101715094462613) (lf 113259898847256) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 1062972120760156228) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763637916) (lf 101166210285606) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 112162266251316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044231) (lf 972870987127537672) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 127555295051826) (lf 16577781959) (lf 16577781959)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 1269903) (lf 112162400469046) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 111059801817096) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266859) (lf 120958627840056) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 129754989936780) (lf 1004410478170505224) (lf 129754989936780) (lf 129754989936780)) (node (lf 1843405) (lf 990910674673303564) (lf 1843405) (lf 1843405)) (node (lf 16712130803) (lf 120959567364166) (lf 16712130803) (lf 16712130803))) (node (node (lf 3557007381) (lf 10200743952) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 129757338239012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 11408850980) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 1946378251) (lf 113260167282716) (lf 1946378251) (lf 1946378251)) (node (lf 12685107357) (lf 14094426194) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 8707908129171172032550) (lf 15101304993) (lf 15101304993)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 15100813469) (lf 12483166266) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688581) (lf 747674506507878412) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 8117477222917199183932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 102265520603152) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319406406267060242) (lf 882810539720867852) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 990873288056274964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 120960372670546) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 16912449552) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 11409285162) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 118759872757796) (lf 6241869853) (lf 6241869853)) (lf 2056415)) (node (node (lf 8043618171440365453450) (lf 963869282075574318) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 15570821224) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 108863060230186) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 7231925394598193938444) (lf 13758980237) (lf 13758980237)) (node (lf 7584210991) (lf 7748524331441874059332) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 12080021539) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 860285395295158292) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 7231970434992514236436) (lf 135804250415303) (lf 135804250415303)) (lf 8255332443)) (node (node (lf 14429905047) (lf 9297861658262689251352) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 12819333180) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 13556596772) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 121508719730843) (lf 1008918473160097838) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504854511682) (lf 76974940848136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 972885283597484082) (lf 7449944167) (lf 7449944167)) (lf 3457327))) (node (node (node (lf 10268778631) (lf 3408241) (lf 10268778631) (lf 10268778631)) (node (lf 127555698213000) (lf 1008918474234003532) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695823) (lf 7453367388276404027404) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 8560280149878373056580) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 105015306240036) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043033) (lf 1044953870738718740) (lf 136903762043033) (lf 136903762043033)) (lf 14020102025499227553884)) (node (node (lf 119309428007063) (lf 10201464856) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227824150620029098) (lf 909835989198389318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 8117414160427787976742) (lf 778327) (lf 778327)) (lf 3227913)) (node (node (lf 8117414157133615890572) (lf 123157382692916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1777863) (lf 8707664918298619166728) (lf 1777863) (lf 1777863)) (node (lf 1908841) (lf 8707709980683172020280) (lf 1908841) (lf 1908841)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p34911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bd61e48ef49feb0f1c7fa4ff186aa3fc27f6c4fd1fd93d162c38f4483ff094c0ff4f4d87723d32803c1f1026940160b6900390ae1e8644987a0a003075c116484590ba21123f7c8930fdd3ffe032822c9ffb06c40fa45f18bf217c4366486d8bb221b27fdc2410a06065a7fcc1bb02753fde031806d08293fd603685fb07f13fce12986eb0dca0b727f8c3b90d4a054c19c4ee583723b927f7c6e90aca1c5a25dc3cb09753fb60aa8d969fd706840e64fe98eb23f9e2a58fe59fae3f8e11a885f039a1ec640787b09fc306ac37184a50a253f7e375837e99933de40e545958af6165262bccc91afa071462b4fdd8772054c19a4fdb8af61d642c886b71fb3215c448c89311213f5e2bd82350a961642533ca61094a299a64cc441089e32627eacd051d06131475f4fd38e661cec38944bb8d1a12ea7e8c1af017e07d26cbc5870d560fbc2784ccb9996365c2628d889f9f2be45d184c516f93f366778e49098a38ca7e5c2410a06064a25dc10f09753f2620a848707f13f1e1e486330b893f162c1850304821d7c2d24381876e0e027e1c213043a063a7e0c50304821692114c21b0452063a7dfc10509793ef62c385830a113eee2fc85f50e990aee12682ba9f7308f40c74fb78796041425d4fb58dd60e027d9c3cb097521be2f180590c0e01e4437878190a21e02776c7470e8a3bb279ac6750fb33cd43ec4fb181aa0aa23bac5e70cfa0c6c2d582650eea21a21c1c3b707053ebe1db86eb07053eb60d881fa9f571d443804fa98b96181a7d3c24b01260a1a654c415091a0fe2641ceff082931fe63f8fa7190611046544fa798fe3e9c21f8c869f4f111463fcc97192a112c63f4fa59e023e944f6834514053e96780896894ff1cec39886d294f729ec541853714fd3e8e3a987009f4305542774f21878218847908f9c9d03111c2218e809f3f084c10e81909f3b092c04d8286902f214440b4f9b842608740cb479b90a21e6a432c44b089a2f723eac11f03991e4e11d875b0af6197c1da80d506be214c42c88ab110a1ecc3ec88a90f26220c7cc82a901da03bc33986750502179402b8093005e18742e482870fae1f54428888b0ede21943e6800d0b5609940a3869b04221cbc0cd86d707053e6632f83b501aa0a9a7cbc7530db6190c2a087030ce63e5644f88a110fd164e2bd875b0b251c7606580bf0e3a01940154f938fa61ef27c8cf7f0eba1d323f2c8990fc906666a985d11d1106560ca821503313e3e08784be863f0ecc18f4f8d8efa204a7c5c035079d0b460158f0b05a20ce27c4c0a308693e1e45587d89f0b15ec2c981cb1f0721543d5c8a10f553e060aa81969eff1b9c37285c49efb18ac3334f7b814610da7bcc20901d93dde37485650e313dd60d185149ee7197c33a4f71814610e27b7c5651edb0eac38d485b90ba216a7b5c6e303560daa7b4c585076e1bd43a641ff8d1a043c16c41fd83fa084c0ff4f5d8b563d74324425b8b9a096a7b3c5e900ba0f927b2cee71ec701dc44dc7bf0efb226c3be46d582c601e2368c6d50e661b427b0c8750f813d7e41e88ab0f393d76439889910c1095e123825684bb091c01c825c9eb718743234f59847a064a7abc3cf0c923d5640a8875911621d23b8c8170ee23d4e3e28ee69ea307bc7a7c04901993d36357815f06713d2e123825c9047208c44c87bc84b300ec12585d304b13d260c0817504593d1e34586f505b53d16357815f09dd3d0e11a82110b221ecc45588528f331f0c43d87989e8302f441188990f093cfe3d2885d112d04ee374852a826b04ec00981349e770f2479d4f3d8c3611143244f3b8c6602b421b4edb8de60dfa3e8c10101fe08b238ec1d503c202fc11680ff0fa11c6e38d87310e391f4612780cd005607540f08eda8eeb1dd43e84f398f9e207e428881e9e6f1cbc33a88a91e6b22ac43e481b9132208a1ebc3c507ad1d9e3b3881a9e67187430d8d1a8fa722643e94f3186c60e42797c6fd0c913cb601081389e4718747914f2b82aa08b2794c61d0c3636ca793c5e307c521b623b83d68ed71dac436481d8ed62072792c3c508de0f5a791c8730c913c8621188250fad3c7e3248823113221ca78ec7530ce91f2e44d87ca9e37040c09c48258ee2209278cccb91a560bfc69d47c991321f223f3c7e71e2f222c3ea4f15820a04e2789c0f11e232164787c8850f253c360ac815d00553c2e0ad815700553c260a8814f00553c1e37481b30a551de606a80ee8eef197c3ad857d01aa08ec2c9885310b21de43bb88490f26220c28a80ed089219ca782c0a5051d3c0e17d810305b13c067808347068625c2780ca290682260277fc49907f13bf610a821d03f53bee0d882cf06f93be677c8e090886384a77cc447089a381277bc23d02a6065a77ac1af036610e2779cef31c2a113c7024ef38892110c7064ef1889e389a777c7390e6e3bb60ec81e504593bae10b821f03f53ba62608e1898ef31dc63c844d1ca931de227844b18ed3b9e12382589dc3093c2dc82cf04d93b7e76f8ee11a8a0b8c6ed4ee58e721cc414483829dbf3b7c17082ed1a4d3b8e39c873103620e02770ce011dbf34e41738dce9dbb019476dc06904593b661a8815303293b5e024813897973b5c5e5802f006630ca5e5ced717c200e45e54ed7806200dc01e8bcc9dab3b54651844d1d853b56227844b193d) (ReplayFast.packedGroup 6 0x732875c73b0d521abc7db852aa1d31cec7a38338a1cf055c19a50e58906438e4168858a1c3032c1cf8faca1bf0cd435482daa1bb0abc7b550db910e19ca86cc10305a9435e0af84f0a1ab055427850d3a08a402a868c0d701aa279a867c3cb079214a2866c69d063d432e3da8830a033406407750c9914e073a863c7af100143163fd87daa083068436e9041039d430e3d087b2a183062c09a50bf80ae17947b250bd914e1c0285dc1a30a2542e63b585aaa0df121424185e320de109285bc1a506d542d614380570ede1f5a859c60721631dac40950af8de60a2c1c15079876e41e2856c04500c200aa855cfe1201542a60a98192a14f06cc2af81faa12f0a2484b5065a0ca120a852c2810705428e08d81caa14308f40fd509f9096215284ec0d701d9426e3219066a13320f44298594a12f0b340155095835a06bc01550939e1e1eda848c87d0ce5423e329871aa11b06c47d7508b8b2a400c0b9477783561b8c3bb50898e661cec38c50878f1621e2842c28f053d420e3af86eb0e31420620c882b090541fe353874ca0fb106483dc661090541e6377838120ef1a1c3a650758cc20a9a839c60720e31dac3df506f904a1ee2836c631051d41ae3798382a0d31ba42ae8718a0cf035432f8f42a0cb40640765047871a411a831c55120c31d54805505f85023e62795c5871e55417609481230055416e27c8f80885306cc2145021a04219ca82cc595200605c282bc7c7103141567888594a0a703b47cc90519f0e1e32827c225031d413612085a4a097037424250498dea14ba823c6dd0aa21d54822c85510f61c02821c1530671409e32e9026a0831c0c453c7b1114d40fe0e79015a02a03b281ec1ab0a2940ee10b8225032140e60a9833a9ef33de40e75037836614b281ac65d090510a6214852ca067174412e90319ec21922815d02b090540be7c382a6a05b221c33a4723837a1bd4296467782360732338c6770e4619c2815c41708f940a642d87e0a04f035c24150259e1e03ba811c1cf1f06402a810d01b0b29407e0d186db094a144a80ed00b2037216c443501990561e3280bc6610551405678787aca0271b6c2895011844a065a7f0c87b10a93f268048fb19e2203ba7c5c8170f713e160a2816c9eeb1dcc429406180be01841164f658ede1ee2789cf1320113d5e10888689e8703b4339879711113c9e1f484f09e43035c0774eff8aa2402a77dc10f0d1a0b6a740c191116b003c00d81388f270edc3c9471d80921c72459c3c91f910b461dc82d0916315ec7a148af877a3d5a3bbc5350eed1dd61248774915708d47c248a180663d922c8c7590b21227e2be8fe091331124740489381363c82445c3b51f6122161de8f8a90bb15f47ba4851877e3c9a12dc24704b509561238254854f0ed4153428784960a1a142c24b0509109e1e08426909b0ee477d43df877e0f7a1f2c3bf07c90c861d9832084cb092413242638492098a154c3b505510a8e1da82a288470f04211432387660c8a155c3b505550a961da82a4857f093415f42bd849a0af2407c3c71dfd0f3e1de83ce87c30efc1f043e3877e0f8a1f3c3bf07cd14562be85148907160424147b5901e1ed2401c80f10051fd640787f48fc7203c3f147a7901e1e9a3cbc80f0f2d084642e82109073217441c47af90ba1eba417c85d105d203642e884c8f2b21743ca47a590ba1e92006c80d0019202e406880a8f8f20343e3478b901a1e2a3c1c80d0f051fa640687e88edf21443b7478990a21e22441c885110520b6442882c8fbf22143ef4837912620da3f5c8930fd52106449884090f7228444f484b9142212a41ac8a1106920a645088288ff722843fd48639156218a3b9c8ab0ee521264558848907b22ac41e482b915620aa3fcc8ab0ff11fb645587ec900f21ec40347f790f61fda3c3c88b0f0d218644c88608ecb22643b2472f91621cba456c8b50e5d22a6456872e90d322cc3974867915e1cba431c8a90e5d16ae43185aa90c321842d547bb90d216aa3dcc8670b5508463dc82108f6f1edc10847b58f7608423d9c7b504211dce3d98210801b1dcc006476f8ede00323b6c76d00191da63b4800c8ecb1d94006500f8dba1c02806c04d07ad0dbe1d8836e86d70ec41b5436d87620db2289c57d0a2513562bf84d489af15fc26b44858b021212212c3c1084910861e08420a01715ec2c8458d8af616322c7c57b0b1d21b61e2886c9ff316147fc4fdf876e3f7a09dc58502753f062c18fc09f43161c7d04fc784a23f1a7dac3b71f693efe1e58fbea01308ec2c94f9d8c423e727c4c3c91f113e3e3468f8e9ee30f247b8425d8ba209727a3c2531e8d3dae1d88f6a9ef70f247bd4f67877e3d9a76dc3b71db53c1e2b28f06892f162424b45278b0a149a21dc3c9087510d61e4843488670f242194f0384a63c0a19bc3b9066d0cee1dc833a867b0ee419e44b7879612da1c2c3b707090dfe1db837e86fb0edc1be426d849e09b2782c2511e090b5612982d485b3094c16c44bf879612fa25cc3cb097113ce2c384f289e3161c27844ef8b0e13ba19ac3b906690ce61dc833885bb094c16e42d784a60b5a16dc25305b50a3e128828e87f30f1c1fc4437879210da21cc3c9087112f61e584bc89d7161c27544ed8b0e13b22d2c5830b4914be2c2852e8a57161429545298b0a14a2296c5850a59)) (q (ReplayFast.packedGroup 6 0x10439c83b90e8e1b341388ab100b23d2c3e2878100f2058c7d28b548cfb2de433e8b20a2bf058c8af467d85be469417382eb05c619f28d7c00f003604da33ec041233e2e245df8b5f15ee2d542f182751562016433e83cf235e43045d651af83e207b45db844d15a946965788b4e95cb1efc3b59156856b467c15a8bbf23620b7c572806316f22e245588b21178a00d48328f4a95cb46c416f91ad15ca2de25c0c05902d201e2572c3b7077209b42dc82dd020645e48cf91af234a2e042628ae4a35f2e742628af2a34b0edc1dc826d0b720b7408180210bba16dc8bc82df234a2c3c2628adaa34b0ef4123804104b61ef43e287bf20ca1d9c40b876b235e0f3c30291a90c7610dc8d2886108fe129c1ef51ada33e2d045a18aff169a01048d6825aa363467c5c48b7915e22bfc5a680411dce46b68328b8784e22a6a5a9d0651dcd2bc61db83b915430b5c16a85b9003609b215ac2b516e22c6c5de804104e22ab45508ad1089e1dc44424aa180822a845c98441110a20643e3826f1e960b8c5a94aa1a33e2e1c02c804107722bc4773800f0f7a09b43b38aa095e3028c8cf8b8700b201041378ee716a61f143c0881700f222140b4844b019a2bc40f78bb0954316dc2ee8f7b08fe0f8a546c09301750ad654691ad056a2a661388a9c856b0ad41388aae856b0ad48d491a31542187454c4aa1856a46a455086790d0646928d4c2711545469602083b904e22a9477387c5102e0f3c225844f155646a45474aa180820ef4550824d23490ad602083bd15420934220861b235e0ad48d2d1a50f752a868cf83b90bba178c1368063154146be22080411e9628763e28817079d0ad61db83b9056a0acc50e4a9984e22a628d6ca8d04e22a52546d19f151946ae3b883cea353145c05184bd0872006c8d3c5b704d9419601a87c5102e2214227844120c946963e38ee6a0cb178c02c87bd0f8a1efc3b387810ed6214403c80770c0a08dc06b866920c9468e1db91658c6602b41474a8d876e0ebc5bc8b89151a2c845e283bd008201642f185d7167a19f4442844f08822b545cb80a322c919f61dc881910261e0c3e3876b00f2096c303816305be0d1c359835d16a9175e2f18059049a187477387bd0f8a1efc3b388610f021dac42883e50d061a0433e80790c0a181c32e91250eae211443440f7964e467c1db83b901ee16b42e385af0b62175c2ec826d00a2006400d8063051e0b745588b89177e2d3c5908bc5167a0efc2f1824d0066187477387bd0ece21841f2868309a23ecc5cf51a1a172181a8a3d0710c092e0e30e8860968f09cc5934a2f968e28ba5a5c01307ad2d1e1a28a4e95d72b0c57281c717092b7e13685b905b903de07b8b2695bb1734839825a9597226c03c4aa791363b9a548c58101ba084240ec81d0ed103de8cf83b707720f5c0078011002600b40268047009609b42db85b90bba1834147840715961d1c11384f11f660edc1dc82dd17060efc07b8af115222b6c56e8adf15d6173402c8247012603f48d08ee681ef2cdc1df8093154e03dc2038b1281ef01641db83b905ba091c5a587670eca0f9407b80f509a23ecc5a34b4b8f7a451c77382eb0b9a2d2a8d0c76f0f89467e1dc919d8bf601b41365109812a442405e519b8f8e095a8ccc5d72019465e04a91958f8a1e2405e5193890e3cea8c8c5171ee1463e04d86210849463604a80bca317165c2845189802600840665187887a46162cb8578a307113c1e751818fe61e940b6517f877245f64e2834512c945ee23d83d6a2f30edc1dc9177821e1a3416e51758c4e19528b9c04b07ad459e12a9167017500160018005050e1f9c15e517184f60c0a8b7ca73068a289a8b6c7e3115945ae04980bca2d30d847d3c61d1f4d459e3c387c0a2cb18cc147516383de3b5a8b0c7390e8e1b2a8afc6b306b945762f1915b80b20f928acc7390e8e1b328abc5e31f51455626c8fb6a2a7041409b51518c2a1b328a7c65f0ce545361d886dd10c5452e25984f29d4b0f2c47b88fb11fe240c25284190a763a9283bc68b20ed452636e8702a28f00f412a5145848205542d2873309e141ee06e907aa287113c678514182aa0642831c5370db61d5411a9063071e4112872c23b01ae43942ca513f80f2226c7a5513d847205b43d088570b2944ee0de86f50a55434e3aa90d2a2731d8436751378ec244b289ac1a122671b741b5513187423eba897c7550a6e402a896c23f0b4944ae11d909ca25308ec2ca51278d3a05341905125828a1a5426a51238ab24102890c2ad060d447e7f08706a0830e3482047f58fea217a88ecf0b00560b0c19c511b858e0e0288cc65d0ce51eb644187aca22f0d140a18697064144560af84f292bf14dc4af51138d2a1aea888c1ad03e9443e63f88991cd2113c758510d821a0424116510b9d56328c2218e7a9dab3b5473b4a2d8286051451650598eb208e482c51098a8a1092883c1b1073607d27d1c6db0a7a3e8a882c3b7036208b2881c1b1070543360a690cca2030b7c86c8edea1ff013409b50b3a1660f3a846c3a3211943f60d88fb4a18b3e64862836ea1f715ac87cc23f1f591f560d1853f0fa943de11987530172426a848c86321213de611987950f5e3de287ac0d70466418c879cf1101d9424e84980ec9eeb15ec0a28f750b2943c602b8264a1df08d483150eda18e) (q (ReplayFast.packedGroup 6 0x3dc235845908de11b44b18063006611ec123843d164e467c1db83b922f22bc416f825b0f7a1f1440d8789151e470416e80f30042006c13685b7051e288c54c83c1012a1dbc05e805915d52a664b180f7087a11b4237845908d645e4031803308f62c9c57882df04b61ef440d83b707722a3c16e8021003609b42db828f144647043e28789166a2e4456f8ae6951f258c031803308f62c9c57882df04b61ef440d917901ee11ac22c846f08da10f41db83b90b7219e42dd826d00320a3c5118a99151e2e5a54ccb9d172a2ecc59d80950c421432547c9630f8221d43e287890f7a206c031803308f6173412380f7087a2c9c8cf83c10c360254212864910c202f42a285e31709288e5698ac9158e2b3c55d861b01361432031cb2707722b0c5478a99238216e4136806314452a664b18039007a010407b8ae108de2ada547cb2715862bc416f917908f6258c07b843d04b61ef440d8a9908de11642358a9b153a09c45528a8f15462aac04a850d8a1a109254ec61b23512a6e07b8a9908d611bc2368b2715862bc416f896308f6096c3e28789153610f454e8aaf15a62ecc56fc1c722d52b0e2eb8b87164d2abe2eb8b2707722d345578af300c647042dc826c9537175c59383b7077216dc2dd826d0036018c16e8a9a953b175c59383b707722d3459d8aaf051e018c0108ade8baf03dc583846f162e2c1c54e896308f6173407b843d164e467c22c846b1dce175c3de87c50f822b0c5bf8b8510361e2443a8b3696b7109405e85451e79175e5938271162e2a744b1847b0b9a3b9c2eb8a8f0f8221d43e287890f7a206c07b8b0708d6116454e896308f6173421e8aab15462cde79e861b2211175e4b18a9d08f6173477387c110ea1ef43b385e3077e03dc583846b08b22c5c1d7805907ca15fc2eb8b6f174a2e3c59b8f3d05221bf45ad4b6f880e2c1a58bcb17160e101c5d34b17960e11b407b4b07960e2a744b1847b0b9a091c593919f075e2c5c0388ee70f7a1f143df87670f02205c3b58ab915162d9455f91cb077e178c8d991c307ca01dc3038237028a1d9407280f901fa1ed44239124962f2a7454cc96308f617347738a9d12c611ec2e680f7087a1f1440b83cf15322c9a583ca9d164e2c1c54c809988f62c9c8cf8b650bc62a2c05889630b9a03dc21e83af00b23b9c3de87c50ece206c3c083e507c646cc03b8237028a035c23a845f08e62dd45b38b6f2126186c288809908492c1e54e896308f61734773896308f6173407b8a1d887a2872556d05704b52a7659382711447258c0198039008203dc54e846f151d11ee5938271168e2ab4511847b162e2dc455c88190f8e2c1c4b14b17944611bc07b447b92c62d1c07b8bbf0ba211ec5de4a23968e288c5de8b17168e03dc2368bbe962f2d1c5118bbd12c62ab40198ee7168e03dc3e28817157211b45b84b13812a108a55cc963006603dc21e83ce94472d1c5688963155a00cc07b843d0ba2288c55c8b93012a2c4c3de87c50f82206c3c4881710ea109405e86490a8a2ec423583cf16e12c4e4b18b0f8ba22c1e0198ee695732d1c511896315a21744556803301ee10f48d18b391dce024c3de87c50f821f4c3c48875050a02ec32386490cbe1d4c79a888a9447187430d8b3923462e4a4b1cb2704e2258c5118a95005e2ae2002c3610009258e4b18a2301ee47245834b0d961a00d40178abe961b2a7401d8a8e9447288c58980f7160f11bc5834b018bc61812511d15715722c7407b8b13160e10f45a38b1b164e467c58591cd15f6187422c8b0d04421d04235852d162e024c12585c90bc60ee4138826f152a2c0402c8b0f0ef61e144358873236645ac3038f3d068a15145114b0f877e1d9c430876507ca19e425580f309a212fc58751cd968e2c6c2e48b13160e03dc21e91a3161a02542358b1705222c0c0e486fd210f02f48438f3ca3972a7402c8b64a2af2c4c07b846d160d1f5e3eb878922d52c4e5a38b1b0b9603dc21e8b27233e09c41e788130ed620643c188110ece2c2c54a80590bc6455c8d983e50d66058c2688b13093e142207bcb2704e603da8e4c041006a2a528e3c5bb051d47160f780cca387024c04a8b2f23462d9a13ac81f0f7103de07b8275177f2efc2e685cb160d2efe5b885d3163509d613a8bbea34b1fbc3d9519b86b21b328bfc5b70ca92e26416884295cb0c248e0830284eb2c9c07b8b210cfa09d420dd19b10e109d613a841a92c709c4593441b81ee2de215ac0fd0ec909d6593919f17122c9c07b8b21008219f47a587c5102e0f3c3de8767077a091c2f18ae50c0a45fc08884c5056a0cfc13a841b00b22ac220dc75707c60f9432e86952226225c422882f09aa08340a4848308361dba15ac757164e03dc8d282b50c6e089c10c83b9238609b4028806307c60f940c7865d0d2a19cc440887d10823e1c26a9125041a05341548962a38716b42db8655074e0c228bfcb2701ee0ad433e8b2115ca178c0208f4b0f8a1e043de87670c6e45fc1388ab0a3830edc1dc91bf82060b728bfc75700b246cc03b83e307ca058c11b865d237245fc8dec145222646ee79f816ca373453c3ec888aa36f06240f78132a34b469459051b588fe12828d2c67d233e2e245bc8bbf234a09d48da86b315cb01045728f4aa36b01041dc835d02c63d2c3e28781156246ce02c8078a34b) (ReplayFast.packedGroup 6 0x1d648894b4b8b622d2a84cc75904724264892514788e612825cfc81f0f892e060188b8084531cdc2c185870e8a08a45cf513f80662cb2858d1471e953c960f785709e27022c0cb4bb18bc617945954b9f8d9a14225c1c03300ae2a9e553807896d71f243bd4b1f8206012409b4b198f062082588c03300ae44fa584c04b1e492bf611d8f1290ef092c2e48b828fd303f434187e88ee31dc45b5887695eb072405e487795f22c7c57a8771178621dc58c8afd17622c2257ecb7509822c4243bcf1f15fa2e7c43b8b089793116c2504877889e00ec2e483cf0c3a024c227803b10ed2e6e8588fa8963f2c7c57acaf517362f2279ec05711412e6e8c88771087a00e45e185cd08b22e6c3e28817079e2df25cdc03923912bd65b58770952f040c09848778b0616148e14771a35216142c1877117922e6c2248af5012a186c5e185c91e7a1bdc32488770f1202f40e08571236e472c54b4f3da3521dc45e48bc30b922bd45cd80950c3611248db91cb0b0616142b78a9788d62c2479e8a9708262c528dbc5830b0a1f143e08789236d472e5e18bc915ea47262e48ee6a387206440a878b236f21d405e864921f707045d34f3d978646a43b88bc90892186c04a8af50b92160c2c28885115e206437b878b1e792bd601c802f00762c242058a9695d317943024771a3522ba45928039178617347c78b7d0ee22e6c22183ce95df43ec05e4ae9a3522ba45778ae300762f0c2e58443079e46442388af5012a205443a85830b0a46dc0e085730dee2a3a8dbcae300762f0c2e58ba5974a0f3a5b2c5830436088c2c28b64895b1d942568860a35346a457c4aef880e2bba8d4d1a92363101c5d751ad83163ef28d4cb7517462eec2608b7ca197432c2414b8da0aa03ba595c5870b122cac7fa8b8ca33f040c16d51918b061624250517ba03619ca8bcc0391dcd455e35b889110cd445602e85e907c5442602585d922f511e6025886d08f143ee0e08134a1b7051411c875520eb40148054f419e8210925d2c8190f1602f223cc73f0e6e160c2c284790ade2e942b84f8f88ee3d4e2ec900c9e7b15cc0e080bc96cb15c45b281f4897f16ec25f4f1f8b0a16245dbc0ad0c6610ea5b5c45d16d52e7e2308b9e976311645cf4ba78dee15ca5d2c1f30e292e7e2c28589086a10cc0088b9d8b5e0f5a4c4c103026d261e19c833b058a261613485c492b325644c489850aa2261a4c4c5390a8a26225cbc0dd20e92e4e39f8737201a07c42ec8714971f08d45bf900a970f1d6c8048b7fa03619d23b6c7870ed92dd62c3858516e3041425c4b6f87963e3a5b5c5850b122d9e313843296cb160c2c287110add2d6e3aa870696a71d7c2b5912c969b1bd40de838296930e344b94b478af615242c8895f9fb21aea4adc39d1f6925664ac895f12b52d161a8833a968342c43024b3d9dc20b62131c05d04c5143604a84470a192cee15e87e71f4d2cde1af8fa6966b1e247a94b2f8dd2149a596c5cd1dcd2c9e3138436962f18cc21c4b07878603ec048876495ef06340bf822c95e715bc0d9857895e315bc2bc8aeb836614ba573c5e500ae098a55fc0950c362afa570c5e300b20f8a211c61b08452b7e2f290f09593178c3034ac38b2e3b4255fc44908452af639d87330e292aee35791149573025430d84491e3e108a55bc3a321f52abe01c803317a52aae14481b906f92a8e07e82e7057a2a8c7a54aa58ba601047a54aa38fca1ef2511ca2305322b5254ec44115a52a6e3e38a998ba601047734a2394462d7a548ca9110d1288e5118ad4951f110430d864894472c8404c8307169e288c1498b3c94470b9c5114a8b86c227ca511c361076e27ca4b1c3610729202623491908fd30af43f487ba8dab0e547b3881f1011175e1dc89ec81330264590447b8f92098a04cc0990ba62de204cc47b16f2026457b4481874a0c2223dcb7915aa040c8bc847b00922e7c2608bad236e2eda23dc3b9076e436416f810322f2018c558805700823d2c3e2878100922e7c2608bb703de1b5409943af8c863d0a12cc06304be09fa07bc05700f102668bc84c5173d018e593896308f6173403180331446096407b8af105be096c3e288171572026455f40f784b2288c2eb896308f6173407b8b27157a11d48d682df2361096651180630bae258c23d85cd01ee2c9c8cf83af1516468c22e848116862d345a08b2d20ca0962240c0f7075e2a2c22e91a31446258c031803300e211ec2e68247164e467c8bc8af105be096c3de87c50ece205c55c8b652396470c5ba8b6b165e0efc2f183e50ede18742404a8b9446258c03180330bae11ec2e680f7087a2c9c5b38b45110a2bc440c82df0f8e096a1d7ca2312c6018c01985d708f61734593919f012a0ebc5458b43169a2d4c5a04a8b8782288c4b18063006601c423d85cd048e2c9c8cf917915e20b7c12d87bd0f8a1d9c40b8ab916ca472c5ba8b6b0bc60f943b2861b090312ac43043af812a0f04511896300c600cc03885d708f617341238b47164e467c1d786370cfa096c3de87c50f7e1d9c3c088170ed62ae45a08b651516472c8bc85e307ca0f8c8d9876500ee18143038b6b02921974240823701f61d5c10890da9447258c03180330bae11ec2e680f7087a11b4237845908d6288c5a68abd168a2d2430d80951dce1ef43e287c110361e2443a8b5a9447)))) (q (q (ReplayFast.packedGroup 6 0x448a97ec2e91b9d4bee53a89a5071a28fa97cd1e705a132ee94f8cbaa5ef17946c652f592fa08c44d152f3a19a0abc51e4ca9995217cc20a52f18b5e199a977c5cf24154896502922513d94b863a5873d0e921cd497052ed8c5610da975c09f013a08b2974c00f0022038a973c10b06e20b52972c2af21994b8e27e90d4a5c33eec13652cb9e124b2c0154f83846a3e0a96fc91711f623fc46a88ef0ea2160434a92b0a44b08d4912495b8582256c10e8338a5bb18ac7bd52db804204ca96cc549134548161a29204a5af09441298901245623b2962d2c50f3949c62a59270a5ab04f419e52d385fe401a952c1450d2a0d1c95252d18a8a2922902c7510462046c8dd439b87360b2490252cf80b2135a966d1f70fda422a83ac75520e94b2e092818ea59312bc34752c7969a15c2962c1a30ee54b0e2dc85bb0ccd46ee0a18697237548d63aa81190aa248d295ec73d0e860b3c95e833ca58320041b552838aae4a0a95fc3ff09e540160a190048fd309343f45075847204742a49074a57b08741c24b4784722d1a95dc04902614ae61608380a56f093c12983368d7b3f6435e52358462402c42b88550f421eac91a816ca56b1cf439a83a90e294ace89284cb106a20fa958d14d0dba0e34957c89d0e014ab62bf901f0db6212c45450eda26a0e340d090eca557386c2cb8e1ea55300cc7b1913ea3af19948eb52a785920e02801c54b0236163c801816aa547057c9518aba98f3390c63c8e30a54b04748dd52a38d1a0cf2918d23111194a860248132a3371cd43a1919aa53f0f2c1e384eaa53b094c1e5868d0b89014e0298076a5370b1419c50058472046c8028fd6a5331b8c0d58512a28717447734cbb9e1a13c2390ccb91976110466146c19a02450c61c46bd8d821c8435e5297801e09b294ac1b309794a4e0d981f6a523038c116528f846a248a946c45119014a2e7d9852ea51314bc943c21d09e54a1611c814324e14a0e38081cd914e0732940c751248549fe2cb86caa17342e4580527d869649ba93dc565206d1db63b680bca37746ec35d527982323e0a93bc7590b2949d642b8837099549ce010801b01c549c6802858ea4df0b047a650ab82be0cf27c1c38f1f052d6e8558b5aa23f1d6488f526d829a135288fc55121de0e3c88f4fe39fc6402a8f1d1e31ae149ae02c915d16332c6403b420184022fc2934c11902d9098e90a8262a4cf1d542a4900aa4cb0b041835263894a1352930c34b0611497e2098b52a4bb13d486b525b843a0cf292cc14323ed1da63be8768a4af14b429381b71f65495634a84d6a4a71d6c2ca5251828605b2927c53b14c949363ad858ca3cb47946ab43218fde0c82925c15d04d949262f18adca48f1f440b0524586ee08b2921c5530e0d49061f48666a187430c0b6523f9de631b4632844118cd48f60de81b509793cfe019913f00b23d8a0b8c1711e7e1aea91dc15f067511ee23d87bca35701048d5502b880e2d4a759cf1101d1098e2f48262966b3acc65684431d092a3642d882f0b1a165429882052055208e22c846b0a59080e01c8b35151908065f382eb1801074e411842483a3074410081d282e71cf439a871482df05cc101816ea473068408f8fe8a46f06847f45235840e07327c1c55121de3e0c0e95233925a0d0c49452318fda449a917c97f068e29ca6aecd51189e110c6ae522d8ac21c4a915c1bd070948369068d5d1aa210fc6b54f8d9f1a01f2914c44b1889489e08e8d02946305140a18a30a44b1a5c5a3522384721a5c4afc75912be1652910c7510d75487e34b81431ead48763ac921b8472165290cc5310e25485e2208884a42b1f3c40f8f66a42700c45f65211823a05b2907c10305b122c60d088b08f9b1e1c3e6520da41a35342228d48a41b11042258d5aa41700d403b92099f1a2212903cfd90b2948160d8838098e731cc2208c70a3fb47f46a48449188947f62278441189131e62218c789d6f3a2475b844319612dae5b5807696832d041e7508b911a1aea38ec24f0e391fa61e187e895471a0c5514f758472422a2e0c2391ee90b462e082d0915f173c45751eb8d4e47f28dbc533236d2bd60498af4968f1d445a3467d977e19f2832c5cf20c946e632f91b88bd717ac8f551e1821647828eec23523b9475611d91d4972715b45c94a8f8b9e2a3a83ec0dd20f9407e29f901e8b2315ec2c852038ba6480a8f3c15b23cd2d160a98b44955f0104557514b8d4e452a8a2c4f9228944d61c69134a14f08fc853505b8482416a214c56308513c1e2c28f06a40701041e752018b962212142c0930c3a0a128ffc517087147f62e185c11e1a00ac1f884f0a3f71f4409c51f9808a062409b50d78d5e435a8fbc697063d47d680590e3090947ce3ad8643223e43ba8f8c4730042004c0f480cca3df06cc29551ed843a08540fb51eb8c4617542e251e980ce08b28f3c267067533468f38cd105ce32f28f3c2f305d234928f2cdeb05d633da8f1cdf705d634228f0c2230442477e83b82daa3bb14e48054e3fa3ba112c2208e3ea3bb38b42228e2692bb04744ae51dba3b6047c08d8968a3b7255408e898ea3b318cc056856d0aca10e28ebc6630b89475606a90f32011474e06b865d0909474622d91cf8156147c21c51cd8e6a1cf438951cb8eba1b2a8e4c5352011470e32e8b86a36f227c84f858ea353) (ReplayFast.packedGroup 6 0x173489f9071159111ee23d8ee6a0470d0c15786970dba408c4469220a0471fb43fc9022a85306cc11f855f03f1509e29e889e963f432c0d88fad163e07e285dc53f2175509606a9092a8471a8c2755421909620fa962d2c502d9507e2ae813aa82706eca09541d814e10daa0dc155283308f40c850c9a1921c02a0ac1bd209212eca0a5417837a505637a8380a17b1a8c27d8f268cef155c85e8676a82706dc0155411844a13ca824c1bd2091503e37686f10b894b6e00892daa81b18943138526a8171d7c38b5409803604caa03c7c724f550162c0857d0c361082a01c76722b9500602c83e0a7ff1f4c04b8287034a1d9215dc6830575423e2b6908ea7fb006c13382d4a7f7186c21253f990421f1c89f53f789fe01f29e5c0dd27954fd61dc86a50e994fce43186fb0ce52c5e0568b1687530ea438d4edd9dba09b29f8c6ab09e14fbe83b82d6a7db1a24342874ca7d71a9c3a6868909e54fa622692008fab0abc3ea53e78db614f437f50458eaa152436e90450b19405e06e90169ebf046c0b68f5f09a94f96350869f0b894f8e32f888aa67f192c99f53e18d2a1afa92ac3552071183e0a292548c13182430753df8e7613ec8e553dd8eb644a29edc27d0da1183e3078f7ea7b31d7438944b58eae44a442b88591122220c35b872b0ce901f635184f080f712d4297400180fa000403d53d78c4e10ea9eac5f70e994f4e7cf81f6a7a31d8428285a49d83130476053cf8ea629da9e6c3511ded1f6632f86730fb20aa29e5c66120f62e3c154516d8b020ed4330916d05514f260a9818e8f3300f47a5879902414e969d28e86a11f0eac84753c78c5e10ca9e2c35120854f0e1d3871aa7832e5c83d8b8f905e1f82336c75b171d145620c865d0ea6190c2a086db0cda221c406882f0a2a082424153bf89123cea9dec5d908da19529ddc5d908ee19529d9c3c72765446e0569165223600aa9dcc99f146e0e3452d53b78eb61d5453a538385124e0a9cfc62d273d35be2e98d6e9cb318dc72c53218eb24c829b8c6eb26e14d3e11b934ea61f1d5c987529b8d524a6a92cc34524b14a8e35792a2a097198482553b58066096a93dc5d122f10e6e377839aa4771ba493d514b8d5e48ea87ec1592295432e1d190fc895b0f0c2564ea58b02432a641c3c91d491c0e3818c8299531c0c65441c5838a37f29bbd37724a54ece2f985c4a0af415c12e53b19cee327c2218ea8a2cf00e48b353af8a3606fa9d6c0a906ee042c0df53ab9c564e3c69f53a987d2435a9d3c04710d94e9676084c51a114e8e21885709a7b34f4621538383724d2a926d383198945ee3ad917b249940763ad901d0ce54e861608fdea73f17d4333539d8b9a01647b15271846a046c938539b805e4e6622788aea72f17cc2468666a70300549c0539586c22a8a69ecd3b088634f2611c4c118452dae02b8b6aa72701747b2489b913609529c8c05700b2343a9c7caa5271b415c901538b86124dac18153898b9a3b4a6b7c5cf0b9635ba9c3c5cd0ba2174c7424e199c1e131470c538597ce30542628c22a70713146b15381804e094c0998306a6ff015c7b1537d8ba23d8e0198f631e95124e2498f7c99e333c40b48e06a6f73c240cb4f8d910a00d47c64c5580b2015c62a4d9180b2015c6c853398d1a4ce28b3c09322cd2f9601e8be4a6f317447a54e598b9e0662556cc0b1cb2350c7188035155a48029bbc75b16fd4dd6208827ea6e713f47c04a21868a28829b8c39d070546ee1a291baa5eb4c2497a536fa21a12e28d5c5d323554db6926901ba03619c29b5c103026540863ad9020a14708c485153698e6a1d0c36653678bca2b724c3c34b256e261a4c2c34b256e057c91d929b13091c0e1e383c50829073636e81a1039a1c0a22ac455248320a442a50c78be649023eac3891ed6431c3ea535d95d615ba903c759240e46a298dd35d127d47de10e8225015e3c22887c62b091210ca3a4c74b0e9218b4147931b014a08b2811d1f7040e0daa736c23b204531fe65284491d59226663f910f113211442268e6ca6cb0e2c51a4fe19fc23eaa811c0b90a9e408a9b1c93f071e24a29b0cefb15754d7e02e82648cef155c33b4eff8ea23bfa9aec923071a24ba91ac347246945263219148a6b708542d2535987d213ca9abc389071626a29aac55f206d279606b80d513c94d4e3ef87f0a5a34b44528535189f2064a561cac31d954d3e1188922a69b188c32a534b87320e0a9a4ca05068628aa9a3c6db14754d164ee89bd0716272a9a1c1b1073e0e029a0c38b147d4cfe32785c4a61b21ec37f4fff8e961d249868fff04d94cf608e84caa6773acc8055339821e12f299bc55d0e254cd64949333927a0d1c48f5233a46624f2998c12b1f714cbe1d2812b06114cb649e891f068a24b21fac3f500dd4cae4e7864313b94ca600a802301994c9e1f6806ea64b18744575323874a049c0fa52898e7a1d0c94453218ea229c298fc39905822aaa98ec2c506054c6e0549304a633268c51e838d14e14c5e0828132a62b31d471e84431c554c4e4fd89f3113e27f2988ca01147e0e244d2489386c2224a987c75914d9257608f895ca61b01a4970530b80ee363602c80571b194c2611a823912a94c1e8f3911ca60b18b41475303a0ca44fa980d22f14014bc62d692f0a5ff007400c800f04ce3c2c03751238c86)) (q (ReplayFast.packedGroup 6 0x165c765455b91ee1bdc48785b30c86126c46a94d7120615041e48eb10832127447d449b893608cc461449ba9a6391c489875129a2537ca7088dd076a38bca71890b29ce22a43fd9135055a22b40d0909f07920f2c3da94e511fe05140a688d111d6126c481855b0a4e1cec9e2449b91ba0ed472389131c5e1d44a6894df29c2538c48594e7115a534c0d0909f0f6a126ca72835f03821bdc2a292de8937538c485849b29bd539e2c0849b11f5534ea71890b29ce08c446894e911fe0554a6954e99c8e244c3a894e111ba0ed471783cb079223bc82492ad1205539ea6883cb079223bc82489030346391c48987511c5e23741da94e10afa22b4a71890b213e1ed4a7292ad11fd539609e83c707962aeca6988eb02862342a68c3c907961b74a6854e3a9c2391c48987511c5e23741da83c9079615ec11a85512016214c42d8869229a5342a70c8dd0cbe243a84fc8dd01aa230a723d4e11216154411a83c90796391c82488ef071a1b748694e47a9c2242c481901f1c8e23fa80fc551046a1d5480f909f2015538624f94df91ee243c46e90f7118553762ae9282a9b70f141e4847d113223daa6cc23b2039534e1e383cb09f213b2a67c7590b194a7e0d19470a5070f241e58b2ea08f19748105041a08e43ba723c4fb0d464a7a717c3c707961a5c34a88eb157623fa64bd0cf1205325616083029907047c9414ac59c8e394c2608e2e8a2b23dc46188fb121e009400b83c90796145464b8c8311aa033456289030dd215742934ac5918602e432e80d7078e0f241e584190346534c2a18c95158a3a944688597027a051427688fe99072d4ca6b856b09ea320a64bc8f711f6243c48b85b30ea6190ca6c88f71186009400b83c90796235406685590172410464b88ef0832533aa6cc90f0c8623ec1e494d7120610642a08eb10b2e3aaa28ac3c5078e08cc11b88d511a2022c281841516a617fc48b85151206535e2af90cea9ab055427e84eca7a309049e854d39186009400b83c91f8a127c281856b11ee033446a84190172324aa68c8ef0db6533e8248902a99b087410a81f8a997131467e54c9819611f2867c1b3219d531e8959051172d53161a99448a55f1b6c80f875110924abaa61c1ad024e07e2854c689096d0d561aa90a89dff190c80e47f584723bfc3fa9258a3fb08f48824d5da3fa3572949c23d252553062ab89aca97f354c70782f119e952f6009801103be06faa5dd47d198a0ba469354b98e9a1484a4554b78e1a1c243a654b5890e2c9aa59c39f1ff952c624792e89fc708d429c8fe295a32ef42278ad0972b113c2218b948c47188c312874ca5234bac9485235871e48d2a57c2ed1ca152b6328864d0b8952ae2a48b5aa9530e940fe5245865a4912369c6a50eba1b4aa53ca2712fe0d045004cbd9a9635842628cbca23745941cc911aa70f4e1c6b78d510b92353aa52c983071625caa51c38f148552862fb86a307f1527e35184eea93b00fc1e744b3878e0fbc0ac84ef09661712a4dc5cb0bca2d02a4cc0bf25b5525e2339174a92b3bec7a6544b82aa1a8c27f84eea1771b7c85d45938346164a93bd0e327b93e5611d927697131a540a2865d01ae120c5c484d48cdf1bfc7ca866ea1571abc8554b9b973648026f1d44b1aa5377628b93388faf1f5c7d34bfba92e520c227949517f611446f0843d1042526420883ff0b2e378c6ee91b515c15266a41844f1bbd525e22794830f8e49ec6915495889e520ca4a5491a21a145c9b7948109ba16eca4844ab80b20f0c3b3876509564572a4ac4131bbd524e2fd826f1e9a09b2a48d1d10459523e317851d087152368b282910701522e9f684bca913029c2458434a90f14749e354858a3e07642b85483880e37ca9fcd3f915c151fe205947ea903145c25e547f880e2ff2a3ed47d05d60bcc6ed547d99de0b9c66954078a0e510a789c24102a60d4478952558d4a49528d2c143234a4962833c2330172419a79ac65f1e6a3e629b0d3611e99164e11a85390b26427c28948798c92501c43c547b931e4d5c4cd5479819607eaa3bc0950392111c05e54758baa19528b4d16905ce1f4c3de825ca38b012405191c4a8e716ec25e507f8b0e41fa800d07705b90ebe3a983ae89d316c432a420589d20fe2078c7d1026e04e40bc900081d703ac10280f0a8e30ecc0a187b4a8df08641138190a8db08741c04835a016133c41a8854a033035c80c91d2a8d70ffc24b52a78dde4a9a8a4c7532291406e80d9008a8d311c432a50238716408a817c205205e21f27bbc1b30aca3ddc14e81faa8cf1a9436954658cbe2dfe3ad8b7f27b9518e28c84b6a8c3386466e545fa6722aeaa2ec8f711e600aa15dc0fd0575516e2e68256a8b34bc49a654578c4e10e2a2ac975143e0d044fb54538c1618442e254518e760e02923d2470459513e128829ea89b4ce4181544b9bce0bac67a45bd8b9635c22d9c5bd0b661952a24c6a506710b0e1618334a88f42540fa54458a06510e0458194a883165c44c543f9f4e1f4c3de927aa87b0e3451a543b876e0ee417d82d4a8731f4402291fb026e07647a44ebb9a0239ec2628ebaa86f4cfc38a54358c3a1922a19c24b01261d929c9c249272550c621e84a0a85f174c0208ee70f8a205c1e7843d23212d6e3aa8b5aa85b334c2628deea85717648ba446588ca012e02580cca0e3) (q (ReplayFast.packedGroup 6 0x40f67ee88cc9aeb08d44694c5d8eb62432629c8ed0342234a5fcc8d30a9e23ca485c8d901aa0ed4129824f18a6317418c90928eeb094c12882611fbe23b2130c26112290db60198adc84c32fe446c825304a22304486865f1aea09840cd837d11da06840d588d312020db414f90a70c6e1dd2130cbf91aea24343a988d90cbe230406a8da3076a094c127826111d242aca73835111fa2444466857f0d2a05147ab426197f235d4486875311b2197c46080d51b460ed413088e106ae0d64466891102861a5c90f890b0af623e424e890684c32fe46ba890d0ea623046d1827b04f20984469838f190509863a98da31172236412894db06da23b414f838b0c6e09843ff8dd79106453a6bac8c1261a08dc46988cd29b60d441ab835b11da23a4470902312212fe61298bf91ae9368e36b86db0dba4b5a6bacedf11c12fe61298302863b0c741084775a07a241a1b6c75311b202c4065909b11e50a0e1b5877506d9098646c8253048a093c12882af1b4634846ba8dd706d62fe41418261227e00cc9ff87bca9cf094c1278353116d539648382391199538e22194e1807645aa002c683000a2a8aa6fc637053d1dd61418774a9af04dc0fe436586ca218a9fbc15527ed420612794d686370da418c831b1ead40f62a4901c8b7f140489b45418dba150420c903c8b6b24342df8023086e42042da88c111a602e411988f90cba035c1d78914a103230446980b9046623e432e80d701da2404840878c8b6b16d400a855d07ae2262a10d421113d390e34e8e42a9bb094c12883a11fbd536e1298251073e16caa6bc35b0c2a09faa27c6530196513a9afc1bd26bd1c1e1298251073a3f7a382c7070e3e1c12a69c1430f421fbc0b692592243044489054d181463d3aa36c7430e6a1b2aa20c6a10bf9501e1488384a72717a49c953f3806a22ba9e2c53f0aae152c54353b1871a28129d0c235046624e29afc25304a21bd41c2530d8466230296fc52f0a521ba42bc52cda1d2149a64bc69d192d4b16140928381620a7a867c65f219d485e39886cca4131d743664b8d81ae2e32885c6430fb143ce2809138a19f097c15450bb8732325284fc6a506753f8e3ac869702864b32735c7331cd51c662be8718956f0e7464a4029806a00a238cc11b25890a5e375875f074615ac55b908d052e1c627d8c6970686488275bc6951d67129426a820720252d1e34b8b469d633be46354e6b8e761c5a72ace7f190a111c7354c999d6e326473784491911391e11b91ba968f0d145a34e43992e5084a13490b8b02242a71fce3f1c8638c421f8e54829305243b4c76900f138be3ab9066992f12949364c93819e03b2477c0d711dd2ae673680b905de22aa548c23b1f61245e1ab932e922751041e3490f871a3faa0d3c1a72025242e3308a9092074c3442a48ff8ec2169215ec683057923ee1ad940691ef1d6c32e886910b64772477c419206923ae2218e4491cb068c7f148dd8172475246ac0950c420a1a461c2230e9922de35283368fcf1f2401242bd81fa0d8415e87e71f3916ce0d8837c884f003441384268a1b206c286451584763acc2c743cb85e6340a1e3d10b078e399c2248c8087934ec41e48e67088e32021e3c441078d0f2621f844d19250f1e2278c92878b0b0419b83350e7651b21ddc5e31735073e2e79216829b110c7564029a41201e2012c5e926bd007e73e8d03098a3af200bc0171216127c00b81cf1215005e1e28917029a4a0c48183bb0162243c46e88c30052007c012801723aa14d429c945d019623520a6c3bb0162243c46188dd0a6205348ea890a8777230c1e289170776242c1e583c70ace15ac47d43c787960f1448b83bb12161d7c46183c70792536c2d988f701720a6c46a85151dd6125c3fdc73d0e2d16cea6d83c50ca6245a1e5c3bb12160534a6d83c5122e194c0e7c49d0a2905361e2891729ba240c2be890f11ba230c06a83b50a6215ac46a8233034603b4849878d0f1e53947c388490f5623fc7cc81cb039e227c0a68281023e0e1c47788eb274223921ddc90f118623742d9853123aa230c1e2891707960eec4818f070ac223ea1ddc8c3121e08ec46e865f0a6240743fd9009078a2e1c2e48ab910a63e1c44585e51f3218744248917116e0eec489843d0ada3d7446a86df10b9244e28588dd121e230c298900910a63e1c7cc82810b160f1448b88f70ae21ddc84688ee91f723dc05c88d48b67243c1e289172506536c48186370a6616ca3fdc8c30476243c3ad88dd0cbe03541e28917116e00a400f80250776005c298901d20122e1c8fa885310b217242f18f87105621247878f99206a03bc0498621089200bc7ae945d0c9215b42b0887311aa240c25590ba8ab7035424dc23b01d90f161e2855b1216126c46a85310a6e325a1e2c7fb0c6e156c485875511ba0f1447d44ad816203b21e2c55b12161d54a6888c30476402c42a887b0e0221644418f0f10a63e1c46e80d50ff615ec24d88d5076a22dc014801f004a0f1400b83cb121e197c321863f0c7247547cc867527e603bc445945d01261794717802f00ae158c5cd916b120639d4256878491f7536c05888fb11851fee3fd890e91f70354468c23b21e6402a3fdc55b12161fec29885b28ff7156c485849b11aa433c48185370b67237432f94d91185156e24f855b11ee1bdc48785b30c86) (ReplayFast.packedGroup 6 0x16c129824f1b9e34e46bb829b0532388c637927b0f7a1f4c3e4881b1f4e2afc1578e17004a121c708441f84a236b220ed0ab06b9026e48685b5118249dc486809b118223e42da823b11b2197c81391d30df241f481088d91e82107420f83c101aa091428790091f9247548e18853005e01642e485e3109219247ae88730dbe4ffc25585128a1f23647a0823b0a72143c2888b8d22563c3c42c9252971b0f0411d88d901aa1d6c2bd865f00b60e1c1da946524a62e342e48853005e01647c387f910c61f5c14182a89e83107c11d80d50eb6197c7cc94c70fc23e1c42d879510fa402c8ee80ef229e19d401785c9210d1be6460890d013623e481385b511b21d6c32f92430fc2221c7cc914f0cea172437c844508924752791c54f11b91be68c7881b1e45026e460890d0b6a236432f823b204223e446c80d5013615447e4865f21de214c7c382a900ae1fe411d875b10b618fc2bd805b070e0ed48fa83bf1b4621a4a4981a10505026e46c865f04763bfc06a875b11f23d0481688d901aa197c11d8eff1e821f841548f990c7218fc3ad857b013620c43cb80ef01da015c45c912e8137236406a865f04763bfc7a087e105523e6431c863f0eb615ec1da8245204e474c1e0809b00ba518c897912b23aa1e3429b86f910c641bc34d86992429518e11d875b171944be400805b070e23641da8245005e1f5c8b586dd0f0a21a49ff82829e8318e411d885b0f2a20bc89780ef01da00bc81380951e81490e42d93dc8b6b241c2da890d00b60e1c013801d0046005424f89150ea623e4a2e8643223221fc43d92428b6b16d4a3188d2a9771a541a39220a95b1f243c0915f8ed60994185860722be01e22dac05b05320a6c0e08027003a008c00a8907093e16d4a2e549380b623b49af94dd0732240448a906311c1518e1d5805aa8a705140a19214a89f3c240c851e980d647a27bcc0b91ef14ae60de86f507324ae2a23c1bd0dea44ec25d8380a87742540fb5437847a3f0c0fa542b85b63b7aa10c0e10055504e1ce93231579503e06280bf1e193f2611d8fc8a7cb13ac86b86a705b14f560208acb154909d613a83e2a7031ba438a4eff8a9a3bfa9bdc3ab03f94cfe0269152a42b4854012533b8be64f5288dd421192d005e00b911aa64f005ca565323802e4cfa986c01728a54c1e00b9436a5ff005ca0752f9802e504a96ac017288d425600b90948c13005c30452cb802e4f9293cc01726f547de00b91f6930f005c4c34985802e261284bc017212d497e00b92fea447005c983521f802e4b2a8ebc01723ad17ae00b85eaa23b005c88e505d802e4172856c01721591c7600b871c9f23005c7c84f7f802e3dfa785c0171e153c2600b8f089e1b005c786402b802e00aa2e2c0170b89119e2338b66a3e7009c00a8136a07b094c127903d11d1426e129824f069e22da840c13b075941a62a48700869b094c127834d1fb9230e11088c2a0071d4c84d4fff870e52ea7bbc06d29251dd62e1877485a3170c16842058bee0812789c68928c516f62818f1288cb174c2de42c3814611920abc1570585118e231942a80f706dc03d469f8d3e472a6ecc103287537561d9921e839b0e340e64b5d84764cea479c23120051dd635492f88e4b08c493c46418a9a47ca168c6a905a117062fa8ffe895b06b4991436981c24c9a18cc347244509867d98f0680b7230418c872504c2243402d823b046e241c46683658a062d4a18cc725289e098202dc8d90cbe0944479805b053e18dc18c89070a8e407218cc251053e18dc479872504c22d4c853890106ca0c6443e436591b2453c3ab89112702170218cc8d9105641f424e88f880b723cc46c80d504c202c414e80ed0f1a1fe45ae86410632016c2bd857d120e242c48043198eea0d94392826104a63dac4808565121637542a3890680b7236432f8f8711163e643fc88b901aa1dd41b283b506ce0da43b9805b06320a0c4748863095a1d6c4834b5d91b2197c06a80ed0f1a3e1c4458f990eea0d941da825316ba37647a183670eae1dcc48883192619317e6f28bfb18bd12b646c80d50e4a09841da8253049e15ac84492d521250d961b2890d04c2230439285c116a612b44834c5d811642022e0c8c1095a241c28185c0895b08ec25645c1918209843928027002a233411b84ad120e15ac2e0829d29ad170638d8260895b236432f80d504a24f7481088590c6e3c3c256829e86cb1c94129825104c23f7c46c83b5049e41a447688c1121a035432f94e927020d944668911047e1d7c11b87571eee24042be81ab0dc6487c474834b24be09fa1b2d38129d25394129825104c23f7c48388ed118223344888c5d0b820d94474538184a64ca61ac83028b8348741a294d310ad0d9648388d901aa15ec32f83b504a6093c85594e711fa4f7448885c10d2a0d944295171867e0c0a834c25322e135d62088b528e4b1c944694bf9804e005409c47258e4a2302485c75f20d11c966ba826117f2094c1288fdf18a62434392829d2652159c38d47258466098446c8251053e18dc32988f320ce02e4392875712162444986d4e711d135d6129825104c23f7c6ba930d04a609441308fdf270235d2a74c253261b0d5c1814d7591da0e244704bf991a6094413089071aea243446c8bf9053e02c446092d78a9647525fcc8d90cbe18dc3298bf92039))))) (q (q (q (ReplayFast.packedGroup 6 0x6e40da802a830301240ba8181117a2be406681d500c12d5e055843896a31754a4b4b498a923b12598c217209d2cae1dc815304592c9601081bb1e8e14ba58acb4d26712c16a3e8d4495f3007445e804920ba033257bc75f0aba1692571c5571f551c162ab870495b309040aa9350959b121c7fa4acb80d201941164ac19fba2ad68a584ba9553008409b4a9f8e9a07541164a939a0a33ec2608cf494fb02a4116494f8696488a48ac437086a18bc29549118ba2095a005c00b23d12436005933a920f002c9f7490180164a42311c00b0c4523f600594b891f3002ca4548ed801647f2474c00b296d2386005924491b3002c92340f1801603c2469c00b15ed233600590009193002ca4848c7801650e2462c00b26dd230600593ea917f002c8ef48bd80164baa43fc00b27d91f460058edc8f37002c9fa474d801647ea3a2c00b1e911cfe00590768e6f002c882471d80164432367c00b21591626005907880c3002c030458780163eea2c2c00b0e39160e0058f9088f3002c3e8441f80161d32116c00b045908a61d581b30aca4282111c1a10dba432210dc11b2375048611e91ed032500c631980ad08b210da005cbaf08262ad42c4800b067e1cfc5dd85830b0a00c42b78571024210345c98228824316240058b2500660cfc3678b7d154a1f143c0812102c646cc43f41218e6e1d148a88fbc80632c94367843d271e2df439f846b1775002e592942f156a00cc45e8b570d9e002c0188bc315f22ec40c588c11f7900c6364840d235a2b8a005c031117a04445ab8ab500161cfc5dd847116c9002e39f8bbb0436002c2358ac080171cfc5dd800b08d62dda005c43d00661b3c2c1858704ba1f143cd87890446070405e800b0242058c28486b30d922f0c5d88adc84471cfc5dd846b087a1cfc5dd85830b0a2e9c367825d0f8221d42e8943520662cc430d8f1f16d1086e088873f1776160c10d82230b0a15bc2b883ab03e900c655a88bd08222f0c5d8873f177611e436785830b0e11cc20f88bf00622c9428488c18d662b7245fc73f1776160c2c28f24883f2f0c20f88bd16ae1b3c0b1818b00622c9456593b4917b2aa42c4cb1500661b3c39f8bbb0b06162445e85d3094210f42398471079e2b3482b8ba8917b1cfc5dd85830b122db423584a091471efc3b58b0090ff1b3c5958b7d0ba62c42400c60d0b891b3e367887f05be1cfc5dd8baf100207c48604801a36220047e74771889e46aa367cb2516c60bcc5d786cf16a22be4081887f05be1cfc5dd818b22c63ef456c86c90ee103de01980f69003128c5ba880090ff228c5ab46cf8d9e0b9c59246cf855a21fc367873f17760b7c0f888a316ae43045d7487f90fe2c12451c8a3164922ee022808b152d228e45d88a302060b7c1768b630e7e2eec0f885830b0a15c409c843d009a46ac5be48a391462d4245dcb2505e22be229bc9fd13fe14dc50248b9861a0092018c031007e00d4549403195c600c454f48a385c62c922f7c5ef07f11f9e3f387bc82630114098487f96c60b9c5a844bfa80e0eb2002c361000910ee25f843a900316142c386cf16de2e8a39fc7370e7e14c4400887f0e25200640085830b0a4f1445185330a7a26e2451c5850b064f144da8549136521fe4518ba316ea464457c84c710fd228e8c884c110ff11b45be480190020eac451853d10fe160c53848a390fe160c2c28a6490ff20042c285490a660eac5354801a32214c410d822328f11ffe2a4894e8ffb293c4ba834713ed1f2e3968a790a7a2a02396c5490a6629f237cc14522791b3e57c8b5105d62c922dac54b0a6626aa20fc05700b22caa1b5c4bd0dca1c5a18ec0cb03f90ace3a187350d9d0ac65a48954841f229440688a310823aca0acc69d24d9026e16e82d905f22d32013d3e502b213b2011c1ff2091007600e8023041e2382011c05b074e245200ec09b09321274158801d120e23643aa823b0a9a402c42c88830a1e243200ec027003a008c00a945c8563083c02d838711b2231445e88c90cbe1d4c3218f970ce6231c43f935f10f622fc8a48559074a22ea122c65f1dfd083e48682b305be016c129841f041e1d4c4748915055e0eac4698bf9023e334a107c41f00b6236414d865f048a0acc15888c105be026c1298027003a008c00a88e9055e1264a2e820f075624543218df8841f0d7c46c80d500b60e1c1d68c5311a61d7411980b9041e40fc36b9218841f236406a805b070e0ed41b587fd10021ffc40187ef0fbe222c18e820f0e5a0c7a18ec31d1159107e02d841f074223b22d5c6e92459107e48a841f11d9143e3a98643229d107e9af94db083e24040d188d2883f536c3a988c100b60e1c6d188d30466320a122c24512210ade3c2916a85670914a73891085630914129824f067e0ac445b891085630ac41a088e8856323341228c5d12210916122833f06860d1c81e42459182026c02d841f04f209ec14d82990a1e243445c82b31d92094c122824f04a2180c3008dc9194a3b2c6f98d9b00ae0ac2159cbdf1862236406a8027003a008c00a8499093a517448384511f910ac601780930c3a0adc56f82b105663d9215bc7cf0f961dbc15b85aa8a7344fc01987bd0f8a52b43df450f921a1d5c287850309fa241c47e85118476481a287c6b305be094c127835d119a42ac11b92a511f9107e20f809b08fe) (ReplayFast.packedGroup 6 0x76c11652178e86485aa85d45f0a11525616d92c3117d041e0839494a9031bf46b64fd5a2563dfa73ac479026d2a4e7ea8e751525519e3b094669df30dc40ef83ac9d632c9c633cef91d62542c21f8c66a0e717348398ee6a3ff47fc2dd94808a4b1494a1752778216041c93b82d68c5f10e4315c62b0c5d543e08c816eaa1b0ee43528622a2ff16b48bf550b9df231927a3c64f1e8d542632f917aa4ff1d8493f55078eba1c5a8d6c3b923591a7e34f9322aa0b1d8425055038aca07f21bbc3772a03471c16e54ff874e3c7aa7ec6a5223953ee7a68ddd157553e639d87310d9553de58b941722c953d63a1873d0d1e475aa79c4c11d7953c62389184a2df39f49c7916f198953be3ae9218a9db0944087917729d70a2401551eb9cee4e3c6b24d97a3d6365c99352ad8d2a4ab2274c5bb09d1356e6ad94eb1a9a111c62254eb887e110c6264d5b989235242268d5aa7bf08540fa421b8462086a107c53d041d41a63aa9068a42308e49084fe3868a3f8a96ac751237547f602d92d49ebf08c47af51c5844e47f27ebc5d128692ece30493de930b1abc4c246ef8dde2eca234c7591fad081623491c480d701ac102407b8dda01eaa74c51708c216bc21c80210b6212f28d2c08901060074015458784be161a213c3c1084d1c6611887188cdf1d4c3374677846219da47bc57d11ed2ae62a78ab88b530ecc8d244ab8b5212aa9ffc24b27fd2c7e1d18b1e9ebf05147af52af8a7e4aba470c3b911c141161c59044a7a708f49e9509784a6425a88ed2b72239539e2a989b8a9cb0bcc66e54dd80560b4e0da82d2a9b72d345b754d7a2ee0a2c94e54b7a96e29c2a63ca710aa6292a920c339256e3c2a8c0c05b20ba3d228a8d181049e0cd2229c4532482402a73ac4c322a239d2a5cc9cb13ba0e344c554b793fe0e3c4d154ad8d1a48f477d4c7f98fe3b2aa55cfb70a5d528e4fb8a4f0686287aa4bc3a71bdd384e2208e1285a7016c1698382a2db45b41165495821608b25d9c2c906fd2b4e50f928512e92b3e567844b089a2b4a567cbb3089e2b3aa49c9a313fe0e2451e5491836a0df2a45c2c706f933466688ce71a7e0bac6e9547d989611246ac54798e364e042b853b1a60a006497042d385160b4c1c05357a76227ca729d357294530267298c08a8c725a494289ec983b15245284bdd847225d25eacc1d17aa11045ee4c1d889e110c60e545d81520a3aa1cca35133a0e3452849af8a8e26ba729ce531a8241c471c542f8e3a23e24d7c5490a9626ba519c143028a28ca481c7551206402a83fd07f083d506e0558434a80f14642b746bd8eb21af47eb53f5908a325a9f7c127025e00aa9f6c01128ad4fae096812500554f9689d84bb23f5161e0318586971b08845c65393843a02bc785536fa12a23629afc30726a312ec00f533b870606d45b6837ea5d71bd4945516da5f22d5a883c0dd22d933ee183910705b929e623c813280c3018467d49ada59229e429f89aca593151c2da42bf81fa0afa948c6ab0bf944ae355912aa4ef0edc116526d8a6626d2195c06b02aa0fe20b0c32b02c135ee02c80571af53bc61df939298e731cc2248ef09bff15c49c0857898c737fc631844f1bf517b62f686b0a48f01bc84a52458e7e0c1a82bc68b060528be4ba9057145d460681e8338a22f40f482150fd8286460488b50ad89c6107a259d1eb096643f235fc7570d7d39662e98e591ae50e161c286ef2159490e096921ea45b269c4c78343132d28ee0d18a3aa4571abc4a752238dde1bcc98652178e76485a276c4ed0d61486696586ca8be317c436686a504d9485e31a903ca3fb041c5b651fb8dea48aa7dec0191f7947a643f8fb2a3cb0ffc7fa91dfa92a3d128eec02101c546c648a88988e1f1c2c38751ada07a107a1b9c73b06e60ce28cac34f0d99464627e941aa31f1a941a79208804f07fc013516f898e35b28a8c4c71525452631286ef0b8941fe83f86ab0b892ec65d88a6ea25f1a5c1a1895e95f32be46b44a2b945629da895c3ef0bf9443611c94aaa20b14f45324f65944a3d9453744e589ca08b2864c5330a9229aa3ffc5330ffd42e611c891ea15b1bcc2e250a18bc642e2843d2ff259141f658b8898a0f321fc83bc71d1f651c3e387841ea0af0d1450f459b83d6166c121504f9c3e131c70749b7937615244db503d8d5a1aa42e2502da5fe4be4296462f8c5e107a800d07f1f8d3f3e116907f02c13ef601081609f7734ac69984c719690eee8f28de3077608027cbd09914c13e4636186c7083d3d961a2897c9eb302940714f49847a07d27a3d2cb0d993d060bc818504593c962fe8f7e9e3f37bc39d92089dbb3cec1e34eb38d4a1b32515ca2b068a260a70bd2df0ae137be3ae87149b9f3c2c1164dad843e085c0fc4da38e76485a6bbc1e903ba08b2682c4d10a1133ee0b0822c85a70b4c2e248ed9e1223b2669d1d90b2e320e24b84a09683172c5a04c5da58617aa629c6ef07012fe62c3826c92434254116491d820600aa48dc921123a047c48d4921823604744904bc39efe1c4a5ddcf091eb12ec61a18a24975f02bc0154ba9a5fe149a5d1d19504a92e4e8b7897e971b1d042964b7da27645925bbcf0d09d9074e30d81d296eb0dc41bb829e96db1cfc16c4b6985ce37ba292c52511852d9697f852c96c73bec3918b6e95f3340c1758df28373)) (q (ReplayFast.packedGroup 6 0x568608895a10222155429380b919555686ac58553135e26e24d6c27b04de0a6c02d864f135a3fe63af87170e761cf47bf83ff0bf926b632586530c9e0d5c1a5835904f609bc13c829b00b60a5414e850905962b4c38b873522564c8c4d68fd5ab720c1a4d6c7170e660b7c19f82fb25b610e44d6868e95a71cf47ea49ad8222134426c8ff9135a2b4c5254ff99ab61ef43b38ff92b16151c4d9558b9346255494289969ff31554757852701722f6c8ae8c8e8a4f24e4ae2891e8597194c327805b0dd21c5c399873522564c8c84384af05f60b2c2938ff90276013c593821d06d200aa760d5a92b1d3956ad18d6c9ab7356c5578aa51e96173472a4ebf86fe0df439882130b4939ce16a890705ae041c24892c29cd321fc7db4de189ea127c24e84e91f6649cc83b4dd19d823a1a6dbcde11b6e39cc15e8e68993b53cc7624ac5a71e56824dac5530aaa14ec4da44c1958a569c89f87bd0f8a1f9440b8dd109824fa464e4e2d9bea2a8c75f4d419a824e3c7164c2398463052a79d4f31cf9284e14d8e51052a0a74ac589910b6608f40fd81b31412194cae685330a922852504ca13141214cc50555cdaa2a27faae5c29b026a2c144c8523d8e6656ea1b5cfef06d50e463e18807072126565a6933924792646ae585470a9615244c886531329572e4c985570aaa28643298a0aa47b0dfc1be868924795426a8489bca49f493c5254eaf9cfe329c2218eaeab93292cae3c555134526ce4d6853b0aaa26ca60ec54718395716942892cab8706cc2945105a20a29c2ae0d319169a4f14adfc9b90a7a26caadec6eb120d56d6ada8414ab771cec3a1907eab730bec58a8a929427151c29d8a12ab6f07ec0d7905cab6b0fac25055b39e060b640a7819093e327c48cf958cab5b56b499c55b183fa3eb48cf55af89d23efa8e2d20f238a0642ad6cb4d1df556ae32683ef218e1cfc993558fab1e395aad4d5a916d2568aad4cac518f636c43c487c5165a569ead08d3aab4b2c5454981351f5a43625b4c2e716d213046f34deb85ce37ac6fb90711801568e6a995a18982358aa12c3b52849567e20985a4875f19741d7559d896e4b0caa14d619a4a1c246accd5905ae4b0c4834d5987064cec10f92c32a7534962748577169a0b5a68ecd611a3a356415e8d24ab1313a4ac48576ab372d342bb5599a586491279ccf390049474631391d0ab2f201c1cb55958886357a6d8d16b017a02546d84d1ba2d602f404a8d1aab2735a4ac8d38f1cf9563e6b682e71be95636728958b9be60b9c6b447478e761d0c3a3907e96af189c5ab5277a4ee0b62ac4cb4d05b52c5658a9176a2db05346524f5f8c4e122c8b64a0f83fe016c2b88709169a4be448384890a5d27c69a88b0492db27c4507896d13261a747af546da8da2db45825587815a0de41475585a052405aac1d0e915d55606a858f4caaff1534abec53514d555ee82e8fb89eab26f44ed834712c9191e7aa864690cb2194609845117a5556eaad9436aaf34bfc2975577814e4172abad0952ae70ffc0375571a69229daab7d3a10476248aa60c9af29822a02ab6c42f20792ec65d889feaad7116c2bc552d99de0b946ed45898b1254fca965561814a3d02aaed5612ab955a68bb86f52671559e2178570aacb3dfc38a5563801608b4052802aaabb0e94aae55618256556aaafd03d207155760959436aab7031405f95599e123ee253ec0a514f954b62c4952c9c87031c0608f08940f040c45f49f5868a286a1b8c371066927be4f789f5140e28247218a0caaaf136c47e55558036038c0835553891608b21fac45f29a105760ae83f4aaa308ec8305057a0ae46faaa7c3c70ff930462278c1087eb03841fa5363a6c6248a827d04f19b955364cb8955068a269aaa2c54d12053d567aa83cea78f00ac06f8431015d4d761129392888b111450251a393fe38764be834714dd31b6aa28c6b98d611342278e1c98d731b42258c6a9c63440c5a693c698ef31dc6388e3108a238b2709c4db26b911164c1834714ed10fe21f84450896384a70ac73b0bf910fe7068e1d087e3852800d1a32001552e44686b697d300d40208be8aa9338249c78d329bf734a49c78dfa9c0b462495d44459c1211147025547917a0332aa2ce0d1c121144632554390fe12daaa0c28b269554fe14585c4a37f0c0c8df83089c0f049c2c24d319c0e46ac698553d81c611e2158c2b11305139e2739076aa77041c16c5539a95e386aa9bc32b082954d60269278aa6708641138196a023085c80855318bc2135a752c65d1d4954be81e833a9d531104754552da0d617129d7c01900364ebc0055409801e5022a95cab522ed54a608382dcaa4f3fd420a55258cbe4082a57d4af1ad1548e08382daaa432d347b8551fa27607fca0b551d919a0b742d8934ca4db4f142a4926ca6cb4d94528551b934e29041c68a76999f333c68f82eb1b49525ea7c9496aa330eb4a8b8572a38f471c14f5517a3f60a44a0b5515947a0e2c538526587324992926d24d1aa542c62e685e52161544e3119474a75747347924e71944a299452f911b147901f627d807c92af047c08e89569bbf377c4fb4b059ffe2c126efca51071e26726dacddf1ce2399c15e8db49c534c549d54dd19ba20aec7145511858a0c1a9efc7630c4507ae10e93de83bf07ac0ef822c83cf4be429741db83ce) (q (ReplayFast.packedGroup 6 0xa5413195ad0cb207f4082827b04f20d7409483f08cb33bf4855833d0e660daa272c263021209ec14a829b053a13941ad94f92a0e0ac609a8c9d1ca22654ad68fff28f60ac49b18a9522de046c05c8c3a89cb196413d810904f21054131826f052a0a6c14e8c9d1ca239f427295ad1ffe0d748b7843d142645b424e83b92156189ca5a8b67272e00844d6875f23d1284eae58ec48cb30424131813509cb0a5414d8637193a39444ca95ad262213947e28fc1093e51ec9b18ddf0e9e419c9a244e594263b12131c10904f609bc13c829b053a0d6413181fd024e04bc14d8295053a32741f8c1fd07e2429c24f8b532b5d0fc620a8eeb1dfa07f402d84e50ec60dac1f883e900564254250845d015d139620a864f0ca61284ada836907d2121c8168b7084c70d5c1a58359021209ec13c8295053656e420a82df05360a7418392db04c6127ca5a84e48a4b3efc64e44e58792564a131c29b060e4b6c20a82df04c6138e1218c9d020a4c5ca588bad05970b2c3a184e323d10b2e311939723d214942724263853a1d8c32994b5079247ac525854b13390426131829b053a04240fe818b038209ec1378279052a0cfc32c86b306a61b1c361850109f60dac50a82ca8f3f016c3278f7f0e2d0b2e1ff84291caa2abc4cc8ee70f8a205c3cf843d08ba3b041654a15a1b23c0c4d0c68b22051e7e72a811109d2483c355958f16d2308c6e88c7b20e24fa473246ab93fe3074a3146898a8e518a214c05b0c9e1e7a1b5c1fd00b604141b58b711f6e06cc2dc85b109d21a240fd8b65085208647be8e688cb307f40c58eeb1dfa07041ae83b9098213d411f90a7118a07ec7d68479035e04dc01683b90616127c24e85a128ae525419e873b0e2e39544cc8ee70f7a1f2432c958f184637445b48adf1b05196616586590aa614ec50a4659985e395c7678cab15be36dc2218d948983142485595ad13710b2e72a8aaf13323d2c3e28789102e0b2c6118dd1240232246d8916b28ee36ca165cc2f1cae3b3c9008db684c7042414d8295053a07f417d812f024e0d6416f818b1dd63bf413d826f04f2016c13182cb047e55d40fd42cb8596142472a8aaf133209543de8767155e134477e805b07fe13cc39d86ab0d4e47bc993896d185e395c767915d1bd23a4c9ca8dbc859707f416584f5214e2dc2165ceeb1dfa016c284876309b613640379095005607ec057821908ba23f424484a084c70a6c14e810903fa0bec1ac818b04f609bc327837f0a12098c165437f80b63fe2165c64f00b62b4c38b87330e6a1a3c895932284c7194c37b810905360a5414e81fd05f616cc097812706960d6416f818b02223bac77e81c104f609bc13c805b0c6e0cfc1b5874f0e6a1d7c28484d1059613647df806f0cf2128484a849703f6105c117896d0982149c32c8e391afe0dfc8bd865f04c525b692785470a662922260c527072e202c32c837f098245ec32f89ce8cb329b44bf9285144d13061bf917b26da114c2ef86590cbe0ef423288d70f750dfe5328a3d12fa289453789d70afa06ac37189a082130cfc1bf90c1098204241a9835b12d92a56a3d8557140925b628084fb04860a5414d829d15265694ae584a3132a2c1472b896d28f60ac408d946286f708b41bd952293730ffc55d410989820dfc860829505360cfc54989952b5a2c14501810906a2140c4c88e5728f64894ae6410985360a541bf90c1152656b4260826f06ba42ac28489b9096e12e43428109067926e614d8295152656b424f89ac936f3c2c19e49ada1562a4c2748fb30042042419e873b24ae1274593479f8e2e1cf479244c18c96193c14e827906fe4304027826f052a0a6c31b8a93132a56b4582879f0982140c4c88e5713574c44a84949292b3197c4de479faa0e13ec290c6e921511306ad6805b06ba0ee481e833d2156085411293930a122314290940a86ff1e7c4d6835706960d6413d826f04f20a5414d829d05be0cfcadc8307152a39544cc8aaf04aa1f1440b92db09820d7c1bf837d0e76087495f850907fe127424f93d71e7e26a44ac89b50a7a26aa4accaaf1c5a395a260ca951caa266496d811112b2142424f84c0933311942e68e8692b32a5472a8aaf04aa1ef43b3811109a213d497a95a1087a46ac1ff8b8d278a256493689b713724b544cc4b8d985e3b3c8ae8e60952b502496d931716e23efc26c802d09a213d427482430ec610f424c80e3258650bc5bc8bbf079e46ac4088a951636500c585479f86960a5414d8fd505360a544d6835706960d6413d826f04f20a7419f82fb0f3d268606a865f1ba91e7e5a682df171a127c27a92db02222d342748fb7281a19542e384c19caa2abc12a87c5102e1e0427a863707fe12745938f3f1342395c6118d7b0982228403c8143046e05b43cf887b133a26a494089a693430ac497d951b269e1d5c8de89a09e7f3cfc2aa855714a13cfe5578c2f1cae3b3c6558f3f01720f3c6db4f3f9e7a3cfc6c74b8d80b618dcad086510c9a117497a87630a12090ca0492db02222e34add83ff0932038c94384dd045a149432b95a72b524b64ac555a9a5ea1d8c28484dd045a149432b95a70aae56a2943d2870a5156a697a87630a121374116819b0a4a195cad395a9276e408497d8fe4ab534bd44be8a6f25aa2892ad3ca71204229d2ad0d5a12872568e6a291ab1c65) (ReplayFast.packedGroup 6 0x4bd40ae858f10ae21643f78f0f093602e44d3899724b225520aed2f502ba03b405c89a282bb1e443f78a2514de49644be414d87e64a42084d1cf2aa503ce2bc8af303163d22035c07b05a9006e13d82cb02ba042413c829b00b60a5414e847101e61054035801b044208648b081f506ba3764094812309be12842af8b5308ce13a47df818c803701ac13c827b01e6105408484710596057414a829b053a109c2ce849d0b3e157c5a9846722fe13a4a2c832b29f249fc1ad8d590d465284aa1800f0036053409b946c86570d7419591c5032214640c6442780d609e413d80f3082a042423882cb02ba14c414a829b053a18dcada84a107da123c24383e9091a109c2b784e915e62d3416b80af23020d74a7c8aeb1f6e2c144ff84c1aa122802213c27b05960574084829b00b60a5414e870d0aca4234474869f2a86241c1ae8b69029901ae13c827b01e6105408482cb02ba0a5414d829d084e167424e859f175a0424238827b04de0b2c0ae82790536016c14a829d00d61304365835b161a5282260c47128b213a48bf8d6106ba0cac0c888b50a320fe40c68471098101ae327864b00d653bc1ae4427882a11c402d95b5094215e42b8848707d212343869323169a01ec16a818d175a47a20c6d58d029903ce084847104f609bc165815d04f20a5414d829d067e165c1ff84a101e60d7435984fb031a109c110821904561d2c0fa84970222376450a8627087215943558b5f00c60edcae68deb294a4edc89e94531615109e14d829504f204240ae82cb031a0d74361859708e218dc213822f03ca24342b784e9169a0b5c582889391262564500490d8c6e23a432b8893160a56b4509489393fe12468108a00884f0704165815d06ba1b0c36386b3021211c42cb84a108fe09e414a829b053a0cfc569856f09d22bcc5a682d703ea044450a8fb71666523c3558b592b46224c6f58d52831b0d7436186c708e2165c25090c10af215c41218b4d084e14c431b8e7311d22c1432b89ff22f62802079c4710b2e12841ff818b031a05fc27e804f17960da48fe857101e6109e115874b092e145c50940f380b6165c238818d031647f42b892f9169a142c2bc870d02fe128423f85310c6e3d7c50788d325be2c1424891e913ee03cc4d58d3d11d6091c7128e2718e235e46d7805d012a188421344c18c4e473ca5a80a71e5501ae327864b0e124e5c260890d20fe01ac74083f8971b05dc1164893971a347c69388931abd2e3690182e7103236946f68c610f16538a475c8eb18f52da658281771dd92d665ac8c7b1c6634f42218e351c8241c46024b599bd62d0e1f88d5296673e442448aea95a70a6c02d82950c9e1c242b288e9211a12448eb8e73118a1a3a4f8c1e503b208b2260c70911d2243433342cb86a613041dc815d021209e414a829b053a11c456984e922fe09ec20a89f104de167424e859f06a22c0c1fc801b00ce003c165813714252c362bb8135169a4ebc5094b03a1562bfead68f4493e315bc5a68415067e12841f4848713e2280c71489292b9a08ec90389fa95a70ee413c829b00b6193c32587090e1a40f420f9397155309ec20a44c186a6130254acd55188e110c6a344c182ba042414a829b04de0d442604a1580222aa2509cccb274a4e1492685e500ae266429c44c18b2e13024d6d0ab2b5a2aea4b1c5870ccd1b565b38b27214e4b6a28ccfbf0a3242b4734460583b204bc302822c82bb0d640ae4605815e3c32257d17f22ea55e223dc307162a007a0aec2df021209e414d805b052a0a7431b833f02ba09bc13d834b06ae105423d847105f612bc274860503b2049c09784df0942429c5b38fbf029b053436a460588e24b6ca048579296a167c24e859d01c618145bc847905961b566da8e288c0b2eb423c82cb029b32947148d1d029a4e3a257c471082a0b7c14d805b052a0a7425781d9024e04bc5a984e58942137e1f6848f090e2eba257c4150c964e5c3868709022211c4298829505360a7496d9409296a12bc26f849d07f22eb448644df882a192c9cb805b2b6a4c8c5d6958b1c5221fc68e85271b6a329405c938e895f192c327829b00b62eb483f43f1ab2a31420aec10904f20a5414d829d0c6e0fc4257826f04f60d2c1ab847b03b2049c097918b0536016c14a829d09ea11c42b784a102ba4f1a257c27b06ae0fc408485650e1a1c242b5864b0c9e09e414a829b053a18dc28484af060e137c137847a89bf016c8d6950b2a224eca257c29b00b6193c325870d0e8e1344384856b0ca61bdc0e082df04f20a5414e82fb03b2049c09784af04de128423f815d0056037c057848911d2018c5868bbf09be3b9c57f8b0b16062bec1b086d489bf018c3de87c30ece201c88a8b591666258c5a143f1821209e414d8295053a18dc137827b06960d5c23d83f129e111ee16f8bcb060e0ab458a9385249a332c9d2805704aa26649b385e508f61ef43df8b110f921dac878860524b21d5c6eb87f087e3042414d805b05f60fc2257c4df09b20fbc347932287e31c34384864b0ca6193c2cb83ff094214242b884af0e8e1a3c1f844af8c9e12bc26d83f1a646475c2fe42638ec656aa084c29b053a13940fe8efd04c6042413d8295193a56b41f894f92a0e563489b8659087a117481b853723d5196627484a1217a3eda1f8c29d053609bc2728109193a)))) (q (q (ReplayFast.packedGroup 6 0x9413d8d94804b006c2ec83d7008e00b4806864b065603cc14d829d003a0d74137827b06160ee481e83fb0ebe192c4c9849d0cce17747288d69079609543de898f0f92315c01290f118310cae00d8407065510a63f7925886570d5c00d846d06550e46968899c86570a6c00d85d9201a0cac32a80f3052a18dc1c88b4d24ca41ac2bb82130b4a1d8424e85771d8a26d44444391803617641eb801305364034183832b09d20d2c16e432b8536006c2038e510036101c32985d907ae00b437b82df06560d7c6b4839104a90cae079801b093a101c14d865300361764806830701e60f5c009875f175a0d2cacc82dc81e713b4079801b0656118c14a829b0bb211b420383fb277a11dc9a684e9092e087c835835305ae0a6c14e85d9201a2b4c21489ab08a513b61ac80f288ef11b425040f3803611b4079445385360a740fe829b2b1a2644725432986ae04ca193c1af015d03ce00d840705360a740798ff903fa0c9c19582950ec6006c2ec934d0caa111c4d584630c6e102c740903b06510c9e00d840706561d8c00d85d90caa0a6c7fc8307064e45fc274934d08c60a5431283fb1d02087c112822b0706188c8bb84ec888f18941db8edb064e4cea194c44712b103ce19587630036118c14d829d08ee3e3c9dd8625065215e457980f303ea142410c8e130c4510a6569857886530cac00d8477277613a43b18463085218947c78477052a0a6c14e886d0af22bcc2b7801303ea3d24575821906ba3ecc3118329160510a6195801b08ee4eec3128f8f0ec6118c14a829b060e10a4193c3b9064e188a214c5790ade2c54575432b8536007400d85d90c9609bc13d84531cd60cac3ae921907fa10a2195c01b080e0caa248cf2314010cae195829b08a609e43298295053a006c7ff849106a23e7c7d781fd0bb20f5c00982d5160a2644762449185360a742298fff03fa0cac13d826f00360d742ec864b084e39ac00e863707f617f42e28de90ddd0cae1ab829b08a6194c14e86371ffe07f476292f50656151cae444538c96006c3868f7d0036101c2294467a2064b1a0aec65725ea41fc195815d1f2e24e2229c7090e1a006c7c7853104f2192c329829505360a742ec86370a4e299ca3783511f3e40ec7d78f4908a6195c7c785310c6e21b400982d5160a24ac248823b16b1114e1e689071d022c14233841708a624aa533c4a104de00741ae8e93235a195c8eb92bd0a621bbc2b28a6713fe407672883cb1ad11bbe26f8e508a4f006c1fd865309423e3c3258295053600742ec8637067e0d2c1ab8307055a40743a186570cca475c94e86ef09d6149a7cbd2f516b2057481645278a62149c2b28e7114cf45ec5398a671f2e25fa293d2f5065641fc0ae8923123e046c293415d81aa057283fd2f513ae40b681089d8a03b006c384870d0ca63e3c4368013175a4914466809b220615c27ffc6531ff33d4c00d4fd58b0e4a5a7dacdad01993df600e85d9080e102490c445388a64c3c79fc75b14e5114eab784529e4b4c4480e949289231244495444798ea38f42238e4a9e1b4f7c32a4f038482140c0c84eed936a3b12760c9f313fa27b488d89fa9d270fec20390d6932f00741fd899709412cce17d8b3296d32dc40d98b689bab3754775806e929b152441a47ff8ffe2532740c3fb190526662d0876288cb26642328d529ce723acad148899112293a729d46313fd05c634b814302e139061db82d49c734be4abc4e3585120b1c8d24e2f8152558a4f1c23f03e917de39995bb0bee203a463c8c703e92786024813306ae3b5a4e6ce651ece36224e3c9c7139a278c88d89e09c5b15d464e402380460b5a714ceeb1dfa01ba508d1ab1ad117b627485ed2a251a2e16a868b0705019e03380e2937f26fc8a78a109c4b016c8b280ad29b9381e3ab8f349bd7542c20e4de9a07a0b3c92d8fb492a71ca480e494d92a614f44a64dd980b2363a6ebcec91b362b7c6154dd580b656dc9e94a17a2ea2c2a4e0c12f26dd19ce3ab8672932723a4214492b940627044c98a17141638bc4954dbd8eb21aea6dac8b50e9a477409c451990fe14626d9c503082936be17d941691d723ac7194d958ec248626bfc23f1af707ec7d6945c9af3167431194689a3b347469f4d59a3124a8269ec75f0b2e0ffc2144d1f806a00fc5f04cfb95e646042bc48c184be018c2dc924b1181311e05f80c500552ebe05f80c5175d30ee585873d2205301612f80631c0d2ebe11e905d289d26ce96489b296d33edc5b885b916c92d668bd893a9667062c4c44b0d93562654549418daade0632347d3231efe1a3a20ec41d0a112c2ea3584a08f9b1f348b54ad3843e085c0fa4a89891e1052461ca15026e3c2c081833c8d3f1a7c20a437b864a0c9c1bd88c3045922265268757148a160432e8673139e267449889751492287c44480d504664a7a509c65d277123566dd8c8911aa39ba507c49d2a4d26ae4d58e5328f526ae9ab947a932f1aac24b49638cbe21a23bbcb050b6628044de892913e627f43bb89fe92b34bd419544ad895a33ea486d3210eaa1d6c54447fb92c6107a355c0df28411a7e3119397083d14d64fb899d071228d226fd2f5031912361678fde88cf56344fb44278e6a1fea1f9d3ed1ebd0cae52689cf2a4a292a165c53514ba1be44bd418da622524c810865f137a272c1c4898a82bb) (ReplayFast.packedGroup 6 0x13a4572876322fe00742bc938b008a138c30982730bd645d48a58e69175238b2271c5790ec6138c20a44eda2fe0074045812d1f3615e4272861304e645d45b28ac11c59139600e84e5082911de02382b1052a03cc27483090606040c16e8b4d08ed11e61398ff704d911de2ba830308c72c5464e42b1808e03cc1848f530562011c0798e1b008e13b414e89930e1a3d94517954d0a32153c65542b18c9e192c00e808b0562114e0a983f9a07a261a158c04701e63e6c14a8faf2a660c0c8df8b150d0e32742b888e925be12249614047856211e4023802508a60a741fc8407077204d4a7885a31bc22a4a1fcd17f07f2103c2ec840d07ae4a5c13f43f99f4a45fc1e58411082609fc13694f1093a006475843cb9bbe568a023c2b1004a11e4229830927160c0c7a992db009201141e582c1082209fc12f8637008e12745938e72808f4c6ca8d92fb28721d5c24e93b92372284c06b804713150f2e2298025061211e4158938b008a50248bf83c984da4dd2169d52d1c010ac601283c9061211e422982d3052a0a741e5840b05610f2e229862305a600941e4830907f20f2c14a917f04fe099c35885d908c6199c00e8b63175211da311c3f905a600941e482730c460cdc19a873326b5188e8a5840926a10fe601283c9061211e47d28e1a85a700941e4830908a60b4c1fc82712296188c20593508c47188c87391a487f3114c01283c9061218a4169829522fe09fc133886d1e9a0fe472893bb1db626aa436c2d30c52009413f826708a60f24184829507720cbc43685d91af121b68bf86b18cce0fe2314c27d08a651d43148b5105a600941e48309003a0a7413986b1066a4d74204804e8d6351d431486130d620b34ac446b1803a13a416d8efb021612bc2bb42d3804a0f24184847908a63e9416982951a4a188c8d28e51292226aa169c02522fe0b4c13f919d04da1054007886c85a7009418484e922fe184ca3a86250c520b4c76d89ab1bf90b4e16c82d305ad0f2e14a8ebf07950fe620a849d07f10f260128479079202249c583c908f2114c45d8131020213c614a837d07950f2623c83c9026912b625682ed16850f2601284530c6e0c0c1e4874f09e209fc12f86b10582394498d92fb237252e2358c47908a645fca04826c8a4b323c6538c4d20e22f6a28cd32d01725532278c51907921cc4012845309d2184ca3a91750c5213c47a9840121ae495c29244f18e660c0c8df8b4d20d60874204840109e21ac228cc59d07930094181810308a613a457284790a321694109888904fe0a7424e917f1ea6502436a8a0f04da49bc72883c928712226274917f003a184ca3a95130bd610248ba85890c4a14b4a8e86af0d632dbc64e451988a613a40128ae51f1e1ac413f8415141e12748ce94590a323d12358c49d08a613a40128ae52a261a44a3a862916a23e3c298830302060ab416f811108f218dc2bb92a1169a1ac4a8d89a7148224f463a8233017243b454246b1ab2617fc98a92fb14261d5c339888111221ada293c50304821274293462395560f2a293d537032d11e62de808b0a06090422984e9003a00940ca90112a663e6c23c852705b2188c39883810795188e27485bd22fe022c82d86b10a0609040cb95330c463f0424e85ed277654da293c5030482022c0cb8151032a16f48df92431dca0a24acd8fc088a7114c0128a671f8a192c2ae849d0866149c00e8295053a222409691f701163fea533c45314ce009470d4a678a4e1d7c4c9c02506060c2408181110c6e13b49c58f53281228bc996954d17263fcc022823301721c5c04c853117f209fc2ff8671110e1ebc3ca8cc891133f2c0ca808723ed149e44485271f8a0094229875f1dbe0a54120849d011616f4a998d6091130a542938fc50aba114c2988025011616f482d8f9b1f5e3b02293c63708a600942938e1a8ddf102413f466795fe3d32293c7fd266a52bc25644ed804a0074184938b263a011499184b78c1a09a413f44538c9e192c00e8453207a1d7c20885971a7a09a43cf44ad940628043ab898f20ce3d52229c453004a1d7c184830302063fcc2cb871688a7140c7d28135004a13d43af84070b2e1e7c38b85b90dd212dca304447a33a09fa195c10705a90af614a8b148443431c2754025803611b40798025047e0a6c14e90a7052a006c2ec82210d661d842808b53201a0f5c20493bd08c64d348bf84e915a652cc888800f005a4584a86942f095a0b54a36826d057a396c6a293671b050af66e48ebd1d5a0af46f9422181e6009411f829b053a429c00d833f1ea607f456981eb296607d4298856b044213a49d38f0306560d74a91826f160a0cf48558a030d2228149108897101a4c4a195c34b0959009600d846d0036101c0124047846602e47a14025804a111c00d85d90caa0cac14a829b201a0f5c0238f9f20d60f2a223c02509d245fc00d85d90caa4d3419580f3052a0a6c22986b30ec2543424e844713560b5c13c826f04f61b2c351900d07ae2c1400783f91c6e301c69f8e4d1afa17a41b6445380360094195829505360d7413785d90caa1894274846307ae2c0c00984532b12495c23bce511dda377a229cedb079726ac7284025865603cc14a829b0036176480683d70026011c01282411f8a40ec7cf8af7228214c45958faf05aa2c14760402580361764079864b003a)) (q (ReplayFast.packedGroup 6 0x53cc64e91a50dca1a1c8d1933514021c3434f85ff20350636023908d0c9e192c0fe950303d614c4386801d003e1284ad691511d821d1c79340df8376011c14a908d053a193c325801d031a0fcc11e808b26e608a406f911714123b0206fc123025208f48cf90d90eea0ee40d781fb16561c3406f949487e7063408881bb07e614247a6848d9f4a27dc34489fe87e706340238295211a3bec86c8f07088d0b46501930f266a28048dc89bc831b06ec0238295211a0a74a8181eb031a1ddc4fb424b847624a20ddd53909423b7c0238295211a00740dd919f0d0e44048f383b902063bec783829d08260ffc208827f065a092c11e81292af60fcc355832684970a5484691011dbe3bec783950a83770a548468edf1df63c1c14e81eb2a72063620983ff08223ee4a858aa104fd05764b7952512c104ee7cd84e481e71284057c401092d011e16880af0496011c07981bb02ba3b7c250818d088604ec70089ab052a2d34223c3ff2a15110e041826702b60da20c6c04701e6092c2508edf003a06ec0ae86370c96193c81e91e707be0b3c0c6813b85a2101c09d43dfa07a17148eb860d04d20fac2fe413b808e03cc125813b09423b7c16880af048600740dd83b902ba18dc3fe9335053a1044209827f009e0cb47af84ad1ce50f2e1768d6d1aa6113462842d18496011c07995388277057409a80af8496057402380f3052a3b7cad6813b015e17643278579152502be02380f30276022c5988443038a011c079824b027612840458fc3166206ec25b8edf053a0a54221801d02ba192c7d793232abe4ff42038edf2b5a013c16883df015d04ee0ae82950496011c0798edf2b5a0a747a981030272004409d85b10c9e467c2bc83cb169a515c4d9849518cd04ee2218f5302ba0a54125804701e606ec04584b7003a18dc09d821f038a4c8c223848d031b38040c6949288ef08ec947444783360a540798edf2b5a0a741dc801d0c964c8c81e955f091a097c2238a6f08ee1e7c3a7893d134e2ae452744778c6e14c4474865722f629ca223c637261e11dc22384911cae151cad1449185da3952223c6370a62521447486571ce655bc792413b81e63b7c0818139002222d47a982952b5a0ee400e8f41088e038c325903d092204ec4d98e1f092b39541768e56892315c4474849525bd11de53689d7237224e2221c1bb01163b64125804701e63b7c14a83b902ba110c2d785b10c261764327919f082a1d8c5a684a1272e0fa473485711939110e0dd808b1db2092c02380f31dbe12dc7cd801d02ba111c04584b71dbe192c94e8f45003a557c14a8f9b1f5e4ff4221444789d21d8c9a68589233d110e0458ed91ea60ee4325903d2abe09cc65488e919390f7e9d18a92849718dc0ae80471256280c98789910b1a216444189bd229e28020e2d34d142d06ee0ae804701e618dc0dd8fa5052a380426f8b4d0ae226cc70f41bb808e03cc04581bb038a13f40ae824b160a0f7c2ec840d07ae09fc0078013167a2a821efcb0503fe518458281ff249a0f2617882ed19dd092e31b8a03132224ac98794cf0496215c42c85ff0fde220c13f89bf04be0f2489389ec879324ac91994a3245a12444de41bb82ba22d40e284fd0116058c02380f303763b7c880920f1dc24dd20ddc1bb1ea622d4079863714062644495930f0496533c2ff885710b209fc420888304be09b497089bf00c616e48bf85f90d2a3edc4748c2f07e2015496741c582ba0f2409a804701e618dc14e901d1f4a24ac4fb898f18d2071434443c982ba011c079808b032a3e6c1e484e9241e13c2125c24b12550f2602380f3011606547a98f9b02ba18dc14a9131220224ac4c8824b0bfe0ac6223841484974db450041bba3123b5a0aec04701e60c0c12582c102ba13a457282b1061215e43b18f5302060b7c31b81bb0a124e2c95084d122960a54022827313724554250847f07be0f244ac43df8912555a1e4cd5b07921ef43b384431d5e177c1ef8e9e87930f24221c9af2b8223aa1e4c3c911d506ee0798303058213a457283090af2040c00e8189025a05e40c2841104fe099c9218637003a12843558f5f16562c2c0dd86571366395c1e4d31922f64bea125c04701e605741588309052a0a74274830315ca45fc16f8b1504964e2ca0480450791092e2bc876322fe3d4c0b1818909fa17b413f844304d905761588047003a192c327815d207a26144c381530a11057614e82950c9e192c02380f306120ac41818103162a092c284938b281201140ae8e6b082209fc1ff826d09e616e410e913105b90576121850906062c547f982ad0c6e0074298870d08ce1d1c8df85b904da09fc20284f3043a0894113815d1f9d092e1818b151ea6040c16f8163031204b40bc818504961cd439c870d26ea00748ce84a10d56125c7af844380a20fc672a8aaf04aa1f143c0807904eb308c617424b830a06240b1830302063fcc7a982df0c6e1c5c2b88467237e4dd434386790b7214c412f8273233a09b4031805115961cfc3fd851f0cae11fc1258a4b22f62932125c46508ee110c1f88d4f1a32352454a824b0c420f042f1827488872abc12a87c50f0201e460a8443183d11de5ef847707e2311223bd3d519110ac602380f306123d4c02382b1053a0a5407983090606040c23b84ed09c5147619d935d0a3a10c4978841e89c7) (q (ReplayFast.packedGroup 6 0x32c32983030ec611c43a38efd07fe0af427944e3a12a07ea26fc41326e913061199046895f11c4023437f808e11b41bf40ff81fe13ca246c10309190dfe023849f06fd12b67748e0e86ff006c02386530c6e0dfc50193210822124222ad1a3266a3d54500823b2a490dfe023837f0036007476f84550269125600d801d09321044974827f0cfa52547709327096e54ea22ac103052a1154246d20f13420b5222ac01b0206194c3b183b9052a12642099495096e2134993437f86fe109e24f804681930324027437f8036011c31b8471063a0fcc97a8892852f4d7419c422189421aac07941c585b20b5c0858fae82770d449e440df8a8e11542ca4047804a037c023932f027506367758efd248e07ea09dc0df008e0c24097813b003a0a740c6829716a61d7c2b5822120ae1c5a0c6c0df008e0c2409d829d052a3d4c11f82df003a45fc27481c5031a46fc1af91031f5a45242e385971c3628bc5a1916d04ae09867c988d4831b0a740e280df008e0c2409d90a7289a3d4c09782df003a0c2c110826104e610040c68e7d0ba635a2130c465061608847a2826104e2100c0c6c18d22da2842130ca0f04fd088611f859708260ffc77581fb24be42520e2c0df061204ec24e86d4831b354c6c48e650fce095a09dc0df060606340238295211a0a7409d812f0c6e00740e28221058a1284093812f0d560c9c01583ed092e195c3a584270a620794302850906fe386a110c64f0c964c8c8df86ad26ba261a0e2c047031a037c1818295211a0a74327864b02763d4c093801d038a1a1c3468f0716ce088477e93590a123272110c0df06060074023813b024e0634325864f052a42340e282c50d1a3c1ca2b8019025e2d9c35586870dca07943868261082612343a58221138112365d6873e86ff3d948bd8b9284c316e4136827f04c20cc62088bac84c3007409781270d563bd42448fce838b46fc1ef898504c22d9a0c6c047053a0714775829509d2037c09d8127025e00740c6865522ea18941939103005646fc22184a0831b011c14e81c51dd60a54274813b01be3d4c093812f003a17540c683270056469413f82671fee30ec8df418d8b5e011c0e2829509d2037c09d812f003a3bd40c68b4d237e43ac4a78431094106362ea830309d245fc7a9944d16ce515c00c8331237e063464e4331858209b413f84131939071614e829509d2037c572813b008e00740ec856f169a46fc0e284e922fe45d478692ff0d5e52aa0e2c4e90ade2d348df8ae506061d8c093812f003a071416589f0838b0cc4196851d1e1504ee18480df804a037c8bf8047003a071409d850306fe3d4c00e850306fe04a414a829d01163fec2938efd16a247da1bfc23d06fe3f440628bba8797097c031858482770a7402381c501be13a41e5848d1ea6048c094823d003a04ec0fd81b3212a12f4040805102c60fc209dc29d052a048c094823d03b215bc7a984e9003a022c9b98fb3095e175409d827f02f2097c03182cb0459123600e829d06fd0f2e11e801d1dbe0fcc8cf8103241e04a40d88b2b05971aac25041c5853a0b2c1e581c5008e1234853823f095a27dc0fd8b571ea6319a246c2cb01be18dc4fb89ff0982153450242cb81be13a40e28edf233e011c14a910303621cec5a6829d2382483c08183cb0c6e0b2c11f95b1142a04dc26f848c888b34e48d58e0e859704442b78efd1c3e07ec19d822f04be54e41ff84452b024c841658a5f237a25f2165c2cb0e5911164ed8a73088a54944a8444594e6197c8dc87532b4d0f2e0e280df008e0f2c14e8295140613a431b8fa5266a28042228757047e429c7aa91b9229e097c443880d09c63bf4ad8849489c7452c29881d9142a4c4c246c5b3059a41ac8d2947504fd11163fe848d2346153422243cb808e037c27481c51dbe467c0d891c1241e040c8bf801d052a0a748818b4d20d64524a3a85d9079608fc0fd8a15026e469413f84df865a27c424e92e887971ff48d1856f079655fc72b41c5808e0a740f581fd07e6037c2748637038a08fca59911105b61254256c531255512565018fa5266a280419a875704be46e47aa41c5808e0a740fe853107e6280c06f8637038a175424693211c361246209827f04be26f450091b912510fce1f983c91a8a0bbc66243f39c02539469c41c5808e0a5406f86550c4a440c14e81fd0a622b4c31b876307e6071470d848da3464cd450087fd04765364394865f2a8a270a1f9d34d003a3b7c77d91e1095e15ba06fc02501bd0dfe11e955b1fa244441b2c08705a3020401541bb8e661d1a0c6c50907d2542a06fc04701be40ac06f8047003a06340dd808b1ea606520ddc0df1ea606ec00e804701be063414e864f0c9618dc0fe81eb0e1a1c241eb93a7001e2eb41688bf90ddd0b4600e903d0676097c1688e1a831b0a54846829d0c9e103420783fd1ea609fcaad81fd0a121c3438483d726c23f5206fc0470c9e037c11f8b531aea0d943af856b163e12741bf8fef0f3e2d9c14e826926f63e948808c6713ed037e0238295053a42340dd80df031a08f40458f9b1f0208a477b81fb0a623b020c6c295053a06ec06f818d0222011c846801d142a0fcc2488e6b1dfa0ce42464491822214c438687090aca12447d28e528923193c325903d1e9a46b419b8b710bea1a3a1f9cbad0c6e3bec081919f1c36) (ReplayFast.packedGroup 6 0x254604a861b1de125065498597003d24ae26e9076924f02540498dc0923b178c2f48d9891ef1c4c7e993aa91d32f3c5fd8bfe91ab29448228a34911355b490b487983ae2e32436c28d053d213613d81948fff46ac60a47fb8ba221e23fac6eb0fcf1d7c38a479fa9ee0a7a236c46d1ea51e6e02d85db2ac91c1e0bb87068cb32f5432c46bf9fb21afa3bbd16511311dd604a93fa896312c496f474b8d2e1b8c47b4747a8be3d323a0cdf91ae60bac68541999cb20662396c24f00da00aa38bc41727951c3622788348e131bd489d956b0a5d1c1e02791f68c4f06ec2794107820e54ec96186268a3f147ca0d46f398e631e221dc43b190a32b42258ca6887710ec742844d1d9910ee228844f1cfd02ae08680ab0a4610ea36ad13b21011ac66b885cd0b9235ca002cdc51c9637c47618d651d721874002468b8d1656ca34fd3791da51a3e3a087148d1308b408383768cfb0a2478446798cf208dc49c46798ca225f2333c7151c2a5592332cd07089e30f232ccc13181e11245e94027a1ae009a2c2c72d0a9a1612329cc1d298d194611d90b88c9b405c44589408c4f39045b64621922a14a22fec3bd077e39722acc29b00a907362ac81cc8bef0204a2745d58b0e09b2191c14306451616abe872c8497092c4ff4539830601240bb812b2a8d14de7a691170a11149e20f85fd25fd149609183ca8a1b143450c8553141514362a38549141913a6a4c8f5088cf3744767445d8eae1d4c4dd44319c3e395c1768d6c8837189422a8edf076e1cfa02ac02500a9098e2e6853880ab098c236804700aa0db215ec5cd0836181a131c05506da011c329805506da0af404580470c9a0074131827f0b0a0074023953308e2127c24c876318ba21fc64e436d8c2a1b42131c055003a097c139827100c63fdc3688415057a011c2fd919d0a4e193432885f70e06098c8214261a5b654f40994055880e01520aec04d27150156209829d00aa1854283850104c205746d1950709f61acc14a83ff0862119c16f8303097613a421e845d06d913a64d795c11caa09d46e890711c75119e09a83f3132110c630a8da32a0e1acc6048431060612ec2334431826a2c32130c29d00aa18546d1815d09f6098418184bb05be0a5488186b308260ffc26f840704be10c421e845d08ce0db62328e5504ea37445628aaf1e960db483887bd0b4e397463e850d1cbd10c620383ff0826368c27d8303097647bc16f8eeb1dfa07f40e0950726d21404359863709d210c48df808d0f361d3c29b85250ffe29ec39691b913bd149629284e51ca914de23384918a8e14ec2a98a8688cf395413a8ecf20e23a7a130c29d00aa141c0ae81fd142a18546d1829522063bac77e81c12a0e4da428084fb0d66007420983ff080e1194218843d0ca21174213903708ce18942ea802d04c23952233c5371caa09d4767938f20e23982218c5010cb22c2c8f7945682bb11c40ae4261a3563b9c3e2878904c236c4638426185da383a0aec01d04c21854218850102ba15e2218c64b0861057626f82610a02128430a93691b460a740ae8b0b043e08940708ad30be21d742b786590a5d05761308615003a189c0ae84318e1a3d1a0aec2610a0212848e884df052a18546d18467053a18dc2b784e90a2e10c40ae8309237e04bc133862082bb140420384df082618548ac850709f61acc0ae919f03ca3b7c56585f10e9e12420aec1f507e608bc4ff93b70b2a057442b88591082220c4df8145249a4e949c290712a620db2314ca2114b1189688083f28c473cec718437781520dda310c34f29f90536332814c8c0b18ccac345f58b1624322f6c6f32a8117ae298889884a7094c48e45df8ada334a141c72705050c6e1d8831a8bb30d14a6944f1887a46c2259c5b1096512be119903e802f094400b44958d4a465223ac049153d0fc63839412800b0b9c002437f80b64c1a1b5c1bd25d5098602a8475008d034e93695be80ab011c2368295095e011c15e850309fa022c1b586530ec6006c00e84990822117426f825f00c601541848303024a13c458a80d3237e4b0c46640d385be119421e835f1caa4e3c55782611e95015615e808b0a06006c26f825f00c6011c24c86530ec6058c21e85d9030a22d46da92e91e82066c24a8a0313220dfc4d59363296e26542bd956f0b220fc4617885f00aa034c5da87b4892b004c24a8ede8bb30fcc586837e86d7194c3b1801b0ca2058c00e9437047a04a477e836b21c207ec27181af00a2175488083f08bab1934a97877504d24c9a2c2c5d5100115d61d98718884f2da42d88fb6857b011c236801b095e0af400e8295084e0c0c2ba808909e2118a2bac04708da006c213938b008e11b400d842706120c0c08182950ca211d422e84af057a00747758efd064e365c5b48c9c884f011c24f846d00360af421e8637084d14761f98a971dbd11561f9920f1dbd109ea9c84551a610af621382bc89e312dc162932689db4c242ca437f9c664e3c6a242bd857a101c00d42bd808e11741ff840708e2126428482bd06fe0c0c14a82ad05be10f431b801d0ca619343288763130a1d1c58a928709da37ecaa4926d2b8113b697a84f109da4bd4aa684f11eca25944ee87f5138913c67b29525172513b64f5892712ce279c4f48237208d139601c8ba2857b0dfc023801d004a19343288509130a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b2451cd272906379c02085591bf2174438187c5102e0f3c225942d23fe37d2405c7030f8a205ca418de70ab237e43968043039e3002396d4831bce349c2ac8df90e061f1440b872d1bda1104901472d8ab237e41498da50c3a349ca418de70ba21c0c3e08875169e028c06682991bb61cb46fa820503d250b46f9851729122322396c44b1e5d1c0e3818df71a4e102454c8de68e07349c54c913f28fe379a369c84504222c1c26a46678b9a228c89f463b8b9a01644f345df980a4a8223cc0931e2e1e1c43a8fa7017a0e34a1a44478c3a186c6e140e18c5e008447c406183ba386c2b583ab158a038455e92090a121c6c0b9805b07fe01844c88225281e177c14f4061875601840ee844703fe432c369847905a6170697e8cdc88f30184333908f0ad60eac07081dd158a05cc38d8abd24121d3c39c8509088e0ffc26e81ff21961b4c209853112c211e40588d77019e1cb44944479a19608841d5856b0dee2b4c2ef89f71402318c23c88930c762a2c2e046d3958a3dbc1d5871b142a07bc8e38fbe888f15ac223466787562b1407086d30442016c2ed956504d2199a369c0e104422b1403081dd211e0eac0b987150dce15ac36985db0dd62af4904871b0a6218945018a0112521d5c333919d04e210543818ef31616033c396c8d113fd1c0e7b783ab0e36423c8ec8f71053d199e0b9805b0cce100c13f46d38e2a1bac31289f683bb018456280e10756077478f8fa48a2b121c20a41dd8ad60774223c5150a123d343698565088d1b4e5628f6c8a2b03841c9c75d1d65077607086d300c215ac8d183b9158a088407083ab00b623641c98f450e5a077405880cb017e4cd43fe8f0b0a8e1c0c03891a50a2a06b40678d77045a3ae40f094ca8e0709fc20a8ff5159a2a246bb8ea91d8507761c98f450e5a23640308ac5044203840ee81371312439c1348271235e1c0a0eecf450e5a3c1c1dc8061158a08841d5805b26f626fc0ee87fc8e5b0184562822101c2003c062808904fe09a4381c7031166553a1c9c8d900c22b1411080e107561bdc0e0872d002200b4062829f270e285c58f8efb26720d7c2b28a0b23560f3c69f881910160e4a58fd0cb1e9a0a3c2dd8fb6942f031411083ab009e540c0f5827126720cd2396c0610756454c58f8a1719a23bec08795ad09760a248a5872d21ad2c7e0708ec8942f23641d58d691ca2172c37b81c104ae565c3e148d9844239f2360d0291f31077675d844f088223642628cf903ba1b0246ccc9b1d46077605f81dd03d252246e745c19b5631645fa939b1b4d11e66e58dcd089e316a1efc05b281e07aa030c06107560c221d4cac50751018656283a9024e0f7c8d2812f0756016c09383df005615ac07082210ada01842db84a104fe1704221847887bf0eac56281ef10da01862b2856d01c22b1411083ab00b615ac46c84030826128403085db0376285a030c3ab00b604bc09386ab03ca07640708ac504422eb403085db263a0f7a46cc56b075603841108ac50ada07940ec8127025e016c25086ab0b8210541f483ed07d62eb446c85db263a17122e0c5650ad60eac0708ac529fe07bc1ff85090e8e17048ec829e8b830eac02d812f024e15b42b584a10d5607940ec80e1092e170413f42218ab20eac2b5908f02e61c6c110829f23b22c7c80685af07f6320c026908f0ad63c148658103132d1a3e38d89f11dde1a3a58fc3ab211e05cc110829f15a61c6c8ec856b1d010886110908f1ede0eac57f85af1ee21c6c0f481ef03ba02c40b980e10ad60fec20384a11d0211fc067901d175a2af48e585c70b5a1c6c2988b1f0fa209bc9308e1b14064cd48d1930f11a12c7e6cd8d6904ae1ef43b391151d3908861d5871b03d207bc05f80c500b6101c205944e81c308841d58ac50e3603840f780bf018a2af47b7805b081210442008cbb203a15ac9a890cb160508861d58ac50e3603840f7827b061103861d58ac514ce1c6c0b9908f00b615ac14f91d901c209ec1848127025e0882070c3ab158a1c6c14f91d902e6423c2b580e115a603ca070c3ab00b62b1414f8b1f014a15ac847871b23b21284070905d233210441e387fd04f634c258fc3ab158a1c6c847829f23b205cc2b580f2961b03b424d8678960727fc4f9824b13fa46dc4fd4a6780b6299a57fc0cb018a0f5a572cd2f088234da560c7130c122b02563cfbf0dca1c4a2b5c3ab0ad61c6c562c3ab00a9063602d818c9583368c3894ab98072465c8bc4ab59f12506c0fb44e789ce08b2553cfb319392a86097804e86f70dec93b4a9f8502097c1514a9d90b208348124a9582860d049084a878ea6190c88c420b8d2a1b6c2529125107e210442588670416404a542cb53026929ee2278a1894cf18246f74a218c3a0a1a50cc03b1749285ea2684ea94272f745254a11972a2a745634a0b9daa282c9468e7a941f3c440754a0d832a0904a9a4a0b889a112c6514a098abe44b24f5c2fd1e3527a603f8f9a93cf00cc55349df8252048c128802b212a55824e1cab5162926fe2b681fc936b0bfc6d7405f80be038a48ec91d25ee3a621c8c9b5072126ee7a78f512259138639684e11c5d264e11980b90395264695f8508930f412c5c78b9692c325844ff496f8c863b2a4b3c05b0ebe55922f9c75d02e656f46f744938be6124a4b0c23912d125663af8ff30e29) (ReplayFast.packedGroup 6 0x45c142420381620a4414d8b3915a2080a1dbc559076d09661988258876f0edc015ca2300562b521dbc3b7250645945bc80b11422193a142c44f1eb60a147d394e1286a155c3a9890f0f5a3dca206c199081a1ac25aac45119112d4e8c98c98801b02cc039800c96a33c4c00f4b4f88fa12645db44c39d8a130c75e4b438bea402a291ce7d098e3b120d6c1ad0a4651cc77a4207840e21543d590a286430c843ee4b3d83363eba596c65f05512c9e16f8134869f0d3c84f4b21874e0a7a58fc3590da12c1e7e991ca95d30fec2038e98942753a41eb8011002647fa4b3c0a70d5610da2e1ceb508823a1c259c4071d9111d62dd84b288a700ac23a43c3a136259a115c3c30455074e2e881d2869b0d3422942b58b860ad20c0c02b030119e63af8a128473152411c41dd867e07720dac1b529150dde32886788217042c1bb45fd878217f2463c8c703f5270611e8dd486cf04ac4e0431b86ce0c6a14bd2b7052d230e8f988c295b3555c8f4410988b60422323c5cf0c8d2b3612895628b13016c2c444b38b8612ca271c05b09c52b261a290fc953b432488248c1a33a230215ac5b905692a2e9b289f694ff3ce488a4a1d837a1bd49a54a17988246ac6324a138dd24cda4dfc359074e16d24b3c6a5129d25860588b5c92b3157c1cf9446847308e4830485d87661d4434b872e8907035c0d1841913261ea4415884909061ca442e48f9953a4162450c35b0da112be06a80b9034212ba437c04d1e2920063098800909b08c4119891e903b3b842e2826905b1204e0459418901308ec82a8b0c8f3329343a98a508a2f202428b85bb291212f48f8871c8ccf340c2098be707fe33dc33384111a11199e2ac8d0b0cce33d49818cc48e7f015c01a85cf24021794408949b241600a45cd87c90cd608dc8dd8ade8a8b09f442641d38892025493d81d30c36112455c85450ff51ce613c8ad88ccf101c681426580b200cc4f38ee7114241c433382370f7a1d5c8de940280ef179402b8033165a1ef43e482650f7e1dac3e287810b9a3ea403b8ae917061d5c723406b8af215cc230802383fe008c824806a8cfb016440e915c8baf4a2457584970e765042256c44919f10cd6a528968861b3b6c8fd81f10aed0ad63539086849b087c10b81f68457093415a415b82b60cd2113c4ad1c3d0866408881910261f243c1915e813307bc38d402b964200ac04c818b175902663258299016202641db83b90c4a0c32015c29900b6175c3258b7900c6097c113822b0e7208641dc80490cfa07bc2d280bf15321efc3b5959f0e7e09ec3cc81272ae600aa3ccd15306ba119c35985e51f511cfe10c85d70e721694031825f09bd19f6024867d0dc35264066467d893e175e14c867d03de192c5bc80b11642026439c870316be0b9c2e98041053a3d2c50e8dfe861b1c0c031830316aa0c342eb467d8c962de45908063053a2a643de87670cfa10f4250847f222a2f14220844b1722121c5c2467d96f2193e8d58b208c97101c5d64623a34e0a3a304c535140a0eac4c74535874e0e944d442b98dc20ae485b448d803a2eba168c5c910dd077e11e801d010e02040bd81df2875064e11e801d1e9244441b28f9e808708f400e81f903fa3e7c04f81ad00860b4202fc23d00be141c1ad819306fb08f400e839f29663f440628f0880bf0d6c09481230a0e06c41db823d00be09dc1be8745013a0e7c775437d891a141c0958ef7073e0df2246c23d076e06c4283812302520a2413bc01d0d9e49e202fc50703e209dc29a8499025607c41be8129047a007402f867d0e6d017e80880a500bd0df60d8848d06f909de09481230a0e06c41db823d003a495477b8b2b15961aac7ac827714fe440a29ac1f1025204ac0918507047a007430486ab0e6e3c2455581f1076e0b6424682b30b7216c434380ad0a69182600e81f1076e188c30482d9091a0acc2dc85b10d0e14d62c185348c1306c400e83810b23488c53f453583fe0b641bc868722722bc21bdc73f06f511a697c84bc87133ef453e421b8a6a086c4ba8357149a156410d899d12ea0e2452785350f3229441c38309060604944e784690c261642234c65f1262022c13f825f11161f8442d8469149616f44ac4591939e197c38d8531126217fc3068b8712ce292a10dc5910a6a0d2c10d8a4c8b2315641c38163133a14d4184830302060ab451a8931034229342c889cf254223648624591870e1e6452886d70fce16422daca671e3d16465098a4b0f3229441c394790eba0e1c3cc8a510e3614c4527859110a63e1c52683870f32294438d853112620e1c47c89ce8437287c1c48a4f133a1d5c10d4389933a28d41c489f70f3229441c3805b0c12292c2da8def2a0e293431b85310c9e192c96589610bfe406c498496186b24822304c79914a2267451a838913ee0e1c28086090ab2525a304c55914cd16d63cc8a510dd216d43cc8a510dd229244ce8a35071227dc1c3805b0c122ecc8c78a472236287a47cd1d5258a3e6246cc281053d1e66a1e899c84bb09743e287890f7a206c01c861b012a109481980bd0a1643ea275d23d09d5002600480730f31228e0c281792a8d202e22792ee8e5b2b245808ae122ba2e248d947039a4e1c0c3e288172906379c396843d24051cb669394831bce15646fc872d0ee23182396c72d0022004c02488a31016)) (q (ReplayFast.packedGroup 6 0x1ca428943218642222a141c65f01aa18e431f857b23aa3f24804802f10a63e1c3fc8f99165a1f5c8b58057229a1e149ff82828a571b749a344e38ab20a2c14f406980d2099c34444459a56113c69b443385aa2d2c16b432796f23f0a13bc299285107d600e83572ab903f628180fc8327003c00c85f681fb03f42de808b03264644a0c8151091a4f4c11e855f0a620e941cf903b06562be47604193811603f424f823d025207c40eb85a50e6212740c983d707f616bc2d891451f6e14ac21981f504ed0b9e6178d6d0c763a7a13bc1d703da04a4091823d202209dc148832683eb127c07e83a503ae08f40c983fb02520f5c2d684090b7a022c3e8891d185636346b48ec904c6366a0c9c0fd03e20e9411e839f0b7a43640eb81ed0116127c2ac801d03261054005905d233a09fc43c80a711321c0c50f8a35055e27da0c9c27b01fa07c41d293d10b7a07b424f8193294611120c9c559141503f607e81818256022c0fa40fd893e15ac2ac823d003a03f406280bf1e12138c09181ef030207544dd845304ee2db439891450b7a064c881868b05ce0f5c2e385af0b62259c7db9355000a56344f7853b13f9138e00e80fd018a02fc784881283270a4c07ec23d01fa3f440c940fd893e156414f823d0252138c0ec808b0d060f5c8cc85ad171203f45b78a7c81fb058c24f8559047a0a7c09484e303b2022c07e868307ae171c2d68b891426429c58b81c1003a417402889511c7a112462189e717a1284e6058d43170636024a8ce451a8a2ae463d468381fa127c2ac829f214e2c5c5c340fd893e15ac2ac829f09c6076404590a7162e03f41738289078e2a2a173c129047a007493c905d04f6002c6d940fd847a127c2ac829f09c6076409483d70b5a2e2409190a70b6212f42d785c723322c5c0948123093e156411e801d02c616f413f920f02ee29f45668a1320ba0d7c0288aa30e062e3407e82e713ed03f65f88d631abe31446ab8d15005e1a0c07e89509547058c5518d6713ce30a25c6cd7313ce30c2551c1630b862a8c5ef8c510c763242551cbfb08923a9c60f8d5f005e2a8a5c4c5bd0fa1138e09490a7093e15ac2ac829f162e08f47d684e317122a2c44c83d70b5e35ea5c4c081047a07ec7cd8efd214e127c2ac829f162e09bc5c383fb13812e1e37995a2970b3d240d7819282eb0074094817510ed2de600e808500fe21da5b7c17704fd2db611e801d091a02fc062800b03aa513a3d5cd9100f107d6a0c81511f3e08f41d2848d03e91e3e3c787ab13252c66570805916312da62e890311dcd1a7e171870284b7096c34f4b679a720bae33382eb0e052d962e88d3896c744fc68b44c38986199a28bc11904f900ae015851696bf00aca944b5d805639d253cc02b14f109de0158276871300ac1c441df8056077a451c02b1145139e01584e694fb00ac53e44eb805613aa070c02b01c117ce01585f286f700ac1bd44e18056138229cc02b0a71277e01589de90f300ac43c41078056041a495c02b12552d66015959c865700ac195468980561a22130c02b04c1149e0158526918f00ac4634b57805639a21b3c02b06cd2ce6015959893e300ac4f84b1d805636d256cc02b15b104260158108940f00ac5034b1b8056550a57dc02b1aed2b360158acc8c5f00ac31741db8056076a315c02b0c551c3e015870e95b700ac7a04ad580563e42565c02b1595002e015800a920f00ac48349018056240247ec02b11f903c601580f091a700ac46948cd80562332464c02b1191231601588c4917f00ac45f48bd805622f23e8c02b0fa11d36015874c95a300ac795474580561d1238ec02b0e391b3e01586ce8b0700ac2c1441f8056107a116c02b04592b3e0159078958f00ac0ea93ef03c2002a069d3c501a52ac602c8028898f131c333487f80564b0c43f4a23805652540109554942700ac53e828e838b07147ef4a1180223cb20b4c16904f925ae01591af01c639d2174c2e90ccd255e1189250924308cc4984877805608f4490484d838204d433381c10236255c4b542cd80260b34920480586b242ea2f4c7130dd22b1a1b0c23d23f9094612894ea80070d8417385d10dfa18741ca8805100e1f4c3e1828700063d2a1f2c21f091655e213ec27d19be101c673427d909a2f8c138802b198e0ef42ac8ced196e2844670805d0bd209f46758771186e46ac21e844b08820a4c6748ce3199a2a643de876710ee145c1f284a719c92846426840317c509f613e884d909a32da4b1d05101d921364268ceb0ab233b489f8ce720ca0ffc670484d8822339a13ec27d17c5202e03f818e86e308741b847ad87421fd233ece2b1c9e1dc469f464f876a258a325d521053d18a63d8883a8b97025430d90be87730efc049867c876f18a44bb43318ba22c42142cd0522b900ae325802a84b321349a78954822f118450940638d2e36f2015c02b00c609e455840638662018c12f827f08262eb2089c5cb216500ae0158b7906622efc1db811700e2096403185e500ae00d41de824907720a4414d8285163a2bec227880b012648045cd8029143220643598163001a044c1ae82ff15b50a1603185e50162015c131877123560e941d38acf172a3b2c101c5972ad5045e058806300ae00d41de8b1b0406039c148829b22f22ce45688bbd0f7a1f143e080930fa650cc3c48875017a) (q (ReplayFast.packedGroup 6 0xe041cc82828bab1d7c37585d4870316e42db85ad0caa0a7c1408381241e4fac9f7932d171e28bc5c982591f32035428c896287030cfc18182839b663e92122c33f008a003c141861504fe09b43508381048a1d843664381801e011413f88d504d909160268045067e0a0c30a8c0111c2003c13f826d0bba16e4009824505be1acc32984fb1f66119c15ec2bd1ad909160078283067e011430a827f04da300447085b9241e368c1c08af1075a2ffc0e0837704892bc61cf8bf88703003c022827f04da16e490785ad0b6e1954970804900220a7c84294f70702087c58548e1801e011413f826d0b7216dc2d6804d0092004446a86550ade15e455081f1241e545c84248d58d424822141c6150d4a0cfc14186cc8fef0a446bf47d9939627744de904513ad0d2632191b88507013423287610eba0cfc022827f06161acc01680150022003c14182df27de15e432983490fee1f0c7738d6c8e6b1554a73428398021d8427d95050ab2141c1bb875d0e6a1cc43a7833f009a0124008813503820a0c7db8b71097616eca249517042a08948428b0b119209163298bd511aa28044de8609048a27fa141c1350506401c5788af303ca2d84245916511c25232141c13503820ffc2ac825f23de194c6048b0b0bfa22640678eeb149629445268931139e1f641c382829813122c58b81e3053e0cb41cf8bd51605300619f836c91cb292c4728a488c2318443684bff82520eb25fcc50702692fd63b08eb2940f4c7499143738e760dcc19c82fd140d2fbe9748b1c965712245954be782ee060c1164be5806a2abc5f6802f188921fe209827927b512f643f84bc8b9749cc38e43c18782172a0e6c7530c8607325ddcf3b0c660422577cb1716c10a5e90b829694f3197c06a877920a20a9a3c2c02f0ed21d940b1878515dd172e01785c90b951ece42087b28f6f1edc3ef82a68e230bec4c4447183162eea1c9c215044a3bf453c404788e21c44023861507252f8e09a91db00552f7623b93a113452f5634f8d6c97a313ec3684bcf8e661cec3a19103117d0bbe17786668de31a4c36c87510d16422a376cda30de21bb498643e7893a0f9a5b2c9e716ca388a5a5c2270d3e39520f1cb4b053e075c0f1822c979b116420a4bc78c2a519a01fc0411a3d00f601f803d242510fe6368f89087d2f167d2835d00552f064948a01137a51944ff4bbfa3da3ee2545c0b921ee2a2c0d08a42977b276c49289d913ba273c4c589cb0eae02e48914ba185e22e825ddc10305f643fa4d0c6c70ec50436086929485b30b544d082d8813b02747da457f85be15fc1f942f385e6199a5dcc5a1083d2ed642287d6975f17d42ca4bad85be50aa5d4c08b1f35230e461835c93eb27d45204ba5a62e12ec1834ba3a54e41ac4004a1b887a3b721b0c3b30762286a0bac17506c12e862038e1a80572e84015855919b52e865d08cd4805732d48d5802b1743101c66c402b887a3354a30904f089e110461a802b19ad2e7e16f90c1160900d601d803500822f3252cc34714b127d64fa897295e3165c57848d5949623544fb4b9b828a498a5cccc9713f91a0e00e8682972b102c3774b91958a42220adc26702b52e3e8be89da846308c41a39268971b068c0d08a49146a0b048fd4b8b885e18d25c4c63f0c724682282c35b0a0a0db25bdc4bb229607fa5b7cadb14f12db63af904c96c3156414f4a0f941e3e522c2c5852b992d5e0f78b5725ba109a5a5c1e108a52cfe04e858114292cae20f92ff0c5d2b965728d2a819b01240668e0496531bf47194b2380662f92178c2f10ccd240684a8900961f10ac5d4406980ca01a256bc04902060f2c9b54ac197b2306c5f78c2903a6309255cc24116552ace73b91ab1ac9168e2d1824295472de49984a9b9e224f72404c0d51011193e23e84a080bb0174327485d80ba2172105c05d04151b4e02e86d295170174a12431b80ba0c6a509c05d1ead27be02e90909377017486145a980ba16a24b3c05d1e6d254602e9470915b01748ab48a980ba4ac2434c05d2299219e02e909290c7017443347b380ba1eca3dbc05d0f6d084602e82108ee701743b947b580ba1ed2397c05d0e5d209e02e88ac9027017445447d780ba21a2345c05d10c50c9e129924083ef08f40fb91ed043e0c9a341c75d1581086602b85e5043117de09488768b9f054c43b409983da0262291ce7d0a46131c67e458182ee060c229457f86f62c1222fc45f005515f623983e089b7136c20f457b95760ffc7a244218abe06cc11f81f687cf521c2ce841e819b03340bb818311790f8602481ef1146356202ec05d0ab22f1a1c5c03b0715017602e8b228717173c8c1405d80ba2b5c1c583e080bb01741c58b7b07ce1ef43b3857b1716206c2108b9908be1f1440b920308962ee4015820507fe007a2bdc5810afe5002210c44128090f9e587805c87170e2c2048bc0871701742c0913f0f7a1d9c57083fb17150176559838b15ae01741f0c77116f501761c58ad7007217442048bc107f62e2c02e8271165101762f185810afe01747738b9f07cd0e2e1c5840b16f50e2e2108b990146117c1c5844b17723d440158667098a2e821c5c40317160a641498b61167e187402085d10b0215fc1e7938f115e20441c587d30ece288400383e0884316042be861b0882108454d88268a7720ac42484850a27) (ReplayFast.packedGroup 6 0xdfc5b08281052a45940e88bbd170e4c6c703951a83a34bec5c341c5832e011c139833f026a071481c8fdd0d52467a0e2c245022248cc15181c5070e035491694a30466155405c901503a107160268045008e09cc0cb813502c6004c0e285ff067e0124008855916c2421483685bb0fce2eb45e041c593560eb46a28e33181a360c2e98b82832f011c1398245067e011402680490022071414d83a1073204d40cc8197050616ec1868b7b25ce0ccc2bb85792092127421b433382c61b5464e8e5504ea101428189e7170626cc6ec430d8b76545c2bb84390ca90a0e02381c507320134022827305220e8409a81970c2618342ff833f002a483c4009517070a0c347df821d1caa3fec34f8bc0832f0cfc7ee82cf067e054c8a58013032e0cfc26f4197867e065c1208579154d071602382730bfe091402481c505060cfc09a8259078a4cb45c78b930a320354076878d0f2a3e1c4438f990ce20a04a6f4283838a011c1398245067e012400a812d050640e43548b6105162002141d233054617ac141823324590a8e4e289bd0686276a141c0d5245a02e482981cd944e28041a18a72838b011c1398245067e012400a81c5026a138c309955f2945071619f80150022003c9f583c5145d011e0e280470b7a073419981c5048a013400a8011001e1ff49f782832572086cad14283801e005400881cd048a1ff49f782df0666071419f804d0506086c151857707223502151c2df008a09fc134804d009200b400a80110dee281c8428aad0c2e2da45f593f31a750a0e00780150022073412287fd27de0ccc19f804504fe071413482830aee4c741f8895a8507073412287fd038a0cfc937800f002a00449f7899d008e0ccc2ac90830f32293c52689cf14a2291c52483b50cbe4ab2023c1cd038a091419f804d02220054008800f008e1ff452593ef05064ae49378571136614245594283933a086c1414047839a0ccc0e2833f008a09fc122804d00920054009800f025a04a415184770af2011c14f867708a911de15181cd06660114122804d00922d8422a94470e4613f428a8f3a88ab04a410d84548547073419981290ae204b402680490ab22d8458b871b1bbe2e1a0e6c333039a04a423b82a30ae21752151c33f048a071419981cd08ee0a8c022827f0ab21b340968049002242142dd919f157a410a366c04916c21564096804d002a004c00786778516545c2ed881c8547054c096804504fe09a40268049002600440078cfb0ec61754874855916c20a8c44c85db277e4004a2345d5809a01242ac907d16c111de0e285bd039b0ccc19f804504fe0714134804d009200540e681dd026a281c2ed829f067e077409a931d1f8e32620e6c333009a012423b81cd054715643bb8b60839b09140228049009a0cfc13f825f038a0ccc0e68aa10a620a8c8538aef0ba90a8e99a8f5501aa0ddc8d18b4310a63e1c15185eb85022d822eac04d009215644894477848a0114024804d067e09fc12f81c5066607345508269036242bc22e85590bb5117600a8013001e171440e8c52839b0cfc09a8c9504b204440e6951b26364bec3ab8bbd0692197c8dc888b0c861f8452189a90f5e06844c941cd839a0d262aa85531351073612c8111177a0e040e689a9124611741a441cd839a24fc05c8c7a870329d40e689a48667071419f804504fe097c122804d0092044400a8011001e0e1c14d829108ee0ccc9f593ef07320bf47a683810baa17ac12c8bbd044626a449189a7134a03543a8910a844707344c18a7514c624fc0a28a8a839b073449d8a73147e02e43a88222839b073487b892e8bd7096412f85eb082e2ef49e5849d146e267c52d81cd14ad17563cc899d095f25d451a8a51171a1b7433b43818af214245058380866711dc1488387067e011413f81c504d2091408884af0ec60ccc3fe8799149604a44d784550af226744728ec509fa4f92199c29b009a176c148804500920054008833302c604a42bc88990876128459584871112034c1734333826a401c44c84a109162cac19981e2895f11dc14d81c5067e011413f8245009a012425785bd026a401c11f81d7073e22642ea848723c9175644c833f0022003c9b0849d082a038c97684f113322b3a257c5bd0ff911de1c381c5048a0e841d383ab026a16f422ac11107021154ae38a3d1346275c257893888ab0e0423b854708aa269c4c589a512464c3ca92870d23a911562a3845503423fa479f8fe488ab24bc4e588dd147d0e064ce8a4b0507293c91b8a34838b0cfc022827f048a0134024800f04da4b848ce85b70b7217e414186cd241e3e945d88163038a0a6c1c0870f2946151c173843a87030a6c7d281291762013402480110baa26bc2bc951717aa27dc21c8898838b091414186cd1f4a058c5d8800f067e011413f826d0b724674024801108aa528c2a381c519f60b9c5e041c5848a0a0c366804d008a0cfc007827f04da01240e283808d9b0054008800f27d64fbc350d32d171e28bc5c9954d1e463d920e2c5b9241e0714a8b94f721960a542b886559132528a1c0c33f008a09fc00780490022188c5b04283867e011413f800f233a097c122804d0092005400883810c462d84022804d070e0a0c00a8011001e4fac9f7932d171e28bc5c9954d0cbe035415485551ef21f822eacbff1f490e06136919d0baa)))) (q (q (ReplayFast.packedGroup 6 0x12c4047806d01e2152499081230252044400e823b2aa22d6c4818857070e1c9c36b883711221aec26582e109461c0c22382d9048a440c2e7905d0a56029c59242a3a5163b848fd40f18ab208f40958a0300da05e425881230252007420d80f108da1aac151446d81fa1282078c525025204ac11e801d03e2075c0788acb20ba029c2038899149d111e11e806913bd106e0958a0300da12c4292806501fa101c24c8763088e106c5b0826713bd106e14f939f0835111e2928129025608f400e81f103ae03c423e8acb2aed01b6047806d0116073420a846d1d95023e047806d011618dc0b18e11180601645b28d38854721dc39b82670c49023e258806d011601940e6812901fa00740b1808f1dee099c292905d0b9e029c2238a71054604ac03284b1011e022c00e81230252099c2e7844701fa243482e80a7011a054c0e68111047a070449f93730476138c41a8531153a109c9664447803a12c4047826720ba04a42e780a701163bdc292806d00ca03f42708447121a139a271c63709c5139e00e826720ba04a42e780a70a4a18dc27384071931139e00e826720ba02340e681110382139c28a452fab0a44a228ac549099e20dc42b858c89cf18dc6b78a1889c735bc53d444781fa24e4032808b00da12c412f808f1dee149413389df003a417404681230252173c35580a709c2033c11e937314de4c84484890513ae295452f8695088e18fc5364447888e1984445910727961f743f086db0db21124448882f20de1ada270c1cd02c60a8e31b8c91195e2f7c02c85c9080e322464c8028811f18dc0958065039a044407e9233176208ec48695710a92499c41a88591ade3c3c15180d5093604ac91980fd1762113c11d81c102c62864003808f005203ba036c08b047a4dcc03644cd889e1cfa036c4b1099a04a411e81530bf6007403690950fa112c604584b0899b048c094801d00da3fd435585f680cb022c03284b1839a09fa032c4b100ca3bda258c1cd096209fc032c52502f215641d58b6113be019434744b1839a09fc11084afa33a10520e6c08b04f6104409593cd01fa18542ff8e1b24662ec415194650399120e33e8c7488ef4344076447586b60db222ec69f1c35115622d8bba88730d5c551440582a2202a1f8c2ef0b810e4635384748083010459142cd80420b32141c22505050ad62d882b4849f093c40e426380ae098a12ec44904b905ee0bd870684c3502413043859dfa2702105c53d04150e0612784e0836f06dc258437f837a1c221a4c54309050cce02488a2861b1a142734183830621e2141c2151255091616c8bcf23cd088e333870305ca2d9a02ec84500b908763ee8f98840f143c801887d01623e1c82f829e81b7152c93882070b1d02be31484ca81234bcc4ff40158252077406d89dd009201140238015025202bc10e80910ca2036c0ee896502221d6c90d8857106e215443d8245050615241c3858b067e1f644de81b1215e0d044e289030c6e088c139930d059e22da111c1b1070e0114026827f04d2088a141c7290df64082122c9dd0a923e8c83484cb13aa1b5c14140db809201140238129015e0874048875b03ba0cfc088824501b60744328891f2436152442b90d3106e1b5c36d84cb126e0a0e251856323dd091619f893f03a3035407d40db809201140238129015e087432f80910eb6194421e811103a2083406a80db123e486c2a4885722f620d43d092ef02d50746022833f009204a4057821d01221d6c1c381d101f751949ee85ff01f6214a0e8c91f03a240a490d42238bb6117207dcf87219e09fa048c0470122127c49c4091809201340228047025202bc10e81dd038210f419f81110ab2127c30a938706ee275c4be8a71120a242413f83b501aa1d4c12f8197165a2c3407787dd0fc2059c03988370422024450c878501f613320cbc65f0f1a1e547c38887032e2cb210ec1dd067e529c352897f13b2280453a821d21e629b210ec93b01aa411411c8a3f10a60e7c7c381d18c2a2d8454f827e815f04a40579300832f097c13f85ff0ce902be0948f55266a0354023833f008a02bc2ff827f04be2cb43f0885b093e4f748d140af82524cd47aa8047093e51948d14047867e01140268049048a011c2ff8273015e2a8409481dd266a3e943fe8f5522964c040cb839f036242bca3a829f05023cd470393ce832f197c1da819703a229dc52086430aa61b7433741d1868e1d5c50289f313f61b7434a88ac838b08dc4bf419792e6260c4c089790dba1d44321869513dd02be1228111002a00440078197038a4fac12c80af145e4cb45c7954d0a3227d406a855501da06843c740af838a074416280ae83a30cfc02382732296003c00a8011038a4fac0cb824502220cdc34881d1060609642ff8387074e08744ec8349070108761c383a7043a1d5c12c8bbd06920ed432f82230a6a266c36e88ac843b09645de83490446269a0e8c99d043645c414883a70f3212ba057c013067e011c139914b1f66003c00a8011038a4fac0cb8245009a012415682fd03a20cec10e8225015e29340238197050502be2ac804d009200440574283809a0124008828304361564057c29f22ca4c1483680af1132107c2ce94308507013402480110ab20a7c140916520da14bc3798a49133a24c451a89cf03461b8c86241d184b217fc399873b0d5a) (ReplayFast.packedGroup 6 0x7d45d881930182031c72188ed045a02440d987f327ea29920c9c065047a006c0c981290919064e0329191047a03f409d801b003a031405f88ed2ab2234c0d98192835b0074aae41ab803a24020c9c96d1ce101ee03288fa8037019407e801b070e06e44ff81d5109e200c0c9805f147a06ac532807b252506ae7b590dd055a3fc45124193835a01940fb80fd14de0754424889d00360e1c298819314e23eac36e81aa83ab03f400d81d5075629c20eac0fd03aa14c40f0805f147a0914532807b81fa158c02f81b913fe06b4032823d003a199c0fd82f105ca1c0c77d807b06aa4f24207924c80f73bec16a832b05ae00842dc85bb0b6201ec1f28436848b227c94c8a5f0946512a0fdc0650cce03f402f8a3d037227fc0d681fb144a0abc38181ff086651820fdc05f00ca08f40a98355279251242078efb1c31078607e81b913fe006c537839f147a408c51281ad047a019404593c883ab06b403281f683730e9400d41ad86ae006c07e89ff032629c41a88a2506b629bc81181ab873e28f20c9c3ab003703f403281eb15a6006c21c89fe803701947a4823d1ffa03f40c981fd0ada292c11081ab05be444417782e9003651842ac81ad06a20b520d6d42d18bd006e16f81ad295a326400d83f0835707f42b688eb035a3f320c9c0fd00ca3d240d981fd0a6208f48888ffd2a2a394407e951514ca28f40c984ff14be12e42528e48832729c43718a6f20463eac51288a5101a227c94c8a5f094626e20c1c0cf12c22b4a09bc3990582499498f815b009206e4a28911c80b72df458b400590ca064a001c26f019602fc0f6805b03c201940248003000a2b1c5ae848f0941001609b81830006032c30a84a106b20784032804916ba001413c8a88800b01940f781ed026e032c30a81ab00920d648a987110ab240342e382932b1a143400241838006032c09b81ef030608843298ec4830702fc09b81ed00b607bc0ea81e100ca01240c1835d024e1b3c554418380ca0d2c8a98c9c800704dc0f781e100ca012489b85a50e66230c001813704f209ec05f81ed00b62b1c20a400383de04dc0f085a50e6207b414991030ad6032c14e827904f61ccc89b80bf00b6070402480b1022212741fd8cbb03f60bec1a593ef201a0914213810d00a2171c13182df1d8a34740c18bfd1852000c5fb418385be0cfc0c1426385be0cfc68e8c0703070a8c0c141fb809202fc0f081fa83af4d0450041ab9722472a09bc1d703c2019402481370a1206ac59f81fb80ca12744b541ab83f604dc0eb80650822104c0d581ef03da142424f80490526168424e805b16ae101c2ed812705be2ccc0ea80b102220cfc05f8c05188e245402882631caa066413a82a393ce3d8c11b82a302da28b40a28a310286081c4e442a38f461e94787889708ee03b491080d50d2a274a131d217136d06ae0eb8065026e14242d0849d03da016c24f8b5703f6101c0cc8413024e15ac0248b3303de075405880bf188e188402882930b6609d472a818386960d844f38a3314d624fc52d8a43035608dc06b8866826f0ffc1ac80cb03f602640248b3303da07bc28081370ca6563c4fb413780ca07540f781ed03f61acc3648099017e032c024835922a607845ae850104de04dc20385db0d861b1c599805b24e653d429394410c5e162471f858508ce563c0c182bc83f7442400d41d780922ccc27d84f500ca07ec09381d683f709bc20e41d783c207540f6805b281e08b40658049059507369d484a083272f6c6088c2c8307178c2f28d8e82ef1794131412b85ba0c1a094c01d0325048e00d829e821b109cae140f1a1be40e2032c123025201940bb810d03b204ac8b180f1030e062c0e6823d004a0a7c5668183035f11ac20a4183821a04a4091806502ee03f44f8801d059504360328025030603c4032818b024604a409580fd047a007408682cb0b0104367d681fb053e06bc14785af0b7640340868c9c830701940788187031608f401290e1019609bc14f838522ca0fec23e40f180ca060c00e81d7047a03c4005905d014e04a409186ab03da07c407e83fb0ab2193a078c065003a048c09481830d56061c0c581cd01e2029c122c415179a2e7421b40f180ca07c4091812903060a6c137801d0d5607b40c3818b01fa07040b18291094210f45608d8d194a00bc03c877f0efa1e1c3df80bd1a36450c493408f85ce3b3a032c0650a0e01940e688a080db1f444f4826c80cb04ac07e84b1011e01b403289ff04be04ac07e8929049626f42a4926701aa2d6c4818853070e1b5c39486db0dba3e1c4fe89f3055606cc852406580da01940958a0480db03f403280f1264212c412f808b0256048c094823d003a4dcc0368a71127e277453185112692099c2e786ab0a5e296a036c23d01164dcc122806d01fa0194078932102f2023c258825f024604a4095801d13ae297c34a82a304ce173c84a905d13be1aac0538a550cc20b6444e93e714ca560c874928b097616ec2d8911685b3275c1da868b10d21b6c51e8a6523f63b841b542a38d2a2ec4512923124410916078823d011603f409580650962097c047806d26e64c842a48245126a1a54151892d246648c47d842a3924a0ed40918129003a099c2e7909520ba277c35580a71266198415186ff10f6204a151c6d70db61b7449b82a3125d091607e812b00ca)) (q (ReplayFast.packedGroup 6 0x63c0a8814f0e4d207664b89fa8f6f1544804885510f61d5480742a98cae0aa2353c185163917ce00780192812090434d45b5874e02663ae85b5004a0d641a993811bde1c6c37585310d4e3b042da87b706b20d4c0128def0dce1bac2f9835b160a026450a90848f6f16d40128def0d4e0d641a98abd14ce472c38d85310dd617cc3ae93810f6e3b022dac5590b6917561a08956842f25fc4be891f12ca232c46789730eb6085a289c5130ba9085e3c9900a81e3054c07841df842e2fba0bac1df02e901061cc80408bef08cc2fb45eb871a17aa409c0c51541143608e850c90170d4c5e341db958a076a3e5c025053d04de1a58136802b04bc00a449189221f2a1b9c73106e5010e03280429013000c4f0480180ca50da00ec3ab0039033600180cc8e5316bc3944099958a02621bec06506f90cce03283328fef2b1495a47f3958a3dba131c26318611f9e2ac83c6846b162c404400d80ea003206dc23501b51f6614987f6887f10f421f47b7973e3b7a28ec2df0a391e8e21e8b5283bf061c0ef478f8ab251e21b9c73d06e50f9e24f83e68f0f2d44291420b8ea2082a394c5b70e510cc660b8d8b1aaa0cc474647858c8625fa2c4c3b30b11136e1da8315062e136a24dca9b09351df625d924c855f4cd415747778b4608b23b7c45d1ad11d9654893dc8c4322ac10488d08bdb090c9d6822c87a7188469d40c987a60322020d2a70bda171201fd21d10ae1fbc3ac834502864964890913c807b00fc020803c8e9310bc2504737a3563ccc4574735889632fa048c5c31d8d007600e80908a6f007429b42cb803a0b2a1f8c01d07e10d9600e8364853b007414e410d803a043209bc01d026d0a5e00e82968b2300742c846ed803a1bb2399c01d17451ca600e8b0e8e4f00746234723803a23da38fc01d10ed1c7600e93ee8e230074400470d803a4faa313c01d0c4d13ae00e84ea8e1300745064707803a2f0a0bdc01d02f51bfe00e922a87f300741fc41e7803a079a293c01d0a4d1b8e00e8e388d5700743554367803a0d9a0ddc01d03751b5600e95788da700745bb46cf803a4d72366c01d281d1b2600e930c8d77007497f46ad803a4be2354c01d21291a9e00e8bb28d37007493c468f803a253a342c01d23ad160e00e85828d0300747bf467f803a3c2a33ec01d1e11171600e85c488db11b47eb46638cc62e2a33dc049077d125639884948cef4cac4ec4671808a0982337c095231a070430d8811102a206c43a8425151e142c5d346559e3601944c443bd877a3e2c1c546058c0a53da048c09100c1193e47c921c8c8f0ab49a142e19fc24182147c3b305c104ae147802125b604aa317ca7d20da1d2456a415d82ba0c2218fc1430d361a2c340831e8c5319ec33f868a878309241e0462596d62b7a310c4071a7d182e00194d0884f15b42134009817200222d3c6470b4e2d020fbc04d03ed17de05c909c8bd71b7457145d5876a1eda189c0d5104e284c3f183131115173e0328bbe8b9702e427145c78b7209a4907403995320954a2d8039190917067bb8ff48b67142470d458f827e05043b7458d86ae0e9404245898d2e1f5a2c2d14b0976439c7d9458192a6240a2aac9fd253227ca2a7c9bd12ca04644c544ef932213ba2a6d1e52339150e4ba811b133914f66b58c4d089e353229ac60b0da114be7568ec5194a074c6b44525aa4a411c4e84517989e11346a843fd8b862cd21f8c179030a29f4034921e877f4e2c09a432987fa03fe099931701fe142209cc3290271069e30d85e3077e17244308059077e206c3b284ab034e4fea1bcc2fd07e2262216dd06d083d0b2e165953f05b50dd61bc83750605145681390e32011144652c89f88a1b152493a823889f31b4c44344e789760c0a249c41f092614b2271c98f12aa0d1c4d344e1893e3562222c4451881136e10887e1165912f6321854d203512c63ad865f0cea40bc9bb448f874a0a7a23bc033113603da23ac65d08e900f601e8cb888eb1d5c33a4105954e3274082852283b7076c57d871a88db3d847a5431d8ac60c721b0c13506c111a62838474888f153c468443780ca2e12213c0cb26f5106e0328fb8881f1c7c3948674880b043c8bb834b117d0fc603289ea87cb4cfc032886e870b15ac09a90c116d90dae2f2811286c30e3c28b408580ca08f42029437010a47f2157c135123600aa0aac155055d0d5603293d282eb0204043817485df01948c842e9848213e48a042e783fe3bec8a594da85cb1ad42f08adc85c3050c4dd412180ca048216cc1970ab50b5e0b380ee85ab03f44ba42d38cba1d6c87242cf85f63c6c0328710859716ec167828e857b4c5c64e42af80ca5062155c1a10dba284a151c5e50bc6364a14ec22d0e3a11a2131c4131d9509162e89388843f46fc16b41fba80e136a0fcc4fd097507de08190ff00ca04e20f0c071141d05c61a2817083ab4e9492693671995072e1f882d2837326bc39a94c08327172c25e40c7820a2b62060cf9b20222ae2057c88b216a0a9a04ec8f3041a3f22048c0652ab501ee05781ca8037022c00d82930122087c03d908d01fa006c032823d01960e7c0fc8b4d0add01ee07e806501222cc41ab89ff207608f409d8a2500f629bc00d8a3d204629c406580c507560274298856509fa39c2048c0fd047a019409d8a2500f6006c00e919114be) (q (ReplayFast.packedGroup 6 0x24840608ffb143e04f41d987b302b1021e526849d148a19747e085310b7a287c34b808b0d66021c28180fd133a29442bb88a9146a1bd40908a47029e0cfca5194451ff64e0c096867c829f29444ce8e1b22260d5c44b888d111e377c01388390fda21ec382811f1856133c39f9126824306f4045824101fa0ba49b98ad106ae077a07cca4f010e2934498849d148a11d44408887112220bc9f086b923a6291c34883d925c5021e52687570eb6293c2828a4a81031414043407d8a0a15644ce8027023e24c411988f111ea140409a89750086291c0a28d0115da293430a8cff0b9219ac334849d148a035c4058a1f28aa175434e828f0e321e743d287d7033e1fb4415831f0c3241ba021c6a30a021d8430a86ca804f24a4013898f01f2280403e89ff0a9614540408121087a053c30d804308d611bc2038c9f20663592021c0f912522804013898f00fa27fc2a58515029e186c090843d0102281420b865d0466035c3ad91f50ab2237c4718043016211f48e185610bc617244fe8f5d0dbe12a42c9404381f224a45008027131e01f4021414f804e263c03e89ff1252280426080f8824301f48da80f8810301f407c847f094203e44948a01004e263c03e89ff0a96145420b82330eb6402c429865d01ae47d404089fb203e27f40a781750241053e013898f13f6407c4fe854b1252280407c82330eb6402c42987f90a2a105c15684bb226a41244f94121804e263c03e89ff0a9624a450082330eb6402c42b8841010227ec0ac89ed203e27f4090885510f63fc450185eb2a2e27ca040c12100fa27fc4948a0101f2009c4c7854b04661d6c8058857112220dc32e80d723ea0f6442d855911be4fdc27e90d529aa280c5d586910946132476580810fae1adc31f8639194a1b6430083bc8243009c043d1db026a199a03ec0f908fe156403e8a05093e19e4094407d9252009c4c7823301f2280424f89f70172021a021c0d713fe1d6c2a588d0804f0484494804312d2280407c814f13fe1d6c90d82d310a6105c7c3882b23a6060c91d8a05004e05545014027829e27fc494804312d2280407c82d3082e060c91d8a050a9206cc3ad921b10a620ac8e983d910aa21ec09089fb0c2a13ec03e80272846085411286cd031e27cc36e81db070e07ac46383e50829076e3ad8700831f0e7ca0b4183808625a40a789ff01f224a4500875b2436214c41591d307b2212409089fb13fa14cc0c1861509f61a8c01394230d96128c2aa839f1dc5060e0a789ff01f211fc094804312d224a4500875b2436214c41591d31f0e048450181830ada28140aacb47242a05520c1c0f908fe04a40c1908f1409060e4ff80f908fe04a44948a0105a6105c2ac8b49080e53220a7c0f908fe060c0948569029d060e2af814f8ad6281409089fb09ea127c762855313ed04860a7856b140a04844fe84d112b227cc36e83b114021d4c0218969028a03e432e81830946063c5da84d4831f04844fe814f0abe1a542df8a02830728042b58a050ea6157c0d980f90cba24a429491ef082e1cc48138a09105a1cbc34a85011405053e09089fd008625a44948a0101f219744ff875b05a6486c20b885710a648ec420882b140a474c1ed814f02eb128c269904910d227ca0a7c0f9140224a44ff8969028a08dc23f88df11c6426426a86990a4a2e245e04121808625a426889291402237c471850b024227fc581875b24360e7c3c989bc824303e423f850b093e04a207cc9f901f21274500892913fe092c4de865f093227dc7918eff140a182404c40f993f2053c50180f913f204844b483451f4a0cfc90e885710a621047c3817513f6183c53f8155940205544944175940224a48a5825f02ab4f8c4de40f993f2280c090815512d227fc90e88591e1e214c7c3885711221fbc49482370c9e01d442f8a0102a21d5c46f88e3235227ec1f489bd11260ed406a865f0ab6222c153825f0502024c07c89ed15be42ac55d89ad0f9e3bec2c7839f23b644f207cc9511fc60c7c18d80f91675055624e89f882a32dfc929872b0d7d048624e89ff0086263c090849913ed048650081211251053e24e89fe808703f4021412993ee24a450089fd13f223bc415887d02522a1c5024129925227f450089f713f223bc4158853239227fc41887970ad617dc4c741219e4626f2043c0d7075d020650080cb131e02c44ff892925ae26f2021c081010e048414c80428243021c0588065010227fc49485310242159450089fd15fa402403888571db20554420881d13d904860438065047a020409489ff125228143aa81f30a62019439380c5091a053c38f80710305021e04089ff049610dc0438531075628143aa906110aa21ec29883870e021b741cf89f2810f0194090824d02ea0d52040c9ff049624a428384fd140627ec3ac86950b2a215c4298859112221247878081067e05fc9108a0502a208a4043853313f905460588c9303b5021e032823d04524c4c1d18ffc810327fc2838a030eb2092c2ca885510f6215c42084fd13f61a54032823d11be238c0a8808113ee151c045818f2792200409e89ed070e135426b8c970946129c4fe8f07140a4a047ed86430c8a18f4850408189fa27ec4948a0103c201c4043808102fa1c7c067876483c3019411e93c90b9e27b42b18b9882a302c42838a0313fe24a40f08065047a) (ReplayFast.packedGroup 6 0x81c114419b846e197c06a83b5033628a40cf86b50cea221c3ca82d70421067e11b87d714261e5416b419b8cbe03541da84db0625044e0ee954d04b23e941d38b930cbe4cb406a83b51e02066c0d089f526e20a047cc87e11f0e1f7c3ca887d0e5e03b433a85e10a3202dc0e182e50d6a044c1e940afaa9a09645c9865f265a03541da898112e2233c465824d0d2e21740cf89ef1e1e1f7c31c80ed01de02dc057424d9726197c99683b5130225c434b831284972e3c9968fa5074e28ac5c983a52a9a43dc114c49f145d086e2098d69042702cc20985591d96102c1788e7d0ee24e3c291801f194a110422f8eac840b0f342228ae508960814699420f8dc2049c393420b88561d220f9c47d1132086c72841eb8c0a005a029cb2d1116014a03fc00f003201fc34d41e184ee108206bd0ef10b2220c78785510ea6197406b90f5238647d47909119016e0b420edc45b2ace12820e3c45b0912443c2ae84a08367035411b85a88233046450c407580ea13a20d1c6810c6a17120cec7851305063e0ab8132830f0194353418391a61dda0b8d4150aed05864a48947128a082c4a1415587560262053c1a11475008600c8021014e0584116414f987212b4680414b848619c20a4c97d0036268a0a3c1f115b6166c5b741318a2225da090c421156904562e5933481f30b7c09840cd980602ce2098e1a812311243ba4037838e00dc8b5407b80f6010a043cabf181d01ee2818075030e15641e3840907f601ec60d8bd9089230a203dc07502c63294048807b1d3618ec6b3407b88923a2c31d947c80eb14e4066405da39e0424a0e822c8087056424e815900fa15ac4ce8043148e0174527807b028a021c42387a70462009c4218883105a3c3c41f884b149a1d5c49086f711e223d44988a4501ae3c8481391d3223211d4076807507b618dc30d8603016202cc9f990331eba19241d3887316c2242c1e984ab139e0a0452481c30392144a043c05d149e010c523807b02b201f434a91250946021ca0f8b9b1491021e0cd8043148e01ec02e8a4f224a128c526814502b201f42b5899d12421a544988b9b149215740de8b2f146a105c24e83b1148a035c752407b92ea010c523815900f601f6498815900fa267416a823700ba010c2c5801b047e29345278a510ea2291c9528027010e29242af81b3074a50a485394c30222043440491bd0146139c517871d08862452043c7510d2a2e6c105820f27ce20f4334954a80fb0704528805d149e010c52381590aae01f404385bd12ea046c95984a514924ae451a8147114e17aa043c07d02b2294402e8a4f143e48144ba808b06ae3fec2819443025a19f40888ba9038203e41c3821b215e4a9c7728711010e3b2207cc05d149e010c523855703824abc6b48a492356133c41d87b1028e0a2450e407d80ba293c0218a4714a2155c0e0875102b2213428185bd0116287ca51814f01f101760218a4702b214044058a1f0d3a1d844e78a4d0a0a25d403e856b141229443cc8a4917361b6c02e407d82b2140430a8b1f00fa0562021c04302b204542de8974822b010c0ac925d07b212745228931022a1ea441591d3149904560a4815902421d7c021925d09ea04544ce86af0a6214fc2d28a4904261ba42494149822a267408d81630086056427a814724fa009c09a9226828f26744908a3504363faa090c115133a046c0b1804302b213d47a284a3124229444268557099620ec3d8890f24fa28d208ac04302be056408a876109ee527c50493392989045649881590b16006c4ba82370ad629440e080430616293c3a88a4d093a497452283d901ae197480c848500ea20c441587e30f2e21f407686750c02273c3268b970f9a43c2021c1590b16287c4e78121003615ac16a849d148a29343cc8043145e050c3308931149e1a5c190823714a203541d992d5244205c408a86f1112e223444a8795105e1a2c44180ed20f6103c1e091188087010c0ac4121949a056409081471492156433c4147933a048449889cf01aa287c0ac8147029612740a4414b876625d451781430e3104864ce815902421a8c0aa41478d4605540ac4121939e197c5288799143e05645278697028e29242ab9205115225d451a849d0241051e50f86970f3229444e7865f0766056436d885d104e3c3c0a3818280e700bc039876c828f24c406b83b311e223d449081a31e4203b43da8951005e02cc0a5814682ab02041ac90f28293056452281550291060e24e8a4482b3273c525815912ea24c447a88f1149a05d632f80d5076a08ec92987652a4a519424d885310be01cc03a8f871f32222c30e809302ea4ffc05782b682eb25443b98adf0b1e1f3a057c0d5015d0566526865f12620354525823b11e223d40b192530eca5494a32849b10a617247c387f91f32222c2f2805702b102be0d0819d015d051e0a3876882b31874049802f00f21da43bd877f0fa6218423c82b91441055623f83570116128482d807b148d0526281824115ee127409480fd133a140c1208af71492156449085bd143e1f543d68a3480f724c424e8a4501ae03f44ce850304822bdc52481a31f8a14c4490816311e223d425281550252020408f8a4f0d2a01ec26580b7016620cc41d883d0a761e5c26a83dd02923c820aac3570116140c1208af714921294498849d148a035c07e899d0346))))) (q (q (q (ReplayFast.packedGroup 6 0x49ac31292a91a1d062602e813481c70a3c5be8b4e815709948d58e6480bb01740c584de80bb09cc182818b030a101c03288b5142213f428185590312058c02e8187038610f424c80e315b602ac72a827508ce46ac31d8e6483871284245874d008e06a20c3c47d1132056202ec189080e0c1415582910316061403288b50a0615640bc816300ba061c2bc81db0dee070a0c3c065116a28442818499030e038c56d824d1df25462126c3a10ac252f20edc579008e15c43858f1503cd01760ed845b00b9070e5f281c3087a093491f4305830a019445a8a1102f20ccc229849901c50aae0c58185080e019450884fd0a0606240bc8163004e09cc76f81f90ab24e1c14f802703520c14218871b0372034c155872921090c1622a8c992b460bb46a98bf1005201646ab4301a72200a2126c4a103b604220e1d3871806070c12688851c15070e0e18c028077344c688803b187d08262278caa835331bc7118e0f0ee234e201dc8190f1600ec33741a59c7a393c0e98c74822725ec4bf88ef12ed029e04c83870eba16ac2da83a1004e029c0894145828a046c0b54073841206940d4849b00e61d92174c2ff05d10bc617f804905e20ba61ac82e9007d0bc61a5812f0eb60cfc48f8923200a24b201fc9db12ca00fc1a589c485d3009446c82d485af0cfc539930f069625fc513900513490b5636093dc85a729bc512821d86ee29b44eb85d904390b4648f82b7867e0d2c4969285127106fe4be8217076225fc4c0897112f625543a5897683070cfc0c1913d13ca28944d1857514c9060e09e8143030606fc51284ed144e239c3c989c4855f3a542628e6481f7107c3a7810325b6044415b8531055e009c28483ff0822104c2b893ad26721264279813d2a020d7c020912b04be0ae45c9932d1eca0edc5c780dd01f50ae61bb8217227a29bc5648a24842f0ddc10b42b78ab20a7c23983e103350abe16f8f0117c50aaea238b4e851f101c23e42778a5e3b2a12ac357004d08ce1818edf004d089e18081cb004d088e31a82158bb617120f6c3050446009a0e3d24d05e63f320cdc3f30612009a0bdc00303da0c0a068c2df23b5019e357815f157627c49ac806680c70d0c03140b78c8618e40bd875b0f761ee43c18825016e43d446880d1084502de80488591e1e214c415823b016e2c4c8e991b31e4105ee300865b0cd9053e05c844680ab1b740d083b100aa0c5c18882112581015636e83b1104e0154401830f226904ae6b3807ba35639ea03ac4130da1015611982aa804315643af80550256008403d92d30e2a1b9c2cb8a8502f615ac96d856700ea421203dc12b004201542ae8567093a01eca44851f17cd04ae01080550b3e15ac095804d093a098402a8567004204ac80685ad0816102413f85970b3e16f4036412b8256053c1d385590429053e095817b0ab200843af856b029e4b6c2de83a720ae1c520a7c12b0ab2008402a85970b3e159c2b58f5100fe053c0c9d23f008505ee2ac839d0fe9053e02383a7077d01fe03f870c8257008402a85970b3e159c2b58a11026a022c34d80471c3504a68ae8f671b3d02062e682550f8a1e044f3863b0f5631542248330804315ac02a85670aba02040108129074e00943fa875f0e2a1b943738173060e167c095829f23120d2c466412b82564eb47828325045904a60408357004102060108309074e008601084091282015424e855d0b3e1d7c0c9402180aa165c01086d1025215ac157849d00aa15742b38081051e00ac3fe84e302620d245344081825215ac157849d00aa15742b3808100561ff427181310692009c1a3897a810315ac8ed4021893a01542ae859f0ebe066c02a8567044e0a640bd83fb0102127409485970aba167c2b5835d21ae053c0e383e70a3e008421a414f8ab2476c0a7422780aa165c0c8d01d004d05ee02a8567008502062b58080825305ec39c805502f6102c094855d0ebe2c6c4a0417b80aa165c0ca859f20761d7c094837b044d04a602a81c70252165c2cf8277056e06540c88299052205ea15bc27700aa1d0c2cb840321aa01542ae859f1282231425c849d24e509de02a840b0b2e04a42b3859f0322054c1d08433044f2be4013421580aa071c55e83e68337064c4a0412980aa167c2cb819b0816157481d85590ace1d7c0b9857f093a04a20cdc0550b2e15142ac875f0f363fb402a85970ab21d7c3c3871480ab066c38d805503370a6c0cd826f074e08549ec86e70dca089c3648b06844f140410ac19b0ebe3f041c2835d044e169410a8fd30e26473419e86eb080a130a113c75f080e0ffc20885db0e45066e7e28277172a1a0c15b875f03360e9c113827722963e9215bc56b074e04d2113c49f04ee1d7c2b58227093a02cc3778679087d089e2a1802b0bd22e541134277874e09dc341875f1f8215ac09a91db17890a3e4ae8a0284ef1d7c13b82150b4a104420382690ebe176c38342778ebe3f4c19c87130cf21b9c3728373267209a438887070bb6101c261424d83860f3c695863b1c05092e29e84512451070e40c88150f8e21d40e194351c4244fc69b41c396c636a20cfcc4927f2322a0cdc7130a422a4a089c11f1fcd03be5c9865f265a03541da819b022628ac077878d0f2a3e1c4438b2d0cea1a2c18a86b5145103be996823701aa2e4c19f80ef00e2156407d8f650496) (ReplayFast.packedGroup 6 0x27c9b88e17097607348bb415386ae0c2409283650e1a04b40888559027a1c6c2988233124a245c3ac823b106a0f340a98b21096a17fc13f83f11fed054e2398f4e827b02544ee41279c3600440154095924a02544ed40b780ca0d5c0c080b7035a05f421c409593b2049c11d88db11ae259490e885710a622444158095004e3d54a5d864f02a2257c30186010e561a4c77f9021008618e43dc881f22b6474c0af409585be049c4b2921d10a61fe442b883711ae025411d87550dee0e9401f85d9138a152425a85810c06180432186390cee19a4065813d0222253426591ab02a6272c3f4816f058234820a9c3cd076221a431486b5077a285a09ec3a50ab2032c14f828111ae236c0e0822724ca0c7415689cb0a5601cc1b74127812a08ec03289d9024e02dc09e89c5225e009c21c81ad02fa060209ec065047a054c5bc93c8824f08ec19f920713a6022c17740b7819e2cc40388764812b262c4ec81270aa24024429885510f604f44e58043016e0e6416f885911063c3c424882b11ae08ec3aa849913a2446479091c30a2a43d48e9863f005e02540d387bd1022095c0e783d302df4024429884910ae21044ed885b04761d542c084b50df619a42c489c524fa4ae44e98eb713a902de4ed88db0aa2235c11d8027071e48d488f82e10c7e1b6405b851502bf12644e8413d8aa21d5436e838d0e0104e683189d4824f27642a8823b0c861602084c0272a7203fe008819a81f7009c58281ff038d03be02682ce815f03bc05740ab81321d744df83a1120d0206386819480bb502496d8413002609fc298801100ba09b497086230b5a17e41af8375046603ec040821680bb004c8c592db05260a54008926f0dfe01748b2815d0ec602ac040856112ea011c91f40aba89a15ea040c1632316104c009827f28124b6c149829500220444040874f0b32090c3b18561077e057402380ab24de45940c940ab84fe097c2988293052a058c13686230b6e0d7c25082b9027a04240c9408180ba09b497086230bf23da202ed26f0d5e017201dc3f1046500d62cb80130022104c13f857d16c207640f28acb0e3a029453e803b051201940308035273e14243b1815f118246fa01dc1d903ca2b2c00884fb06ce0cb4119403583ca15f40088b6103b2104c009827f15961c7453e80a5015a0194030812f024e12642b7803509ce14241b3849515d500d61c084dd0bad004e2cb8011002604bc093835905f6062c012857d0a12101c2ed803501021fdc2b28025053e2c5c0ac943107d200ea040c0250ade0ad403e829f286253dc1f4868500771aac24b403580220d640c58377002609bc1a580250afa104c29882df022212642b68563053e0a045db8035005a20d44be82d3056d00b699085f514dd004e00883590316009401d8021157a004c026832880270444008857d031600ec010826f06b214240128173225600b424c80810ac22af4a0492db069614c43cd83ff0e9e17f407f8013053e0b447ac8183037d02062b08bb70f9500b6008803b004209bc1ac818b0a1200940b9912b05f615f42b882b5005a020420385da81033f1c3e5402d822214c40c58011007600843c7857100860bec1ac8509056a1cc4137802502e644ac1a5857d08260b7c0db8139005a0134111828107fe0b446ae83fd0cb2020416982f105ad00ee8c2845b080e004416f84130afa00940c5835904de00d421e833f0222127c01d8c71155a3c6412e8e26807700442b989b5031615f498c931b05d24bea01ac43d1ade00d49c7849f079e14241ff8811007613443b38f671aad017698282da80230ffc02e8135080e0174008816f04de09ec209829b200e0a6408880ab000a1ffc5f840ab83320cfc055843b037605dc1328d92837714f4125851681570cfc0cc81bb235602ac74341bb9a2a354c6b8873f1ae505be203816e83130914773416f80220a6c14c81a900220174803801522a6009c32a8b4a828307448d14011804e050476f810323f20504008816d84e6137a008c141004e3b7c13f85c703ee040c02e85590bb6004428e92bb0293003c14f40118282009c76f81f70ab2176c13f85c702060f2c14f8655001f003c00882cb04d905060c4826f00ba050401080990fe637ac1ae4141880e00940c48003053e09bc13d8279067e017401381110bb60524298816f0282165c53a897f14da075c28690db20ea0a2c251816d14c10506013829f0a622f942cb814113ae27744b29345276e143486d913d0516128c4e9816d827a189a0a0c28102da0b540a0891e82db0a0449c8f990fba1e8441b837712fa54547c2933d02da0a2c52f84a3027a13ec0dd84ee82df303472d8d4502c305dc6c14149804a052463b95a2829300940a489d914ea075c7d6823f14da4edc2a48ed11ada24ec0e282350ee220d20a4c02517ca0cfc0b0814912ca27749a282370ea63eb411f89d7227a152441a820d11a216043b88d6c8293009c14f828103820b540b7814921f20cd20b7c29f05023e647c3887d0fc220343ee87eb0f420b5432f8199046e05b40b78f850286070c5388a5f144a081c78e90ab01560ab417a41c3847e429c27a849f093a3eb452e8a6314724d942a08a5282c3247c4928efd004a0a7c140833f0cbe050449c823f214e1f647d686330c5e127c64c84f502c105069db913d1eea1be425881430282)) (q (ReplayFast.packedGroup 6 0x2004c32f0d1d001e06a80ed0eae065a000c00104f6000400382f904de00940138009033246ac64c807902ee2e0c08e866480f3131c6658ddd1b39002603182630ee22f7a003c00105f2021413d8e8702ee09bc6c440018ab2000403991ab19320ffc0d480632356001c01e85d31dce1f143c084c70cce2e041578ddd1d3d001e00286591bba4e12000c559297e018c01e81991e961f143c0809d012a33c407b80790002366c13980070cce0024652400780c606546788975033200f4a5f8f4b0f8a1e0403c80070f7a206c2ed841504fe17ec291801f08b64ce494e850b0c2e1094733409d80c600f404281991dce1f143c083ff1c1e199c5c08e64812b018c6154037806e36ea042c063182901ce65287711d95018e13c8063004e01c4066807307920bb41718413010a374c04188bb02061c9a042c063004e01c406682ed0816156463d82632b46113c7194073842601c403980cc80fb1d948d14073808a018c01383790d3d019e00886d080c7022c20580670106018c022820f00e6127403384130ab2018c022804300fa286c247407d82664c5c96d82610202167c278407388161564138827900ce018c02280710826020c066820f10fe010c03983a50d52123c0f583c680e7063c3504067893e10f416f938f0106104c031840b00ce070438e80cb011a139464040678932052c031c2790425017e5c98a2b13ea1d4c36e80ae807f4da43b08bf5119900be3d7821102ca243a011c2811f32003200dc1af09410056006865f01160ed4032823d05de04ec00a81f5004e48cc00d892d126a24f43ad86970046223488940238fda1a2c97290cd0dae191c497401581160bbc006801b016e009c011802f067e0052017c23b01aa197c9ee849b28ca0b543b2952510ae214c2e4802f0fde3e1c44585e500ae01e43bd87830fa61f244388fa715be181c81192e514c5008e06a8221003a0eac24d82d501620a040914015811608f4032813b083606b4598837d065607b2006c0150086003401089dd0aa619dc2ac8ac2802b127c006c9d7001a0e1c00a89db027a00fc1d583a1004e262c91c89ca802b11a401189dd13ae0034033839f131643bc42a887b10ae20dc3f587a1070e0e642a7802712ca1c942a8835f0a1a443454a9069099e1b6400a402393ae24944ec875b001a0e1c2ac81550742262c4e581a11cda029c0ac401587161dc440882f70fca0afa006c0150162275c00686f700ce02543aa8559124a08ec011835900c606c402f80cb073642bc32989650cee010c364823901be215442c841710523c3c22b83cd0bb617140398071052609fc0da826b0e4d01ce07484a1019e466c1f5849680c7275c0068015124a02c43aa898b00c602744b24063801a275c4c590ef10ae210404a801500461bdc0338293100a271450e899513aa512c031402381621bdc0338095004e008c4b2805f1316047c7c14023804e02c437b8067012a1c944c580850d4a0d4c8f382cd0e4d00564eb800d0dee019c04a802300e60d4c03e819b100a1a941a991e7022200442c891032686425c00a812680fb1bdc0338095100a009c4b28361131501ce4eb800d0dee019c03980270046259403e89c4810b2714013807d8682050c83a407393ae003404a835900461944039811112ca27140a186150472215c3d088410fde05ac038827f04be467403e9417055a0c8c5e8869d13a501f61ac89d5289a325c4e984fb284501ce4eb800d00e60252031cc9713a5008e4eb800d012a1acc37b855902c60d6c033892513b2021411d898b00c6008c14f828901ae2744184809513161bdc033812d024a0d94355807d09fe06145b789d3037a407c4ea407d86b63e6c30885350081008e4ec86f7004e0e3c320813900fa505ca8f845b0045018e00689d7012a0d6c042898b13b2249411d86f700ce058c3598805004e0e3c32080d702be01f2006c9d7124a27644ee8099007e00344ed802727ba215c4488063138a0d44084409d8a96046c310407386b20c2201fc559074e26fc01f809f0019019e4ee89cb00ce01cc820898c80e7272c492898b071a1eda033c92513b204f42a4900910a62154424887b00ce01cc1ac83a50086120404e80a9097a17fc01a8b1e815315644b784fb0dda139c8f7409d8086156409e89cb13aa25bca1384fb13a501ce065843d0a92402442a887b10a61fe40e089cb0dba156409e88d711b6019c1d2858d091e2594140807306de0ab4994406793961b749a29068807f02644ed400d807e3d5401f8027124a08ec4ed875913b2235c46d8965243a0c6442b89c50f42019c4c5854f0462543c106813f0d7a152c06d8603029e20d400688191109019e030826f075625940138559023a4a944e990ab0fe61c6c3339339142a019a01fc9db013a249411d80210ab227644b283a7007e018470d898b0236036c0a8802b016217fc9e1805d16c102764ed81dd067e24943ac89d9131625945c7854b02362adc04e86211396059c07283b11161027e1ab813d13b20e9c18485592786054c04f818502f215f453e8b20813f162c2ac815300320d5c1848125025a04f438d8531046605cc55e8925122e027c59080ad05120a3405480a50e8a02847f9821f22ee079c2dc8fa11c2e09b424c827f138e17fc8e140a186ae15641a6903904e6176c2358996813f162c05080c30146) (q (ReplayFast.packedGroup 6 0x4e146658a9303aa4e9456f84771e7a15cc59e81b2807f003c012806305f600f416f825b0f86201c3de87c9033200341da8001055a3f349c28ccb03aa4e948588adf08ee3cf4987865f0d2e3f8c2ec93190fba218c37b8f311f31005e0078357004a018c17d803d05be09ec12d87bd0ece176c1a5826f06b200043e5810b0a12134400b804107de0534a18938f1399005e000800f0f960a0413d834b04de0d5c17d802522ee018c01e82df04b61ef43e48199001a4e1466581d5274a4dfc8588adf08ee0b5410e400f80020424007809d0002005c01f809f001e027400b803f00fe02bc054823f025e019408182df03820004853933900e6033410f839116c2156424f808d015a0f1c51784e5142d0336007823f00022d840d8828904a6002c36940738c1a184c5b0838900e502be11f81030c2214d415988ff0ec2076402088cc8153018c158407f807e005c007809d000201fc04fc1ef0526118a03fc09d002e00fc03f8559001e0194081800d00020a7c1b6809f0c1a184c03994d7051a1004275409f80c616cc040d32d1eca07445c9407f801e0194030800100c609fc3688ad7010100fe1628001013a325400b800f05be156401f82730b0a01fc0f78c9c80ff0a7c8b283c72b2100fe097800100c601fc13f4017813a005c007803f02da003c0328061025e0004031827f006a2b5c1c98eeb010208fc3448b608103040c2ac87630bb60a7c085808106ea161c0204081a762233201fc16d0101005e30a800f013a027c097806502060004031827f006a368c9b48ad71dd6005c87c803e802f00042ac85db053e005c00c826b00e5005e0858559002e11f4585409f825e0b141e186a5017e020413986c50d920d3c315828d0d9d0206097800100c609fc2ac807f8bb60cbc196868f07f202fc436407382160104a80400f80020424057809f013a01cc000806301523e6c00780210482416c2f9807f0976020406180a30c1a184c36a857719390206120807f025a020414487328103008482b821f0b7216c45b08e250ab2127c36a857703e5003e04e8073015e02a400080631f3600340668293162a003c1648b4d070644c439d85731f420412007c559033200040318f9b05be0204a6892df1c2e26cc38d8067001d02060b180630186020402889e7185503362ac809d00e6027c05780a90002018c7cd82df04e6040c14f80cd059242bc38840cd80c62abc2ac819904ae1f143c08f9b02c6000410f91772a0245942dc85b10d0e3e8400c86d5078e07cc2b8938f093217bc61591b316223612054c09d000219ec05440b780c64cb47b28b9301aa1d6c16c40a98ab2027c04e807300020a7c05482c905161c42057c16d013f0274039806304fe467404f80110829027e031827f00e6467420a855900e6018c04e84650002027c149857d0cf6058c0c28179162a22f4386805113ce09d204fc06304fe0274000829f013e04b41f8409f80e6000414f810b013a018c13f85db013e02a402083750b42161a054c10325b6540204fc07300020a7c085809d00c609fc16f82430fa201a42dc85dd237e0dd4144858704a6027c02e871b0ec5027e04c809f087a06e4023857918d6382204fc6b300c62abc9c790731d0d01ce000810900e602740008411192a17fc04f8bc70ab2018c06080211ca2546c33d802125f64c6c006829f0502381a04fc411192a09cc0068559013e2d1455e80671ca1027e20882730cf60b7c2ac819904ae1f0443a8c95001a0a7c8b28e5100ce1bdc55e817306760894079843d25b6421430b8649025501ce04f806304fe09a404e8103000201cc06080a90ab24aec54b85db029102a603180c104fe0cbc1968001058a2b5c64a806304fe156413485db053e0fe47e386310c5a107c2ce81f280e7027c00680010ab22f7405481090bb61b44031827f065a099c1348001192a0b141fc8081051a0a7c05880a31ca201cc0b981a2815315642ed806304fe09a404e8103000202a495d8149152d02a612185590bb6027c368806304fe0cbc1968267013a000464a83f9014e094c024829f22ca4c1431881f3083e1d8c05494b1082902a6121822d0bda146c2b08f45008e16ca04fc09d00220b14031827f065a000404f85030002004464a806304fe0cbc33d92db0ab22d8484293050c622ee204fc01100c609fc13382690ab2176c2e2809f0e1a0614053c8bd10d9027e2ac8011192a003404f80670b6a4f0c02e867b16c1027e00882df00c6303472d855908ca095c3e288170cf60a7c8b286f3240238ca04ec0010335019e031806680f314241f4842f2a1501ce0318007a5f6546c003931a80cf4bec98d81d12631003e71f8d408003000403382fd25ce4364008800f04f6018c1cf813517ce2a240ef4067801e0d4400082fd002204d4803839f1df63272007c00105fa0a4414c8011001e43641af855900e60272007c00f04e6000417e8b7b020609cc0318299155e00442ac81991dce1f1440b806701e20d7c04e8ecb07163292033c01100f204d2007c00105fa0044031827f1fee171c136800105fa195414c80110ab2176c031827f1fee10542e3806702060cb4197800f2962078c09a8ffb013e0d7c1d0824f013a1d8c31587e72355027e031855923be0eb465488b30e1e061a04ece89191250fc6dd407983e23272033c61500020bf403340018532) (ReplayFast.packedGroup 6 0x6600c800b008200040bd835708de3562025c1c9072d00660318019080e30aa018c04b0015006620480190965006e76781d31d690066203803100160104088840700320b7c9da87bf0ed61f143c087bd0b9a00cc137833f0002008c0328bfb08920fec00d40658b9a0fec1328c8c804732942288ec480371d9c6c6930b016a08ac3968e8b022e3a4200cc0190046002c16f93b50f8a1e24019801b004a00042038ca31c9e3b0c57a94771b8e019475540238032006c0128407194a019c011406b930e2afa033cec500160b7c9da80330f86201c3e28789004a072437e80bd072a1fec046835f0c2e4212011c0230085019622c94f680970004183404180160004183801b8532101c04a84070062101c00d800b05be102401282ff00c62f2c12d87bd04de0004652845117f6366c02b8c7f1d8a045c1488ebd1b92024c1154031804a3b2a00dc043004a101c235845904ed00662358042801f0a8418d400b80160044007802700021172007c27b04de002c00880311d91002e01382eb0003000414c800f0003000400c800b04de006c0fb81908063018c6cd81771855008e72584590349006e01380010812018c23882f3181a058472d400f8002003c011801904de0004204802500c62f2c0c487bd0f92006c1858dd680370064000840900c62f2c018802304de002c1ae86b31d920fec00d403180020fec00c8023000200c4077806300320d44005824103fe40ec24e81070b3a130a018c001001e002c00c835103fe058c01180010812018c02083a1073e0dfc03580308083018c000840903fe10cc0d784c28063034c047401b854641ca00cc0010032066c00581f68033002c01380011742003e02683788017003c0008019004a0bec137834b00160a4c2038b150036130c16f81e90002032c57f85b10b5e101c204824504ae1ef43b387d300c637241fd891d00623a7475680731f3a11fc1af804105b900c63258f7b09162d7a00dc00b052600641a58001080e0b7c0128409048a095c3de87d3058600c48b9804b231216c404682dd06be006a018c00b08de000200dcdc914423e74755400b80320d2c1ab835905f6009400787cb0216008c032800b278652a4261810f267255a42968f3b0912122c24e82430ec60c3447e400b80ca008c00c834b001e1f2c16f80250002102412282570f7a1d9c1ab826f00c600c401082210486002c03f801a8017042c0058067097653b41f783d529ad019e2b88e1700ce4592018c01904de0d2c16f80250002102412282570f7a1d9c00787cb0216008c03282fb00c600c44f183fb094201fe23f8e9d123a01ce88a83e300b22fca018c019001e1f2c03280250002008c2bc849d006231fc02140678592412479d83ed07d607ac1ea8fc680cb00641a5800f0f96008c085800105f6019426193392ad2208a032c46b0001014e06a80d9017501461638250808349cc5af40198ab2008c70d80010812018c13f800d001e014c01183090206019400c8041180a0b0c028802100ce1c2482d8ee5018605c47e0406780422e4c9968259093e28ac1038a2e80a31024031827f180a0b0c14980b1009a003405b8f9b16124d2c1e8873d132d0106000800f00a6008c184806500320134204806304fe003414f8b750512094c1358069008208bc0288221122e28ac5c9932d040e0f44517405180c601442f9840900c609fc8ce82df048a095c3de87670486058c4f383d1094211fc613885118310066204806304fe46fc2dc85bb0b6209b400c8b09210901960008409001e008c1848103009a018c13f82c104ce0cbc196832700ca03042ef806301820a7c53e823f02b90196026840900c609fc1338327001a019460280c3014639440338173132d0196026840900c609fc1338327053e4594052828d14fa0fe4032822113e20f442048063158212841fd8e9308fe043476493f909223a5a032c04d0812018c13f8267064e0a7c1469165001a090c728806702e6028438d40538002102401186d0801f0a6c000840905f2018c17e8399074e0e9400680230da2065470d805f0532008c0078001001a014c17e849f093a130c000840905f20e9403182fd032a0e9c02182df04fe091412b87bd1036097c2bb850b0cce3b2c6528091033a4f2c08d899e801f000400780539d2612ea007c00108120be41d3806304fe09a413382fd074a003c261403f8cbe014a011c4070001003e03185790ae603241e884610dc500060078025004600040818809002f329476587711cf900060008017004e008c1798e508047003c00b800100c60044012827b270e09bc01382f3181a09f46c18057023a279a00bc00f05f600940008063069609ec2ed80171026008c00f935f08f60f7ca6b94ed07ee4fc2011c00f00c6005c409802505f600f416f827b04b61ef43e487d3069609bc0cc800d076a000415680231f9a4e1466581d5274a42c456f84771e7a1d5c34b865f24b206cc3f887ef0fbe218c7cc83630c3e025c1434023962a1a3425d828309b20a4ca768ad300dd005e007802500c60bec01e82df04f6096c3de87c9069609bc0cc8001055a005c7648d9b185611ec858936715be11dc79e925926a6008a00bc00f05f6005c4a084f50975005e007835704b2009403182fb007a0b7c13d825b0f7a1f241a5826f0332003400082ad002e0a4c58a803f169a)))) (q (q (ReplayFast.packedGroup 6 0x1344018801917e20004019915d0ece20441c58c50806700046ab403180022f2c5f68d0d1972348c6a38d4f188a346412480f5077100be12a800f005e00c414984e1004e0d2c1838001080e165c2d0849f093a46240218b3901363e249064031805e003c013829f00620bec2038032806300bc007802704aa101c01840338002165c24f94f7241a010a018c001009e13d45d2924c805f003c203859700020a6400d824b004b127c021401b800235ca00cc0011ae1005e37e8736801f00046b4400b80021cd466140059896000601780010032018c2088c2a8003003c00d800f00c609fc00c800b05be0004002801700721ef43e2881b102e1704031847f090e19649018c13010e2f4a002c063000a105400bc063000a005c012800f04fe002c0008233009a0e941d380310af2167c24e803f04c100c60078063002e009400286d104fe002c16f824504ae1ef43f2800104660e941cc83a7001a013400c8c03006600dc01f804300be23a418582bb262e00c45eb403f818209041eb85ad00d900de0058001001e08cc1d383a5037100ce0318019185d00c62288c20804b0014031801908b211ac56040058062005c203800f00c600646018001008e009400286590b2e52145e4848b028e1e7a018c43d004b018c00582df080e00649c78c1480330064007801b80020a6c119401980323b2c2088017003610f4007800b00c609fc012804906663014370402580160094007801b087a006400b800104663a24658844d1da22b0c0f883a70af1006e00d802f801e000414c82328037009400d801900f5006e1ff8025003200cc007800b05be000400d827303323d2c3de87c50f92205c9018e0d1bca398c45c8d8680370064019800f00160b7c12393871e964e3c3de87c50f7e38345b98c871cc63a143b387810ed601649ce801b1601009620380191d95006e8d98ae12492457407380e505ca059c32e84f90ce50066007800104660a6400d80250ee2006473e4025994a006e00583a7074a0e1c00c803305be4de43de876705320a44006801b004a097c1398043005e1dc4224845127960ffc8c2843b15c23982017c0190066002c16f93790f8a205c1ff8c89039e112c9e5802f0b86080c21d402f833e41941018c8e8037003400c800b05be10f49c7802504be09cc01783ff093e006c018845b04ba39ba00dc01b1b7100c623e8e65082e4f2c9fc402f80160b7c9c78c88804b003c26f401b8066002c16f93790f8a1e2402983b50f8221d43de87c90fa617447d3916b1eb611b48b386dd0342197c78e875301ce21f44b38f870ff22cb4899831b0bce43c200cc019080e003c005800106061024006800b05be0e941d382991942006c0218ae9004a01649be80b91349006e204846b08b2006a011c1a1005d0066203800f000208cc0078063081209fc1fd800d04be002c1d283a705320a4400c8043004a329401184490af24f2c24e894b017226c2012c409001e018c13f825f0c86329401184490af24f2c24e8a5a80331024019800b05be4de43df876b0f8221d42e8843d08d6116400c8f5b160236fa00cc00f00c609fc12f803300160b7c9bc87c50f0200fc3f0882f0066002c16f93790f8a1e246528ec500a6074c00c903527f100660e98e8e802f003c00081ec802709ec009400f802e003c0128262802f00940078ecb006210f40058357000200dc00b817b1ab1005e00c8017006200dc13d800b05fe004c012800f022209bc21d80771b4100de005826f04f60b7c00b8aa50f7a1d9c007835706b200942638ed10b2e0ffc28484d102523a82018c00b05be4e3c00bc019004a3a24007c0410062003c00b8037087a11043058064808309ec01880170016003c17f8019004a018c01b8005089e004c5ec40378062002c16f938d122100c603180170032305200bc00b001e0d5c0008017009205ec0208030802f09ec00b800b001e0bfc018844f006e004c652403788960822018c01700160b7c019938d26f1005e13d800b0066003c1ab8001002e05ec018843d1ab100c6007800b000205ec1fa8031009200641ab82bd08e613a2018c00b001e00040bd804905fe00641ab82df0afa4c5c1498f2916d22ca46db8e32802f00c400c8e79004a000400c801718be002c00782ff0222174419f8e331912099473287a322d236ea018c019002e002c00782ff0026019a00bc043002e116c007800b05fe004c00c82df00664de43de881b0f920444012833f04de120c74385d100021c0c6c48c8904ca39bc8b4806b15cd005e005800f05fe006416f803326f21f0c4038e331d063224594804a801f00c414c800b00020c1c007827b00160b7c0318019007a4de43e288170ba2005c01b949d089e32ba01bc27b00323a1a00bc00b05be00640128cf30cca4e3a007c063001e30ac007800b00c600641ab8025002e10f400286590b36165c250848b11924e1200bc00b001e199c16f8063003200f49bc87c5102e1744a4e8084801f003c00c8025002d003e005866700c6006401e80250522123c590800d006e461c005835704b209bc16f93790f8a205c3c487bd0f921f4c00c8359000248042cb802d0e0632246c48dbb00a62b7c0078fa6806f0a440318019007a00dc03384c70411019e5aa8e82806f002c16f93790f8a205c3c49201191200dc741406580c6307a020c43d0dc1) (q (ReplayFast.packedGroup 6 0xa42508377005a11fc58c80d5046a03b40cb8a6c802f00045b084071a562fa469b8d29061215f41fa8205002e34ca014c0010b2e3eea00cc003002604240008003001e004c27e801909ce101c014857d1ca900a6096841304fe00ec5b040198006004c18440158006386a009c0130826000c36880150532004c00180b300e2022c7d2800d0052008410d840b003207c424f80390ff9006613888bb003100a699a80d500fa4c0200cc3ad06e20cdc39d84be802b0a4414c80130826000c0598015003201141388b1f001a123c1cc83a7031e017a00cc0130006086a00ac08b0027004c00183a7002a004400c92090e861a9405581ec8033000c00986f705320a4400a83a700222f2c0148021001a00640184029800234dc68b8c410c3a101c9cc8d2a8033101c27e83a7007d00560098003074e008436880370002000c00983a707420a6413f8015082a3fdc25785fb0a9a477c4078487003100560ca804d004e19543b740138026000c00a8029080e13ec16f803f80220102014c03d002b0004148829900260b7c0018015001e101c9c3800d007e00c468b8127188200a42228d2b0126046201fc2df002213f40204037801a386c018d30102824cd200ac01305be000c00780110029004e009803f09f614042838027000609fc12f8399074a0a64006804b281217c43a7840700470ed41bb80370a6215e424c803101ba405c33087dd0fc21e84546897d14be268c51e8a710046051201bc0011caa00dc98b8047093211f438b80308097000c009803f09f6101c020c0010efa07b201fc013007b000c1b6402f807a127c24c802d005d00f68c28043007300040dd402f8062405c33087e10fb62a3443d8038805300049c3844507fe00ba009c027074a003c001802707320a64148802905fa004c000800d0b4600f42848f4d00be34e201ec49d093e00dc019c04704c100c652a893303a2295a009c399080e176c0008503025a058c17e81110d620ffc009843d0062056c29b8297085a1c32018c02f001a00b45ee8387006200cc32f803d03a224fc7c6894c807b2f744d18a3d14e224e451280d500a900ce53689a514ea410451f402f8002300c6968ab11a5500a614c80270732003c001827f04be07b4014802f0a12101c02785db006e00cc25b832f058a0cb48f389850a12090c3b1802d04b200341ff857b0e8e0a7410586ad0d76033c296841f0a620aa43f087db10b621ec8058039934628f453885eb14dd00de0008d388067017c006403180022fc2017c003001e005600081ed09ea12ec00a402983da07e40008015880e4932009c0010af206e46b6400b89320982001c2790026003c2038003002a09bc16f8011001600a401784fb00020a643be8b04805f0ffc1ae850905320a4c4d64029802213d42cb849d0b4207845ac8a92802b004c007802f0005004e0008031002a000c16f800f0022002c1ff826f002610f424f80290d6613ec3be83bb23c500a6008835d083a1424a85857b0ac63bec1cf81fc80270ffc16f8011002600a4250848905be00442ed80330d8e1b0ca2085830a4e03842b78a9280670d7420e850900f24a8c0a685c4805308fc2cb849d02410056000800305be002c00780150022109c018826f081a03f44d0843d047a058c1ff8499005252cc5114029800208041808de2802b003c0bf85070016000c16f80110062013c137800101fa058c25083690e3e122c6ae80151499004e00082df1aba00a408e89748017004c007800304de00cc00082df0022101c01e938723b62f846598cc1197208641e7800b0e42117c92640338006003c009802f85320b7c0088407160a07e40e34013801e000c16f801104de00c4014801323b500a6000938717962f846598cc3198230cc65c82190715004e007800305be0044018801306a203ea009c26f001e000c16f8011006200a400991da805300045f08cb31986330461984cd1971004e009800f03f200c400182df0002004492640138006003c018829105be00445e5800105be31446f18741199e004c1c586f710220eb43e98b36802700040098c50803700046a540199aba010a009cde30e82333c2279324800709e40008d73001e09bc01783ff004e0d6400d835700720d2c20393870006004c2cb8307055a003401480190002165c01e80b1228e11fc5f88d151aae015c025402986ee00ca001c35707fe101c1d48029006e000c6d694cd00de00041838727021e395201bc00107fe101c0fe8aa1049638a417d818d0e3a08fc14f8aab001a45944c1828f0bfa2a0c5408949123205d2017c02706b20e9400d40298002520200dc0011ae600dc00d802f04aa000400784070052004c02493171ca900a6000800f07fe101c9c3826f007a00fc00c8bf10002009c18382ad016209649c88029087a128423f800d0082355c025c5e510a22c6453f88210ece03543c1886b161a46cc30384290f2100a6013802925de0f3c40887c900820dac56f8ae70bb203543c88b0c8083000468a403f8002003c2038d52807300046a240378002009c018801b005e09541a58d7304b200ce00c800117ca009c14f828100663144006844f0716169c40c865f0cd61e2c02982a70fba1f8442d859514de25f42ec8a24806700046a94031880e003a00dc2990522000400783ff004e09bc12a802f05f20bfc203801b0a12) (ReplayFast.packedGroup 5 0x6aa00bc267010609fa005c009000a02fc00a800d0ab2000c00c80610026001c0388271234a00740054005802a00342ac801900260a7c1408017000a4ccc91782d51c3900162ac8013053e002400a800d0006006403081c1000e01c4205827100164e1c010801d22ca469464c808d000a286400d40178ab2004c14f82810012005400680030032018424e849f214e005c999922f007200947cc93c11f0e106443e850f14d5005e24f855900260a7c24e8f3b000e102c64c8042802b156400180130166005c0208559002900262ac8009003209640098003004e01c4209840b01663c04999922f001a09c406a87790cbe1e347c382a70502007c07c802921cd007e0e58033003d009e2ac800900320964001827f001a097c0139333245e035459687e10f2a03b401f8025093e00c2013c559000600640048b2701a200aa004c009004d001e0038026802f005c013403185be00c2020c2df01fd004616f8010807f0b7c08a403b82ba009a01cc2df026100de273802680670b7c173402fa336009a016cc05004d00060008e5480530b7c45d402585be1ff2010c3c5004d00760ab802680172e4c9968a2b001602c406580eb145e1e54443850e80174cb45c98b61050200747cc8377046e1f8424f849d214e010c41781128013001c044827100060064004818f016601c4006800b0042090c35084990ce100765c98a79265900260008007081609c420980030026089c0048293138632f2005c25917264cb4aa68a2b0ef243dc787804310b2127c8778f6480130004113840b08262d8471a952b1979001e00180130032005c007800704fe097c006840707fe00245b08281001600d477e8039003a12dc133929b0e3a0a3410a401d84520202005c001003a266411394a90b2e14241bb80812a1615eca7d831d03f635745258657175e40a41524009980a066a003c009000e0a4c13f84070b46002c02e93c300722664021849901c611f49cf80c68017127424f80328013001c149827f080e00341138009009e097c2d1802f00d20142004c293009e089c13f80210bb602042848009051a2612003cb61000e00042be84070b460fd490680490016010a003cb6104fe101c0068227000e00842ed82430a1202044c2832d0dce029c00480c907fe1284331950a800f09fc12f800d016209640128137000e00a40b48c0c804b2e4c996954d1456020487b80248053096448f80d501da1e347c38b2d12fd005e000800d0032004c0018c031a6a34dc00a8017052631042038d2b088a0e2c1ff88111a5a010c3b3849f0509005e0008d35180609fc5b080b1080e34ac5f483ff1a5a005c00e80cb180a))) (q (ReplayFast.packedGroup 2 0x3413f825f0012002c27d85010076502401b867b0be200043a7857306fe008a005c55900061b4400240098ab2000c009819a800f00142838559007900162ac8003002600142098041000d00160048015001a15640018019000a02c406280bf00163c04999922f0cfe035400b801b0936387200dc23f093a) (q (ReplayFast.packedGroup 1 0x2400080110da100060048559000609fc0098005001613ec2808037000200b401a829f1dd600bc20380e300b62c2a000c0070ab2000c00980050132) (ReplayFast.packedGroup 0 0x8411001d00060028559000601d400285590006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34911 : (runProg 6 (evenMask 217) (s34911,get4 s34911 0) p34911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h42 h44 h58 h82 h84 h86 h88 h100 h104 h106 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z726 15),(R (R (R Z5539 u32 32) u96 96) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z6817 u58 58) u122 122),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2652,(R (R Z7642 u58 58) u122 122),Z2652,Z2652⟩⟩,⟨⟨(R u100 Z176 100),Z3828,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1023,Z5813,Z1023,Z1023⟩,⟨Z1990,(R Z6996 u44 44),Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z7764,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4534 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),(R Z6186 u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u100 Z2285 100),(R Z7165 u44 44),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R Z3200 u58 58)⟩,⟨⟨Z602,(R (R Z5010 u32 32) u96 96),Z602,Z602⟩,⟨Z1496,Z6578,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7351,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R (R Z5600 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,Z6872,Z1892,Z1892⟩,⟨(R u49 Z2719 49),Z7685,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z5994,Z1142,Z1142⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z7028 u44 44),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3049 127),(R (R Z7796 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z480,(R Z4754 u72 72),Z480,Z480⟩,⟨Z1366,(R (R (R Z6230 u58 58) u82 82) u122 122),Z1366,Z1366⟩,⟨Z2338,(R Z7216 u82 82),Z2338,Z2338⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5142 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R (R Z6671 u58 58) u122 122),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u104 Z2497 104),(R (R Z7397 u58 58) u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z791 79),(R (R Z5661 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1930,(R Z6905 u82 82),Z1930,Z1930⟩,⟨Z2765,Z7709,Z2765,Z2765⟩⟩,⟨⟨Z282,(R (R (R Z4006 u32 32) u72 72) u96 96),Z282,Z282⟩,⟨Z1262,Z6064,Z1262,Z1262⟩,⟨(R u42 Z2141 42),(R Z7050 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z7841 u58 58) u122 122),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4868 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1397,Z6410,Z1397,Z1397⟩,⟨Z2356,(R Z7244 u82 82),Z2356,Z2356⟩,(R u127 Z3256 127)⟩,⟨⟨Z671,(R Z5427 u87 87),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6707 u58 58) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z7466,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R (R (R Z5740 u32 32) u96 96) u120 120),Z934,Z934⟩,⟨Z1955,(R (R Z6970 u58 58) u122 122),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z7737,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4378 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,Z6130,Z1289,Z1289⟩,⟨Z2224,Z7119,Z2224,Z2224⟩,(R u63 Z3137 63)⟩,⟨⟨Z562,(R Z4952 u87 87),Z562,Z562⟩,⟨Z1452,(R (R Z6531 u58 58) u122 122),Z1452,Z1452⟩,⟨Z2382,(R (R Z7278 u44 44) u82 82),Z2382,Z2382⟩,(R u127 Z3296 127)⟩,⟨⟨Z708,(R Z5482 u87 87),Z708,Z708⟩,⟨(R Z1787 u36 36),(R Z6731 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2596 49),Z7593,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),Z5554,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6835,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2681 100),Z7648,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3832,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u86 Z1057 86),(R Z5872 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2006 104),(R (R Z7000 u58 58) u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R (R Z7768 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4539 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1340 u82 82) u122 122),(R Z6196 u82 82),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R Z2291 u106 106),(R (R Z7171 u58 58) u122 122),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3211⟩,⟨⟨Z606,Z5053,Z606,Z606⟩,⟨Z1506,(R (R Z6598 u58 58) u122 122),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7361 u58 58) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),(R (R Z5606 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,(R Z6876 u44 44),Z1899,Z1899⟩,⟨(R u113 Z2733 113),Z7691,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z6012 u44 44),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2089 42),Z7032,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),(R Z7808 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z496,(R (R (R Z4815 u32 32) u72 72) u96 96),Z496,Z496⟩,⟨Z1376,(R (R Z6291 u58 58) u122 122),Z1376,Z1376⟩,⟨Z2343,(R Z7227 u82 82),Z2343,Z2343⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z632 15),(R (R Z5147 u32 32) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1545,(R Z6684 u44 44),Z1545,Z1545⟩,⟨(R u49 Z2522 49),Z7431,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5720 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z6909 u82 82),Z1934,Z1934⟩,⟨(R Z2778 u22 22),(R (R Z7722 u58 58) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4038 u72 72) u120 120),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1268,Z6078,Z1268,Z1268⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z7063 u44 44),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨Z3117,(R (R (R Z7847 u44 44) u58 58) u122 122),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z525 15),(R Z4875 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6434,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u42 Z2360 42),(R Z7249 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3260 127)⟩,⟨⟨Z691,(R Z5437 u87 87),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6712 u58 58) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R (R (R Z7482 u44 44) u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z952 84),(R (R Z5745 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R Z6977 u44 44),Z1959,Z1959⟩,⟨Z2860,Z7744,Z2860,Z2860⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4426 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1294,Z6140,Z1294,Z1294⟩,⟨Z2235,Z7124,Z2235,Z2235⟩,(R u127 Z3153 127)⟩,⟨⟨Z579,(R (R Z4968 u32 32) u96 96),Z579,Z579⟩,⟨Z1465,Z6540,Z1465,Z1465⟩,⟨Z2389,(R (R (R (R Z7286 u44 44) u58 58) u82 82) u122 122),Z2389,Z2389⟩,Z3319⟩,⟨⟨Z712,(R Z5504 u87 87),Z712,Z712⟩,⟨(R u100 Z1796 100),(R Z6752 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2610 49),Z7601,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R Z5574 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6844,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u84 Z2688 84),(R (R Z7659 u58 58) u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5958,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 Z2013 104),(R (R Z7008 u58 58) u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,(R Z7782 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R Z4546 u32 32) u96 96),Z459,Z459⟩,⟨Z1345,(R Z6212 u82 82),Z1345,Z1345⟩,⟨Z2304,(R Z7180 u82 82),Z2304,Z2304⟩,Z3223⟩,⟨⟨Z613,Z5106,Z613,Z613⟩,⟨(R (R Z1522 u22 22) u32 32),Z6614,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2477 u44 44),Z7368,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),(R Z5640 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R (R Z6883 u58 58) u122 122),Z1912,Z1912⟩,⟨(R u113 Z2744 113),Z7695,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1238,(R (R Z6026 u58 58) u122 122),Z1238,Z1238⟩,⟨Z2122,(R (R Z7036 u58 58) u122 122),Z2122,Z2122⟩,⟨Z3068,Z7813,Z3068,Z3068⟩⟩,⟨⟨Z506,(R (R (R Z4850 u32 32) u72 72) u96 96),Z506,Z506⟩,⟨Z1383,Z6312,Z1383,Z1383⟩,⟨Z2348,(R (R Z7233 u44 44) u82 82),Z2348,Z2348⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z647 79),(R Z5169 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6690,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z7436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5724 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,(R (R (R Z6916 u58 58) u82 82) u122 122),Z1944,Z1944⟩,⟨(R u86 Z2798 86),(R (R (R Z7726 u44 44) u58 58) u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4080 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1277,Z6090,Z1277,Z1277⟩,⟨Z2189,(R Z7102 u44 44),Z2189,Z2189⟩,⟨(R Z3121 u122 122),(R (R Z7851 u58 58) u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4899 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1428 84),(R (R Z6448 u58 58) u122 122),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2364,(R Z7255 u82 82),Z2364,Z2364⟩,(R u63 Z3265 63)⟩,⟨⟨Z696,(R (R (R Z5456 u32 32) u87 87) u96 96),Z696,Z696⟩,⟨(R u100 Z1750 100),Z6720,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2548 49),Z7578,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5749 u32 32) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z1964 104),Z6982,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7754 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4517 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1302,Z6158,Z1302,Z1302⟩,⟨Z2240,(R Z7132 u44 44),Z2240,Z2240⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z590 u44 44),(R (R Z4980 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1479,Z6558,Z1479,Z1479⟩,⟨(R Z2396 u106 106),(R (R (R Z7291 u58 58) u82 82) u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3326⟩,⟨⟨Z716,Z5517,Z716,Z716⟩,⟨(R u100 Z1800 100),(R (R (R Z6763 u58 58) u82 82) u122 122),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2624 113),(R Z7623 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),Z5583,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R Z6851 u44 44),Z1873,Z1873⟩,⟨(R u49 Z2705 49),(R (R Z7677 u58 58) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3866,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5970,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z7015 u58 58) u122 122),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u63 Z3030 63),(R Z7788 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z471,Z4617,Z471,Z471⟩,⟨Z1355,(R Z6220 u82 82),Z1355,Z1355⟩,⟨Z2327,(R Z7192 u82 82),Z2327,Z2327⟩,Z3227⟩,⟨⟨Z617,Z5123,Z617,Z617⟩,⟨(R u86 Z1531 86),(R (R Z6627 u58 58) u122 122),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2492,(R Z7389 u44 44),Z2492,Z2492⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R (R Z5657 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,(R Z6896 u44 44),Z1922,Z1922⟩,⟨Z2755,Z7701,Z2755,Z2755⟩⟩,⟨⟨Z262,(R (R Z3931 u32 32) u96 96),Z262,Z262⟩,⟨Z1254,(R Z6034 u82 82),Z1254,Z1254⟩,⟨(R Z2131 u106 106),(R Z7043 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3093 u58 58),(R Z7833 u44 44),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4855 u32 32) u72 72) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1390,Z6338,Z1390,Z1390⟩,⟨Z2352,(R (R (R Z7237 u58 58) u82 82) u122 122),Z2352,Z2352⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z658 79),Z5189,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6699 u58 58) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z7450,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5730 u32 32) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1951 104),Z6934,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2808 63),Z7730,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1285,(R (R Z6100 u58 58) u122 122),Z1285,Z1285⟩,⟨Z2217,(R Z7113 u44 44),Z2217,Z2217⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z551 79),Z4916,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1435 84),Z6498,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2368,(R (R Z7267 u44 44) u82 82),Z2368,Z2368⟩,(R u63 Z3270 63)⟩,⟨⟨Z704,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z704,Z704⟩,⟨Z1765,(R Z6726 u44 44),Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z7586,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3817,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5807,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1968,Z6990,Z1968,Z1968⟩,⟨Z2912,(R Z7760 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4522 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1315,(R (R Z6168 u58 58) u122 122),Z1315,Z1315⟩,⟨Z2275,(R Z7147 u44 44),Z2275,Z2275⟩,Z3185⟩,⟨⟨Z595,(R (R Z5006 u32 32) u96 96),Z595,Z595⟩,⟨Z1491,(R (R Z6566 u58 58) u122 122),Z1491,Z1491⟩,⟨(R Z2400 u106 106),Z7343,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3341⟩,⟨⟨Z720,(R (R Z5534 u32 32) u96 96),Z720,Z720⟩,⟨Z1817,Z6807,Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R (R Z7632 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R (R Z5540 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6828 u58 58) u122 122),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2658,Z7643,Z2658,Z2658⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3829,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1038,(R Z5815 u120 120),Z1038,Z1038⟩,⟨(R Z2001 u40 40),Z6997,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7765 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4536 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1336 u82 82) u122 122),(R Z6190 u82 82),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u100 Z2286 100),(R (R (R Z7166 u44 44) u58 58) u122 122),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3201⟩,⟨⟨Z603,(R (R Z5011 u32 32) u96 96),Z603,Z603⟩,⟨Z1497,(R Z6582 u44 44),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7352 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R (R Z5603 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R (R Z6873 u58 58) u122 122),Z1894,Z1894⟩,⟨(R u113 Z2727 113),(R (R Z7687 u58 58) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z5998,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R Z7029 u44 44),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7803 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R (R (R Z4757 u32 32) u72 72) u96 96),Z486,Z486⟩,⟨Z1367,(R (R (R Z6231 u58 58) u82 82) u122 122),Z1367,Z1367⟩,⟨Z2339,(R Z7217 u82 82),Z2339,Z2339⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5144 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z6672 u58 58) u122 122),Z1536,Z1536⟩,⟨(R u104 Z2498 104),Z7412,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z5662 u32 32) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1931,(R Z6906 u82 82),Z1931,Z1931⟩,⟨Z2767,Z7710,Z2767,Z2767⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1264,Z6066,Z1264,Z1264⟩,⟨(R u42 Z2143 42),(R Z7051 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3107,(R Z7844 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z518 15),(R Z4870 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1398,Z6414,Z1398,Z1398⟩,⟨Z2357,(R Z7246 u82 82),Z2357,Z2357⟩,(R u127 Z3257 127)⟩,⟨⟨Z679,(R Z5430 u87 87),Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6708 u58 58) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z7467 u58 58) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z940 u20 20),(R (R Z5742 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,Z6971,Z1956,Z1956⟩,⟨(R u127 Z2846 127),Z7739,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4379 u32 32) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1290,Z6132,Z1290,Z1290⟩,⟨Z2229,Z7120,Z2229,Z2229⟩,(R u63 Z3140 63)⟩,⟨⟨Z565,(R Z4953 u87 87),Z565,Z565⟩,⟨Z1456,(R (R Z6532 u58 58) u122 122),Z1456,Z1456⟩,⟨Z2383,(R (R (R Z7282 u58 58) u82 82) u122 122),Z2383,Z2383⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z709,(R Z5483 u87 87),Z709,Z709⟩,⟨(R Z1788 u36 36),Z6737,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),Z7594,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z733 15),Z5555,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6837,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u84 Z2682 84),Z7649,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3854,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u86 Z1058 86),Z5915,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2007 104),Z7001,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z7771 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4540 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z6198 u82 82),Z1341,Z1341⟩,⟨Z2295,(R (R Z7172 u58 58) u122 122),Z2295,Z2295⟩,Z3213⟩,⟨⟨Z607,(R (R (R Z5091 u32 32) u87 87) u96 96),Z607,Z607⟩,⟨Z1507,(R (R Z6599 u58 58) u122 122),Z1507,Z1507⟩,⟨Z2454,Z7362,Z2454,Z2454⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),(R (R Z5607 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R (R (R Z6877 u44 44) u58 58) u122 122),Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R Z7692 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1155,Z6014,Z1155,Z1155⟩,⟨Z2099,(R (R Z7033 u58 58) u122 122),Z2099,Z2099⟩,⟨(R u127 Z3061 127),(R Z7810 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z497,(R Z4822 u72 72),Z497,Z497⟩,⟨Z1377,(R (R Z6292 u58 58) u122 122),Z1377,Z1377⟩,⟨Z2344,(R Z7228 u82 82),Z2344,Z2344⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z634 15),Z5160,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),(R (R (R Z6685 u44 44) u58 58) u122 122),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),Z7432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5721 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R (R Z6912 u44 44) u82 82),Z1941,Z1941⟩,⟨(R u86 Z2788 86),(R Z7723 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4077 u32 32) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1271,(R Z6082 u44 44),Z1271,Z1271⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R Z7067 u58 58) u122 122),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R Z3118 u122 122),(R (R (R Z7848 u44 44) u58 58) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4880 u72 72) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 Z1422 84),Z6438,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u42 Z2361 42),(R (R Z7252 u44 44) u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3261 127)⟩,⟨⟨Z693,(R (R (R Z5443 u32 32) u87 87) u96 96),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6713,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z7568,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z953 84),(R (R Z5746 u32 32) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z1961 104),Z6978,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2870,Z7745,Z2870,Z2870⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4428 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1296,Z6146,Z1296,Z1296⟩,⟨Z2236,Z7125,Z2236,Z2236⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z587 u44 44),Z4970,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1470,Z6546,Z1470,Z1470⟩,⟨Z2390,(R Z7288 u82 82),Z2390,Z2390⟩,Z3320⟩,⟨⟨Z713,(R (R Z5506 u87 87) u120 120),Z713,Z713⟩,⟨(R u100 Z1797 100),(R Z6753 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2621 113),(R (R Z7604 u58 58) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z5577,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6846,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7663,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5960,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2015,(R Z7011 u44 44),Z2015,Z2015⟩,⟨(R u63 Z3019 63),Z7783,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,(R (R Z4548 u32 32) u96 96),Z460,Z460⟩,⟨Z1349,(R (R Z6214 u44 44) u82 82),Z1349,Z1349⟩,⟨Z2318,(R Z7186 u82 82),Z2318,Z2318⟩,(R Z3224 u122 122)⟩,⟨⟨Z614,Z5111,Z614,Z614⟩,⟨(R (R Z1524 u22 22) u32 32),Z6618,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R Z2478 u40 40),(R (R Z7369 u58 58) u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z5642,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R Z6884 u82 82),Z1918,Z1918⟩,⟨(R u113 Z2745 113),(R (R Z7696 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3885,Z249,Z249⟩,⟨Z1239,(R (R Z6027 u58 58) u122 122),Z1239,Z1239⟩,⟨Z2125,(R Z7037 u82 82),Z2125,Z2125⟩,⟨Z3071,Z7815,Z3071,Z3071⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4851 u32 32) u72 72) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1387,Z6314,Z1387,Z1387⟩,⟨(R u42 Z2349 42),(R Z7234 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z648 79),Z5183,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6694,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z7445,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5726 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1945 u40 40),Z6921,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2799 86),Z7727,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4146 u32 32) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1280,Z6094,Z1280,Z1280⟩,⟨Z2203,(R (R Z7106 u58 58) u122 122),Z2203,Z2203⟩,⟨Z3122,(R (R Z7852 u58 58) u122 122),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z544 79),(R Z4900 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1429 84),Z6482,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2365 42),(R (R (R Z7256 u58 58) u82 82) u122 122),(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u63 Z3266 63)⟩,⟨⟨Z697,(R (R (R Z5458 u32 32) u87 87) u96 96),Z697,Z697⟩,⟨(R u100 Z1751 100),Z6721,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2551 49),(R Z7583 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3517⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z1965 104),Z6984,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7755,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z406,(R (R Z4518 u32 32) u96 96),Z406,Z406⟩,⟨Z1305,Z6162,Z1305,Z1305⟩,⟨Z2241,Z7134,Z2241,Z2241⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z591 u44 44),(R (R Z4991 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1480,Z6561,Z1480,Z1480⟩,⟨(R Z2397 u106 106),(R (R (R Z7292 u58 58) u82 82) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3327⟩,⟨⟨Z717,(R (R Z5521 u32 32) u96 96),Z717,Z717⟩,⟨Z1808,(R Z6774 u44 44),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R (R Z7626 u44 44) u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R (R Z5587 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1875,(R Z6858 u44 44),Z1875,Z1875⟩,⟨(R u49 Z2706 49),(R (R (R Z7681 u44 44) u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5978,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2058 104),(R Z7022 u44 44),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3031 63),(R Z7789 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4733 u72 72),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1356,(R Z6222 u82 82),Z1356,Z1356⟩,⟨Z2328,(R Z7194 u82 82),Z2328,Z2328⟩,(R Z3228 u122 122)⟩,⟨⟨Z618,(R (R Z5127 u32 32) u96 96),Z618,Z618⟩,⟨Z1532,(R (R Z6628 u58 58) u122 122),Z1532,Z1532⟩,⟨Z2493,(R (R (R Z7391 u44 44) u58 58) u122 122),Z2493,Z2493⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R (R Z5658 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z6897,Z1923,Z1923⟩,⟨Z2756,(R (R Z7704 u58 58) u122 122),Z2756,Z2756⟩⟩,⟨⟨(R Z270 u22 22),(R Z3978 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1259,Z6042,Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R Z7045 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7835 u44 44),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z511 u106 106),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1392,Z6342,Z1392,Z1392⟩,⟨(R u42 Z2353 42),(R Z7238 u82 82),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z659 79),Z5192,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R Z6700 u58 58) u122 122),Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R Z7452 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z888 u20 20),(R (R Z5731 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1952 104),Z6959,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2811 63),(R (R Z7731 u58 58) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4327 u32 32) u87 87) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1286,(R Z6102 u82 82),Z1286,Z1286⟩,⟨Z2218,Z7116,Z2218,Z2218⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z555 79),Z4917,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),(R Z6514 u44 44),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2376,(R Z7268 u82 82),Z2376,Z2376⟩,(R u63 Z3272 63)⟩,⟨⟨Z705,(R (R (R Z5462 u32 32) u87 87) u96 96),Z705,Z705⟩,⟨Z1782,Z6727,Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z7587 u58 58) u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3823,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5808 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1969,(R (R Z6991 u58 58) u122 122),Z1969,Z1969⟩,⟨(R u49 Z2926 49),(R Z7761 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4524 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1317,(R Z6174 u82 82),Z1317,Z1317⟩,⟨(R u100 Z2276 100),(R (R Z7162 u58 58) u122 122),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3186⟩,⟨⟨Z599,(R (R Z5007 u32 32) u96 96),Z599,Z599⟩,⟨Z1492,(R (R Z6567 u58 58) u122 122),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7344,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3351⟩,⟨⟨Z721,(R (R Z5536 u32 32) u96 96),Z721,Z721⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6808,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2636 113),Z7633,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R (R Z5541 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1852 100),Z6831,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7644,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z181 84),Z3830,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1046 u22 22),Z5816,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),Z6998,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z7766,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4537 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z6192 u82 82),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2287,(R (R Z7169 u58 58) u122 122),Z2287,Z2287⟩,(R Z3202 u58 58)⟩,⟨⟨Z604,Z5047,Z604,Z604⟩,⟨Z1499,Z6586,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7353,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R (R Z5604 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z6874 u44 44),Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z7688,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z6006,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2084 42),(R (R (R Z7030 u44 44) u58 58) u122 122),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),Z7804,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z488,(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),Z488,Z488⟩,⟨Z1370,(R (R (R Z6232 u58 58) u82 82) u122 122),Z1370,Z1370⟩,⟨Z2340,(R (R Z7222 u44 44) u82 82),Z2340,Z2340⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1543 86),(R Z6674 u44 44),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2503,(R (R Z7422 u58 58) u122 122),Z2503,Z2503⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R (R Z5717 u32 32) u96 96),Z811,Z811⟩,⟨Z1932,(R Z6907 u82 82),Z1932,Z1932⟩,⟨Z2770,(R (R Z7711 u58 58) u122 122),Z2770,Z2770⟩⟩,⟨⟨(R u86 Z290 86),(R Z4014 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1265,Z6069,Z1265,Z1265⟩,⟨(R u42 Z2145 42),(R (R (R Z7052 u58 58) u82 82) u122 122),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3114,(R (R (R Z7845 u44 44) u58 58) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z519 15),(R Z4871 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,Z6418,Z1404,Z1404⟩,⟨Z2358,(R (R (R Z7247 u58 58) u82 82) u122 122),Z2358,Z2358⟩,(R u127 Z3258 127)⟩,⟨⟨Z688,(R (R (R Z5432 u32 32) u87 87) u96 96),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6710 u58 58) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z7479 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R (R Z5743 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z6972,Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R (R Z7740 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,(R (R Z4380 u32 32) u96 96),Z354,Z354⟩,⟨Z1291,Z6134,Z1291,Z1291⟩,⟨Z2230,Z7122,Z2230,Z2230⟩,(R u127 Z3151 127)⟩,⟨⟨Z567,(R (R (R Z4955 u32 32) u87 87) u96 96),Z567,Z567⟩,⟨Z1457,Z6534,Z1457,Z1457⟩,⟨Z2384,(R (R Z7283 u44 44) u82 82),Z2384,Z2384⟩,Z3317⟩,⟨⟨Z710,(R Z5484 u87 87),Z710,Z710⟩,⟨(R Z1789 u36 36),Z6738,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),Z7595,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z5558,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1858 100),(R (R Z6838 u58 58) u122 122),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7650,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R u86 Z1059 86),(R (R Z5951 u58 58) u122 122),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2009 104),(R Z7004 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z7774,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z6202 u82 82),Z1343,Z1343⟩,⟨Z2300,(R Z7178 u82 82),Z2300,Z2300⟩,Z3217⟩,⟨⟨Z610,(R (R Z5099 u87 87) u120 120),Z610,Z610⟩,⟨Z1510,(R (R Z6600 u58 58) u122 122),Z1510,Z1510⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7365 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3392⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R u79 Z757 79),Z5619,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1907,Z6879,Z1907,Z1907⟩,⟨(R u113 Z2739 113),Z7693,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z6018,Z1235,Z1235⟩,⟨Z2102,Z7034,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R (R (R Z7811 u44 44) u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z499,(R (R (R Z4827 u32 32) u72 72) u96 96),Z499,Z499⟩,⟨Z1381,Z6298,Z1381,Z1381⟩,⟨Z2345,(R Z7229 u82 82),Z2345,Z2345⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z645 79),Z5161,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u96 96),(R (R (R Z6686 u44 44) u58 58) u122 122),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z7433 u58 58) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5722 u32 32) u96 96) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,(R Z6913 u82 82),Z1942,Z1942⟩,⟨(R u86 Z2789 86),(R Z7724 u44 44),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4078 u32 32) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1273,(R Z6084 u44 44),Z1273,Z1273⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z7071,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨(R Z3119 u122 122),Z7849,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4894 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1423,Z6442,Z1423,Z1423⟩,⟨Z2362,(R Z7253 u82 82),Z2362,Z2362⟩,(R u127 Z3263 127)⟩,⟨⟨Z694,(R Z5446 u87 87),Z694,Z694⟩,⟨Z1712,(R Z6714 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z7576,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1962 104),Z6980,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2880 u40 40),Z7746,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4470 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1299,(R Z6149 u44 44),Z1299,Z1299⟩,⟨Z2237,Z7126,Z2237,Z2237⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z588 u44 44),Z4975,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,(R Z6552 u44 44),Z1471,Z1471⟩,⟨Z2394,(R (R (R Z7289 u58 58) u82 82) u122 122),Z2394,Z2394⟩,Z3321⟩,⟨⟨Z714,(R (R Z5510 u32 32) u96 96),Z714,Z714⟩,⟨(R u100 Z1798 100),(R Z6754 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2622 113),(R (R Z7611 u58 58) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z5580,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1868 100),(R (R Z6847 u58 58) u122 122),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7665,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5962 u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2019,Z7012,Z2019,Z2019⟩,⟨(R u63 Z3024 63),(R (R Z7786 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4550 u32 32) u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1350,(R (R Z6216 u44 44) u82 82),Z1350,Z1350⟩,⟨Z2319,(R (R (R Z7187 u58 58) u82 82) u122 122),Z2319,Z2319⟩,(R Z3225 u122 122)⟩,⟨⟨Z615,Z5114,Z615,Z615⟩,⟨(R Z1525 u22 22),Z6622,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7373,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R (R Z5654 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,Z6889,Z1919,Z1919⟩,⟨Z2750,Z7697,Z2750,Z2750⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1242,(R (R Z6028 u58 58) u122 122),Z1242,Z1242⟩,⟨Z2128,(R Z7041 u82 82),Z2128,Z2128⟩,⟨Z3080,(R (R Z7816 u58 58) u122 122),Z3080,Z3080⟩⟩,⟨⟨(R Z508 u106 106),(R (R (R Z4853 u32 32) u72 72) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1388,Z6318,Z1388,Z1388⟩,⟨Z2350,(R Z7235 u82 82),Z2350,Z2350⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z656 79),Z5186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6697 u58 58) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z7448 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5728 u32 32) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1948 u40 40),Z6923,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2800 u120 120),Z7728,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4148 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R (R Z6098 u58 58) u122 122),Z1282,Z1282⟩,⟨(R Z2212 u44 44),Z7108,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u79 Z545 79),(R (R Z4910 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,(R (R Z6490 u58 58) u122 122),Z1430,Z1430⟩,⟨(R u42 Z2366 42),(R Z7257 u82 82),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R u63 Z3267 63)⟩,⟨⟨Z702,(R (R (R Z5459 u32 32) u87 87) u96 96),Z702,Z702⟩,⟨(R u100 Z1754 100),Z6723,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2568 113),Z7584,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3521⟩⟩,⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨(R u84 Z1004 84),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1966 104),(R Z6987 u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7758 u58 58) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4519 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1312 u58 58),Z6164,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u100 Z2273 100),(R (R Z7136 u58 58) u122 122),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u127 Z3166 127)⟩,⟨⟨Z593,(R (R Z5003 u32 32) u96 96),Z593,Z593⟩,⟨Z1482,Z6562,Z1482,Z1482⟩,⟨Z2398,Z7321,Z2398,Z2398⟩,Z3328⟩,⟨⟨Z718,Z5523,Z718,Z718⟩,⟨Z1809,Z6781,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R (R Z7629 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z5589,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z6861,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z7683,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5990,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7026 u58 58) u122 122),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7790 u44 44) u58 58) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4737 u72 72),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1361,(R Z6226 u82 82),Z1361,Z1361⟩,⟨Z2329,(R (R Z7197 u44 44) u82 82),Z2329,Z2329⟩,(R Z3229 u122 122)⟩,⟨⟨(R u15 Z619 15),(R (R Z5139 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1533,Z6666,Z1533,Z1533⟩,⟨(R u104 Z2494 104),(R (R Z7394 u58 58) u122 122),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R (R Z5659 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,⟨Z2761,(R Z7707 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R Z272 u22 22),(R Z3994 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1260,Z6050,Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R (R Z7048 u44 44) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R (R Z7836 u44 44) u58 58) u122 122),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z512,(R (R (R Z4857 u32 32) u72 72) u96 96),Z512,Z512⟩,⟨Z1393,(R (R Z6346 u58 58) u122 122),Z1393,Z1393⟩,⟨(R u42 Z2354 42),(R Z7240 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5420 u32 32) u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6702,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z7457,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z889 u22 22),(R (R Z5738 u32 32) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1953 104),Z6960,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2814 63),Z7733,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z6110,Z1287,Z1287⟩,⟨Z2219,(R (R Z7117 u58 58) u122 122),Z2219,Z2219⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z556 79),Z4919,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1443 u96 96),Z6527,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2377,(R Z7270 u82 82),Z2377,Z2377⟩,(R u127 Z3291 127)⟩,⟨⟨Z706,(R (R (R Z5463 u32 32) u87 87) u96 96),Z706,Z706⟩,⟨Z1783,Z6729,Z1783,Z1783⟩,⟨Z2594,Z7588,Z2594,Z2594⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3826,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5810,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1975,Z6992,Z1975,Z1975⟩,⟨(R u49 Z2927 49),(R (R (R Z7762 u44 44) u58 58) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4530 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1320,(R Z6176 u82 82),Z1320,Z1320⟩,⟨(R u100 Z2277 100),(R Z7163 u44 44),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3197⟩,⟨⟨Z600,(R (R Z5008 u32 32) u96 96),Z600,Z600⟩,⟨Z1494,(R (R Z6568 u58 58) u122 122),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7348 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3352⟩,⟨⟨Z722,(R (R Z5537 u32 32) u96 96),Z722,Z722⟩,⟨(R u100 Z1846 100),(R Z6813 u44 44),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2645,(R Z7638 u44 44),Z2645,Z2645⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),Z5553,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6834 u44 44),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7647 u44 44),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3831,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1048 u22 22),Z5865,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2004 104),Z6999,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R (R Z7767 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4538 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z6194 u82 82),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u100 Z2288 100),Z7170,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R Z3203 u58 58)⟩,⟨⟨Z605,Z5050,Z605,Z605⟩,⟨Z1500,Z6590,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7360,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R Z6875 u44 44),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z7689,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z6010 u44 44),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2086 42),Z7031,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3056 127),(R (R Z7807 u58 58) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z491,(R (R Z4811 u72 72) u87 87),Z491,Z491⟩,⟨Z1371,(R (R Z6290 u58 58) u122 122),Z1371,Z1371⟩,⟨Z2342,(R (R (R Z7226 u58 58) u82 82) u122 122),Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z631 15),(R (R Z5146 u32 32) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u86 Z1544 86),(R Z6682 u44 44),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2514 49),Z7424,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5719 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,(R Z6908 u82 82),Z1933,Z1933⟩,⟨(R Z2776 u22 22),Z7720,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z291,(R Z4030 u72 72),Z291,Z291⟩,⟨Z1267,Z6070,Z1267,Z1267⟩,⟨(R u42 Z2154 42),Z7057,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3116,(R Z7846 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z524 15),(R Z4874 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1410,Z6426,Z1410,Z1410⟩,⟨(R u42 Z2359 42),(R Z7248 u82 82),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u127 Z3259 127)⟩,⟨⟨Z689,(R Z5435 u87 87),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6711 u58 58) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z7481 u44 44),Z2541,Z2541⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1958,Z6974,Z1958,Z1958⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7743 u44 44),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z364,(R (R Z4425 u32 32) u96 96),Z364,Z364⟩,⟨Z1293,Z6138,Z1293,Z1293⟩,⟨Z2231,(R Z7123 u44 44),Z2231,Z2231⟩,(R u127 Z3152 127)⟩,⟨⟨Z573,(R Z4964 u87 87),Z573,Z573⟩,⟨Z1464,Z6538,Z1464,Z1464⟩,⟨Z2388,(R (R Z7285 u44 44) u82 82),Z2388,Z2388⟩,Z3318⟩,⟨⟨Z711,(R Z5486 u87 87),Z711,Z711⟩,⟨Z1791,(R (R Z6747 u58 58) u122 122),Z1791,Z1791⟩,⟨(R u49 Z2609 49),(R (R Z7596 u58 58) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),Z5573,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1859 100),Z6840,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2687 100),(R (R Z7651 u58 58) u122 122),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u87 87),Z5954,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2010 104),Z7005,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2961 u122 122),(R (R Z7775 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R Z6210 u82 82),Z1344,Z1344⟩,⟨Z2303,(R Z7179 u82 82),Z2303,Z2303⟩,Z3219⟩,⟨⟨Z612,(R (R Z5104 u32 32) u96 96),Z612,Z612⟩,⟨Z1519,(R Z6610 u44 44),Z1519,Z1519⟩,⟨(R (R Z2476 u40 40) u44 44),Z7366,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,Z5623,Z758,Z758⟩,⟨Z1911,(R (R Z6880 u58 58) u122 122),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z7694,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1236,Z6022,Z1236,Z1236⟩,⟨Z2121,(R (R Z7035 u58 58) u122 122),Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7812,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z502,(R (R (R Z4838 u32 32) u72 72) u96 96),Z502,Z502⟩,⟨Z1382,Z6310,Z1382,Z1382⟩,⟨Z2347,(R Z7230 u82 82),Z2347,Z2347⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z646 79),Z5164,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R (R (R Z6688 u44 44) u58 58) u122 122),Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z7434,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5723 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,(R Z6915 u82 82),Z1943,Z1943⟩,⟨(R u86 Z2797 86),(R Z7725 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z300,(R (R Z4079 u32 32) u96 96),Z300,Z300⟩,⟨Z1274,Z6086,Z1274,Z1274⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R Z7081 u58 58) u122 122),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R Z3120 u122 122),(R (R Z7850 u58 58) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4897 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1424,(R (R Z6446 u58 58) u122 122),Z1424,Z1424⟩,⟨Z2363,(R Z7254 u82 82),Z2363,Z2363⟩,Z3264⟩,⟨⟨Z695,(R (R (R Z5455 u32 32) u87 87) u96 96),Z695,Z695⟩,⟨(R Z1735 u36 36),Z6718,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z7577 u58 58) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5748 u32 32) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1963 104),(R (R Z6981 u58 58) u122 122),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2881 u24 24),(R (R Z7747 u58 58) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4472 u32 32) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1300,(R Z6152 u44 44),Z1300,Z1300⟩,⟨Z2238,(R (R Z7127 u58 58) u122 122),Z2238,Z2238⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z589 u44 44),(R Z4976 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,Z6554,Z1473,Z1473⟩,⟨(R Z2395 u106 106),(R Z7290 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3325⟩,⟨⟨Z715,Z5512,Z715,Z715⟩,⟨(R u100 Z1799 100),(R (R Z6759 u44 44) u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2623 113),(R (R Z7622 u58 58) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R Z5581 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6848,Z1871,Z1871⟩,⟨Z2700,(R (R Z7666 u58 58) u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3863,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),(R Z5964 u82 82),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2029,Z7014,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z7787 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4552 u32 32) u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1351,(R Z6218 u82 82),Z1351,Z1351⟩,⟨Z2326,(R Z7190 u82 82),Z2326,Z2326⟩,(R Z3226 u122 122)⟩,⟨⟨Z616,(R (R Z5116 u32 32) u96 96),Z616,Z616⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z6626 u58 58) u122 122),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u104 Z2491 104),(R (R Z7387 u58 58) u122 122),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R (R Z5655 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,Z6890,Z1920,Z1920⟩,⟨Z2753,(R Z7700 u44 44),Z2753,Z2753⟩⟩,⟨⟨Z258,(R (R Z3930 u32 32) u96 96),Z258,Z258⟩,⟨Z1245,Z6030,Z1245,Z1245⟩,⟨(R Z2130 u106 106),(R Z7042 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z7817 u58 58) u122 122),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1389,(R Z6330 u44 44),Z1389,Z1389⟩,⟨Z2351,(R Z7236 u82 82),Z2351,Z2351⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z657 79),Z5188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6698 u58 58) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z7449,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5729 u32 32) u96 96) u120 120),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1950 u40 40),(R Z6927 u44 44),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2806,(R (R Z7729 u58 58) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4325 u32 32) u87 87) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,(R (R Z6099 u58 58) u122 122),Z1283,Z1283⟩,⟨(R Z2214 u44 44),Z7110,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3124⟩,⟨⟨(R u79 Z550 79),Z4912,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1434 84),(R (R Z6492 u58 58) u122 122),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u42 Z2367 42),(R (R (R Z7264 u58 58) u82 82) u122 122),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3269 63)⟩,⟨⟨Z703,(R (R (R Z5460 u32 32) u87 87) u96 96),Z703,Z703⟩,⟨(R Z1763 u106 106),Z6725,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2570 113),Z7585,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3816,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),(R (R Z5752 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1967,Z6988,Z1967,Z1967⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7759 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4520 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1313 u58 58),(R (R Z6166 u58 58) u122 122),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2274,(R (R Z7144 u58 58) u122 122),Z2274,Z2274⟩,Z3177⟩,⟨⟨Z594,(R (R Z5004 u32 32) u96 96),Z594,Z594⟩,⟨Z1490,Z6564,Z1490,Z1490⟩,⟨(R Z2399 u106 106),(R (R Z7342 u58 58) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3335⟩,⟨⟨Z719,(R (R Z5533 u32 32) u96 96),Z719,Z719⟩,⟨Z1811,(R Z6788 u44 44),Z1811,Z1811⟩,⟨(R u113 Z2634 113),(R (R Z7631 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R (R Z5599 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R (R Z6862 u58 58) u122 122),Z1886,Z1886⟩,⟨(R u49 Z2718 49),(R (R Z7684 u58 58) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5992,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z7027 u44 44),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7793 u58 58) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R (R Z4740 u32 32) u72 72) u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1364,(R Z6228 u82 82),Z1364,Z1364⟩,⟨Z2330,(R (R (R Z7201 u58 58) u82 82) u122 122),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z5140 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1534 86),(R (R Z6670 u58 58) u122 122),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u104 Z2495 104),Z7395,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1929,(R Z6901 u82 82),Z1929,Z1929⟩,⟨Z2764,Z7708,Z2764,Z2764⟩⟩,⟨⟨(R u86 Z281 86),(R Z4002 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1261,Z6062,Z1261,Z1261⟩,⟨Z2135,(R Z7049 u82 82),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R (R Z7839 u58 58) u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R (R Z6347 u58 58) u122 122),Z1394,Z1394⟩,⟨(R u42 Z2355 42),(R (R Z7243 u44 44) u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3255 127)⟩,⟨⟨Z669,(R Z5425 u87 87),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6706 u58 58) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z7460 u58 58) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z917,(R (R Z5739 u32 32) u96 96),Z917,Z917⟩,⟨(R u104 Z1954 104),Z6961,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2815 63),Z7735,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4377 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,Z6118,Z1288,Z1288⟩,⟨Z2223,Z7118,Z2223,Z2223⟩,(R u63 Z3136 63)⟩,⟨⟨(R u79 Z557 79),Z4920,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z6530 u58 58) u122 122),Z1447,Z1447⟩,⟨Z2378,(R (R (R Z7271 u58 58) u82 82) u122 122),Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨Z707,(R Z5477 u87 87),Z707,Z707⟩,⟨(R Z1786 u36 36),(R (R Z6730 u58 58) u122 122),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),(R Z7592 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3827,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5811 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1977,Z6993,Z1977,Z1977⟩,⟨(R u49 Z2929 49),Z7763,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4532 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1326,(R Z6182 u82 82),Z1326,Z1326⟩,⟨Z2278,(R Z7164 u44 44),Z2278,Z2278⟩,(R Z3198 u58 58)⟩,⟨⟨Z601,(R (R (R Z5009 u32 32) u96 96) u120 120),Z601,Z601⟩,⟨Z1495,Z6570,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7349,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3353⟩,⟨⟨Z723,(R (R Z5538 u32 32) u96 96),Z723,Z723⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6816,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2647,Z7641,Z2647,Z2647⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34911 ok34911)
