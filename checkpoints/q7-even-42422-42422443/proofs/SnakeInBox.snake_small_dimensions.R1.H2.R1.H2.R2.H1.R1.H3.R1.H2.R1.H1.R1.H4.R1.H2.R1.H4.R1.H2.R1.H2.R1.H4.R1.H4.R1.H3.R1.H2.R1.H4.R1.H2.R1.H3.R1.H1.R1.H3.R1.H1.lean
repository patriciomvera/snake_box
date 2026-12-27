import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 828753596807315494) (lf 57349)) (node (lf 221199) (lf 8264925057125391384604) (lf 221199) (lf 221199)) (node (lf 11806492703664705601568) (lf 963883575726948428) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 122608834805830) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907719) (lf 3449251) (lf 846777891189915704) (lf 9731907719)) (node (lf 1908873) (lf 837768490630152236) (lf 1908873) (lf 1908873)) (node (lf 99740291233317385788735498) (lf 122604674056200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 765686709349597192) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 837748700628860944) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299827) (lf 900815587818078254) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 105015977410596) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549821) (lf 7453313345080875483148) (lf 16980549821) (lf 16980549821))) (node (node (lf 14429642899) (lf 1135007171857055798) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9150548930943806783542) (lf 16711622837) (lf 16711622837)) (node (lf 942147) (lf 882810542271004722) (lf 942147) (lf 942147)) (node (lf 3195157) (lf 9002920916466635718676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3490127) (lf 828755795830571050) (lf 1204363)) (node (lf 1826959) (lf 8264979100320919928860) (lf 1826959) (lf 1826959)) (node (lf 15369576645) (lf 8265105228598277226574) (lf 15369576645) (lf 15369576645)) (node (lf 16040943791) (lf 122609640112210) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 100065759117347) (lf 9002920936257845018680) (lf 9597722763)) (node (lf 1053944578863022218) (lf 900822184887795756) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 43435743043599) (lf 860290892316508172) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440295481) (lf 846751502642413576) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 85772108136476) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 1008901981559586862) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626206978131) (lf 134153237332004) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056383) (lf 8560181039900245147660) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635262088) (lf 963880281621315656) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001260109995) (lf 102262098198586) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 1099000916571226162) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1044928579017981988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3277149) (lf 8560181056392919564330) (lf 10000343173)) (node (lf 303139) (lf 900805694897848348) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1135030259722092640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577896691) (lf 630578717038575624) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 1116991674574110772) (lf 909830484728037436) (lf 42334217805837)) (node (lf 16040452267) (lf 963880277192015916) (lf 16040452267) (lf 16040452267)) (node (lf 123159128375440) (lf 1099000914021089292) (lf 123159128375440) (lf 123159128375440)) (node (lf 141303956185273) (lf 6936642381429482881036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 119856968712236) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 1008905279020466228) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 1004418176765280294) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 1098959680723779604) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 981902376712224854) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 7516815424) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257863) (lf 882810542942093372) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 1098979471933243428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 846774592386596914) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 981870488190664732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512069) (lf 1004393985495842824) (lf 13490512069) (lf 13490512069)) (node (lf 13724936103172250566708) (lf 8559955857719852957704) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154255887) (lf 702640709660016656) (lf 107758314258500) (lf 3154255887)) (node (lf 100617462112403) (lf 1117010363385823276) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400341) (lf 1004418175557320724) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 7231871351402665394188) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516071190661) (lf 900818891721736244) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 8043744285419708792884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1004411579963850794) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 828743701202665492) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 819740897712635932) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332548252) (lf 109958679593032) (lf 103916332548252) (lf 103916332548252)) (node (lf 136904835899593) (lf 945863686705791044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 111056580591652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 7453367402570055188518) (lf 548869)) (node (lf 1319063) (lf 810733699934355484) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 981902372551442508) (lf 614467) (lf 614467)) (node (lf 16913350884) (lf 1099000917913403462) (lf 16913350884) (lf 16913350884))) (node (node (lf 9731907717) (lf 3219847) (lf 7453367412465659838520) (lf 9731907717)) (node (lf 32438747504683) (lf 927840484519739436) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 1099000913752653832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 7305712368694143107080) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 900799095412162576) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 1135002771931004974) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 108864469516324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007735) (lf 8560117989505461846028) (lf 1007735) (lf 1007735))) (node (node (lf 7896026202252887867526) (lf 1116994972370796602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 900822184887844922) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 909832140035276850) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9003056024455457079316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3227987) (lf 7231970447087142141994) (lf 1089541)) (node (lf 4362346525) (lf 85767007764508) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 1008919573745631310) (lf 47834058006599) (lf 47834058006599)) (node (lf 1076488969238724782) (lf 1099000918718709842) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476787339) (lf 109961363914787) (lf 1044936275599753272) (lf 11476787339)) (node (lf 33538124898317) (lf 102262098051116) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 1004411577950584844) (lf 16040714443) (lf 16040714443)) (node (lf 66528305946681) (lf 882780299661443080) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 1008892088639291420) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 819754092523339828) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 860285396503117862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 76971988680716) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1117002668952191048) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9150566947541339553850) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908965) (lf 891817741928415288) (lf 1908965) (lf 1908965)) (node (lf 3162407) (lf 891810587452260388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 8560199070791429079082) (lf 13221666949)) (node (lf 1368227) (lf 963856087936237596) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 122608700391487) (lf 1646665) (lf 1646665)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136196747268) (lf 963880284506996808) (lf 103360267747388) (lf 81000834017453136196747268)) (node (lf 1433745) (lf 1117002666804314156) (lf 1433745) (lf 1433745)) (node (lf 50033618214931) (lf 860280997248581652) (lf 50033618214931) (lf 50033618214931)) (node (lf 1121531563521933496) (lf 828739301008506892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1243022086335799314) (lf 138548666662956) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 101717107957927) (lf 900818886621462580) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 122606687322150) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018081) (lf 6936741465019331723284) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521685) (lf 1135024764043100246) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311917) (lf 1008919572671742016) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 1004413780195098684) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 103360267517988) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 9002893911361545863218) (lf 13355901063)) (node (lf 11745419399) (lf 9150593952646429409308) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 860290892048072712) (lf 13490512009) (lf 13490512009)) (node (lf 16443662517) (lf 828737101985251336) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723143) (lf 810727101253910544) (lf 9003056050843736145988) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 123152819290156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16376283284) (lf 122605479362580) (lf 16376283284) (lf 16376283284)) (node (lf 16846119099) (lf 7231889365801174908940) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 981883685014552628) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1004413778987139114) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 7231970434992514236436) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638221) (lf 85767007600668) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150149788) (lf 8043744296414825070664) (lf 138551150149788) (lf 138551150149788)) (node (lf 1925227) (lf 122608700588100) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 127550328864804) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 9002893904764476096550) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 810733702350274588) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1008926169741606988) (lf 1663171) (lf 1663171)) (node (lf 2064612) (lf 122609103208522) (lf 2064612) (lf 2064612))) (node (node (lf 110511187435657) (lf 3359103) (lf 9002893914660080746552) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 98963563118636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688581) (lf 122604942032908) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880247) (lf 6936804508817045258248) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 79172354015248) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864357) (lf 900815590502498350) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 115461539381284) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105595) (lf 846753701665669132) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 117657945423936) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 102262098100282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 105015306551346) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 91265370996772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 8560136020396645777450) (lf 4630585349)) (node (lf 6510092321) (lf 1008892084880932892) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 9150566962934502342742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202318730371182) (lf 127558314950744) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 13624500363) (lf 138548666662979) (lf 9003056044246666379320) (lf 13624500363)) (node (lf 1433647) (lf 5100797996) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1004418175020449804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 8560181037701221892104) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 95667712540716) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 837768491032854580) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126021967331868826) (lf 860290894061338662) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067577) (lf 1098955282677727244) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 123155503644748) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 981894675969933376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876165) (lf 105015709204536) (lf 1876165) (lf 1876165)) (node (lf 3195179) (lf 1098976173398310948) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1098971775352143914) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 1116978477548535836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745223) (lf 127558314950719) (lf 57730333745223) (lf 57730333745223)) (node (lf 16309182643) (lf 8559919828922833928200) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 83572547747856) (lf 1098981670956793916) (lf 702640716170477700)) (node (lf 30240126951443) (lf 123151745384492) (lf 30240126951443) (lf 30240126951443)) (node (lf 14698602707) (lf 860288693830090772) (lf 14698602707) (lf 14698602707)) (node (lf 8389615707) (lf 909804095509135372) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 900815593186852910) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 9150485879449511854132) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1099000915765919782) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 6936777493816350752788) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 123155503775840) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 123152819290176) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 105015977672764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 909834881834975268) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 9002920932959310135346) (lf 40133315338245)) (node (lf 1515687) (lf 819750793317302316) (lf 1515687) (lf 1515687)) (node (lf 1044945627757707400) (lf 891817738707189768) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905641205941) (lf 74772696563720) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892722831) (lf 7379481334988652527632) (lf 9003056051943247773766) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 138546787516460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 8560054939110678544396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 1135006072345428020) (lf 1237015) (lf 1237015)) (node (lf 1405189058262908980) (lf 1116991671688364084) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 876645) (lf 122606955757610) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 846758099980615700) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413228692) (lf 1008892084880769052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516151) (lf 981894677446475848) (lf 516151) (lf 516151)) (node (lf 8255266859) (lf 1099000917779185732) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 6789167522324991524902) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 7231952432688632627242) (lf 1335429)) (node (lf 1237135) (lf 837755296893321244) (lf 1237135) (lf 1237135)) (node (lf 11953832472922519257092) (lf 123152819290188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3506559) (lf 9002902921859335503928) (lf 1138699)) (node (lf 129204361715851) (lf 100059853537324) (lf 129204361715851) (lf 129204361715851)) (node (lf 1495245658989871116) (lf 860285394758287372) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 9150697582724241866934) (lf 8560117987306438590472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 819740904289386524) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 95665028431918) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900407449987498056) (lf 12818546724) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 720660063086346376) (lf 136349643374656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393267) (lf 900822187572265018) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 1044957721042681906) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 882798990016725028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 882798991359115306) (lf 2483200005)) (node (lf 10805780625) (lf 900805692481929244) (lf 10805780625) (lf 10805780625)) (node (lf 127008023060679) (lf 1008926170815397978) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679251) (lf 127558314950748) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143932939) (lf 100060054863916) (lf 882808887232200764) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 7516717100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101141137) (lf 122604942491660) (lf 15101141137) (lf 15101141137)) (node (lf 136905775456441) (lf 1098953083654438920) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 10201071660) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 9150422829054728552500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725987057755) (lf 891817740720455718) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 846758097832935444) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 963883580156198990) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 1135017065582231616) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 1044940129259290680) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 909828284765110308) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 828760193877082162) (lf 4765048839)) (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 860268901815189512) (lf 48933166948361) (lf 48933166948361)) (node (lf 112434676557187077582389300) (lf 6789068426640514777096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771571798148) (lf 900803498022076432) (lf 9002902928456405270596) (lf 85771571798148)) (node (lf 92487031319406406334308386) (lf 981897974504865836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14698569875) (lf 891817739512496148) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 1098955282677268492) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925139) (lf 1116988375301029934) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 98963563315252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 860290894329774122) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 6936804515414115024916) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 138548666663024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 138546787516480) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196222757368004680) (lf 891820491177246788) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211577) (lf 1098986069003108388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188989884648439812) (lf 3309941) (lf 1098976173398655026) (lf 1188989884648439812)) (node (lf 15637880999) (lf 95662612267052) (lf 15637880999) (lf 15637880999)) (node (lf 58829979639883) (lf 945860934235734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980549813) (lf 6936741458422261956616) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 810727102864588816) (lf 127550328897624) (lf 13892706439)) (node (lf 31339638579221) (lf 8264952088618760306734) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 122606955348004) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599029) (lf 801717705391882252) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268893319) (lf 981884784526180406) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 100063074844726) (lf 12416639129) (lf 12416639129)) (node (lf 843843) (lf 860288695843356722) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 8560172037099036901396) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 783712101364776988) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 9150593976835685220424) (lf 1564847) (lf 1564847)) (node (lf 1925323) (lf 1004418178912763974) (lf 1925323) (lf 1925323)) (node (lf 3195205) (lf 765703202024013862) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 8560118003799113007142) (lf 90117)) (node (lf 188431) (lf 6862999529118679597084) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 981897974504865868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778631) (lf 3506553) (lf 8560136028093227171896) (lf 10268778631)) (node (lf 15637880969) (lf 98960341893164) (lf 15637880969) (lf 15637880969)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8560054936911655288840) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 900799095143661584) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 95662612414510) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 122608163455012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 7748461250260765179916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159239) (lf 102264782454842) (lf 12282159239) (lf 12282159239)) (node (lf 136901614280857) (lf 9150566945342316298294) (lf 136901614280857) (lf 136901614280857)) (node (lf 106994141370981130044981282) (lf 1004410480989077554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 81370035191828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3539279) (lf 828755796099006506) (lf 1597579)) (node (lf 8191210140627507527822) (lf 837755300114546716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490495621) (lf 9150548944137946316878) (lf 13490495621) (lf 13490495621)) (node (lf 16040911055) (lf 1044950575089516626) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 100065759223862) (lf 945857082723811384) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 102259682132012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 882810539720867852) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926621122665) (lf 8560136001704948105224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 927827295346475036) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 9150593962542034059310) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626206978123) (lf 134155384815652) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 909804096448970764) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 981894680130830408) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1116994970222952506) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 860290895269298232) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 828760191729549348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 7748542331546732412970) (lf 13221568645)) (node (lf 319523) (lf 9150485866255372320796) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 105012488036360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846332147) (lf 6272523563778688778248) (lf 16846332147) (lf 16846332147))) (node (node (lf 80999653353768227677749252) (lf 1116991671687995444) (lf 909830484996472892) (lf 80999653353768227677749252)) (node (lf 11745419407) (lf 981894675969933356) (lf 11745419407) (lf 11745419407)) (node (lf 15034024080) (lf 105013292859412) (lf 15034024080) (lf 15034024080)) (node (lf 1153058410315284712) (lf 666609716570521612) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 123155503644716) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 98963563216948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 105014501244966) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657838145) (lf 6936723450620822208532) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 1008923974476496982) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 136347495530560) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257831) (lf 1004410481660166204) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 882808885621522468) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 846774592655032370) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 860280996443275272) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 1044942872669519940) (lf 5301739535)) (node (lf 133602945179827) (lf 1008926169741606956) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 105013293285396) (lf 16443285653) (lf 16443285653)) (node (lf 16846315707) (lf 747674509863337996) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 98966247669812) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313305) (lf 909820588183773226) (lf 70925010313305) (lf 70925010313305)) (node (lf 3211529) (lf 828743701471100948) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 837755296490553372) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198964) (lf 1117002666804346952) (lf 138551150198964) (lf 138551150198964)) (node (lf 16712016101) (lf 1004418178778546244) (lf 16712016101) (lf 16712016101)) (node (lf 3178813) (lf 111056849027108) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 882796792335859750) (lf 155655)) (node (lf 1319055) (lf 7896017197248293535772) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 1917156) (lf 945866985240674378) (lf 1917156) (lf 1917156))) (node (node (lf 10268778629) (lf 3391869) (lf 882806687940509752) (lf 10268778629)) (node (lf 58827831894059) (lf 963869282075574316) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 860268902083624972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 801715506368626696) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956873) (lf 900799097828081680) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 900815588086579246) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 122608834625572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007727) (lf 9002839847275296391180) (lf 1007727) (lf 1007727))) (node (node (lf 84122774184073) (lf 109961363914816) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 102259682181178) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1004413779524010034) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 765703198936973348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3277139) (lf 7453331375972059414570) (lf 872488965)) (node (lf 6509830173) (lf 927827290380304412) (lf 6509830173) (lf 6509830173)) (node (lf 47833655336967) (lf 9150593980134220103758) (lf 47833655336967) (lf 47833655336967)) (node (lf 1657395039200723048) (lf 12818546776) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624270987) (lf 10201169955) (lf 1098979471933505592) (lf 13624270987)) (node (lf 33538124849165) (lf 1116994970222805036) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197967) (lf 909832137485139980) (lf 13893197967) (lf 13893197967)) (node (lf 70926621024345) (lf 8560172030501967134728) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570207763) (lf 85772108431388) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 7379517383576880857140) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 1004400584578973734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 1044912086343942156) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 1135017067461705800) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1008908578629353530) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 1004411580903374904) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 97862440861732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 9002920928561263624234) (lf 882786900221427845)) (node (lf 1400995) (lf 981870486714155036) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 107764958093380) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577880243) (lf 7231754255613330292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 109962102440008) (lf 1044938474623008828) (lf 86321394720907)) (node (lf 1425552) (lf 1135017065582231596) (lf 1425552) (lf 1425552)) (node (lf 12470512453668972421186) (lf 1004396185324437524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315186360) (lf 846753699786424332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243022085866012676) (lf 810743600639279150) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107957911) (lf 7600959377255090946100) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788972978204) (lf 1044940128051331110) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304157634784) (lf 7453250299084138692628) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 51129505521677) (lf 1008926173499752538) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 981902372551442496) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 1004418178241675324) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 1044938474622779428) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 891810588660383794) (lf 13356032135)) (node (lf 12282290311) (lf 9298167905236374257692) (lf 12282290311) (lf 12282290311)) (node (lf 15638012101) (lf 1004406080123928584) (lf 15638012101) (lf 15638012101)) (node (lf 139104933028069) (lf 846751500763168776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 900799095143497744) (lf 108857825886278) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 1117015860944044076) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134154513055892) (lf 1044940126843371540) (lf 134154513055892) (lf 134154513055892)) (node (lf 2072701) (lf 7453250294686092181516) (lf 2072701) (lf 2072701))) (node (node (lf 12147990677) (lf 1008905282778824756) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023607) (lf 9298140896832749518900) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 1004418177033715754) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326217) (lf 7305757411287486660628) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 927827290380140572) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 8265105225299742343240) (lf 1564735) (lf 1564735)) (node (lf 7449960523) (lf 1044942878508122180) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 134148203937828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 6789203553321033809962) (lf 1106053)) (node (lf 1269903) (lf 9150395794262824747036) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 119854284357708) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 111063492952138) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 3383707) (lf 891813887195267128) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 1116991671687872556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 860278797688422412) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 7231952413996934955016) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1116971880478769168) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 9150485876150976970798) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769431) (lf 122609640030244) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105591) (lf 846753701934104588) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 119856968712256) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550600218) (lf 1116994970222854202) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 122607492595762) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 1044926379994693668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 9002857878166480322602) (lf 1409392645)) (node (lf 10805813401) (lf 85769423683612) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723048) (lf 134153237332056) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7453250302387237781643) (lf 89620667007004) (lf 7305793462074738245692) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 113254932676652) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190345) (lf 105012756414476) (lf 15101190345) (lf 15101190345)) (node (lf 113643749955258445145505848) (lf 9002902895471056437256) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 98966247473196) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 7379535397975390371892) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1126021967331803290) (lf 1004406082137194534) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 9003056020057410568204) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 10201464908) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 1008916274136809536) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 122607895248952) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 846777889042399268) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 9003056036550084984874) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 1134992876326453276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 134155384815679) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 810731505474502672) (lf 9003056046445689634876) (lf 79174300680324)) (node (lf 32439150206995) (lf 7516815404) (lf 32439150206995) (lf 32439150206995)) (node (lf 16309215443) (lf 1004406080929234964) (lf 16309215443) (lf 16309215443)) (node (lf 8389615675) (lf 76971719819276) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 95667712786478) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 927840484519936052) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 860285396771553322) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 7305712375291212873748) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 1117015863091724384) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1117015860944044096) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454227529) (lf 122608163717180) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 107758045659172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188959098322862084) (lf 3178869) (lf 97862709608498) (lf 1188959098322862084)) (node (lf 1368201) (lf 837765192095219756) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 1004411577682149384) (lf 1663051) (lf 1663051)) (node (lf 16712114357) (lf 1044909887320260616) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222795) (lf 6715425569931664982032) (lf 111056849141834) (lf 11745222795)) (node (lf 1482805) (lf 810743594733699118) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 105014500835364) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227422780) (lf 6789203536828359393292) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3691175955) (lf 100065759199286) (lf 3691175955) (lf 3691175955)) (node (lf 1405189058732695604) (lf 9298276004821570879540) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 942181) (lf 1044940128319766570) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 8560136008302017871892) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 85769423519772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516143) (lf 9150566955237920948296) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 909835989198389318) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 6936741474914936373286) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 7305739408983605051434) (lf 1138823)) (node (lf 1564823) (lf 7379535384781250838556) (lf 1564823) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 1117015860944044108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 115461539430482) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3539327) (lf 909828285704781880) (lf 2885787659)) (node (lf 837765199679471754) (lf 100063074762796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495245658989821964) (lf 1004400582834143244) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2039929) (lf 9002839845076273135624) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 837755302798901276) (lf 1187981) (lf 1187981)) (node (lf 64324987297813) (lf 8043708253324154880046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248486510664) (lf 14966030372) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056439) (lf 882782498684698636) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278484) (lf 138548666662976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 9298059835337991585850) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1098976173398417458) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 909820588183601188) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8560172049193664806954) (lf 4630683653)) (node (lf 15100813465) (lf 7896107269240841109532) (lf 15100813465) (lf 15100813465)) (node (lf 118210990497927) (lf 9150593986731289870426) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679219) (lf 134155384815708) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 102259078152236) (lf 8560172059089269456956) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 136347495432236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034073288) (lf 1044940126306500620) (lf 15034073288) (lf 15034073288)) (node (lf 141303956283625) (lf 9003056017858387312648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 109961363914796) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925844) (lf 9297996781644673400884) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332555816989) (lf 1004411579695415334) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 882786895388770324) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1008919576429985870) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 117653516156992) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 1044957721445335096) (lf 6912794663) (lf 6912794663)) (node (lf 3506477) (lf 101160975794212) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9002839868166017318962) (lf 9597689991)) (node (lf 30239724199943) (lf 9150548916650155622428) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 105012487553032) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724936103172250681396) (lf 6936642379230459625480) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 963853892805378064) (lf 909834882774548548) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 1008919572671741996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 6272640659568023879692) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657349) (lf 819754098428919860) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 1116991671688069172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 882810541734133802) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7231952420594004721684) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 1135043455740772472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 963880277192048712) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835915977) (lf 1004411581708681284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 108857557303332) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989885118226438) (lf 3342709) (lf 9003056040948131495986) (lf 1188989885118226438)) (node (lf 15637733513) (lf 1008901980485435436) (lf 15637733513) (lf 15637733513)) (node (lf 50033081278475) (lf 105012487979016) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443547829) (lf 7231889363602151653384) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892968591) (lf 9150395787665754980368) (lf 134148203970648) (lf 13892968591)) (node (lf 64325255864371) (lf 9150395804158429397038) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 105015306240036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598973) (lf 9002812825677532119052) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282175639) (lf 1008906382290452534) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 900819988549009462) (lf 16711622839) (lf 16711622839)) (node (lf 843811) (lf 1004403883919212594) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 7379481341585722294300) (lf 270359) (lf 270359)) (node (lf 11806208975238779568160) (lf 9298167929425630068808) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925291) (lf 108864469663814) (lf 1925291) (lf 1925291)) (node (lf 3227973) (lf 8560054953404329705510) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7231970444888118886438) (lf 155653)) (node (lf 86441664369572614215221262) (lf 810733699129049116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1008919572671742028) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1044957722384859206) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370119) (lf 3539321) (lf 9002857885863061717048) (lf 110511187370119)) (node (lf 127555698213000) (lf 900818886352863276) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410416439435) (lf 1044957718224109576) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986667575) (lf 6789203534629336137736) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 79169937997840) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 1008901980485582894) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 107764957872164) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056891) (lf 828739303156154380) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 900822190256619578) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9150593966940080570422) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 891817741525762098) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 1098959680724205588) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3162451) (lf 8560118005998136262698) (lf 1335443)) (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 8265123242996786741326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 1044957723190165586) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 102264782479418) (lf 9002956965054864048184) (lf 11476770955)) (node (lf 33538124898341) (lf 927843783054671916) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920488879339913230) (lf 1004410478438940684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077785) (lf 7305793433487435923464) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675923) (lf 963856092365504540) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 9298167915131978907694) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398212635) (lf 860280998456541222) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 8560199054298754662412) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 1008916277895102536) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 9150548933142830039098) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 882810542673657912) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 846774590507466788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 909820589123387434) (lf 10000375941)) (node (lf 352291) (lf 9298059818845317169180) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 12818571300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662547) (lf 6567671468958578475016) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000833945388945089052676) (lf 1116999922052169780) (lf 8560199080687033729084) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1008916274136809516) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 122605478903828) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 9002677717688710758412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 10201464876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 1116991671687970868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 122606687289382) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050873) (lf 9002758786880050085908) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537051025421) (lf 117657945636950) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 138546787221568) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 891817742196850748) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 909830483788398628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 9298140883638609985564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 860285394489851912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114419) (lf 765686706262540296) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301723147) (lf 7379400270195359711248) (lf 1098986069003272260) (lf 5301723147)) (node (lf 133603213631667) (lf 119854284357676) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376283332) (lf 122605479329812) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 8560036924712169029644) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147957909) (lf 927840489486008372) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 9150548929844295155764) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 909832139498405930) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 85766202294300) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 7896134315027861192776) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016073) (lf 122608700555332) (lf 16712016073) (lf 16712016073)) (node (lf 3277117) (lf 1098989367538040868) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 882796792604295206) (lf 155659)) (node (lf 1564833) (lf 8043591149838238384156) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 117655261069388) (lf 1614019) (lf 1614019)) (node (lf 2064618) (lf 1004418179181199434) (lf 2064618) (lf 2064618))) (node (node (lf 13490004101) (lf 3416479) (lf 882806688208945208) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 981883680853491756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 1004384090159480844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 8560090965708674318344) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 9150485859658302554128) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 7896107279136445759534) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 111063492804644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 7231970430594467725324) (lf 974959) (lf 974959))) (node (node (lf 101715094462613) (lf 10201169984) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624059232299) (lf 927843783054721082) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 945860937054306354) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 846767993437601828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 846770194340085802) (lf 1409359877)) (node (lf 4362346513) (lf 963856087936139292) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 8265123247394833252438) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200723048) (lf 14966030424) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 117657945423907) (lf 1044936275599786040) (lf 11476885643)) (node (lf 1351112876580225036) (lf 1135009369000722476) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16040714439) (lf 1004413776973873164) (lf 16040714439) (lf 16040714439)) (node (lf 66527500640313) (lf 9002893888271801679880) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422740499) (lf 1116978479696379932) (lf 3422740499) (lf 3422740499)) (node (lf 134702859493557) (lf 819754095744565300) (lf 134702859493557) (lf 134702859493557)) (node (lf 120410684874907) (lf 860288695038050342) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 1098955282677694476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 117657945423948) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 9150593969139103825978) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 945860937456959544) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 97862709297188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3490145) (lf 93464663097386) (lf 1105927)) (node (lf 1466531) (lf 1008892084881031196) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 122609640030271) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315731) (lf 7305541231908302716936) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 1117012567442522202) (lf 1098981670956761148) (lf 86321394720901)) (node (lf 1466419) (lf 113254932774956) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 860285395295158292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410180968632) (lf 882782497342259212) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182836931262867980292) (lf 819750799894036526) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 7896107282434980642868) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441746460) (lf 1044957720237375526) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 1117012564556841050) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1008923970718318656) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 105015977639996) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 1098981670956531748) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8560181060790966075442) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 1116978477548830748) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 882810539452432392) (lf 13490495625) (lf 13490495625)) (node (lf 16980582645) (lf 882780298319003656) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956875) (lf 79169937834000) (lf 1044943972181147718) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1135030259721961516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154513055892) (lf 1044957719029415956) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727329235005) (lf 765688908372852748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147925125) (lf 98966247964724) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023605) (lf 1008905280094470196) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668512) (lf 105014769680426) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195149) (lf 7453331363877431509012) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 963856087935975452) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 9150548940839411433544) (lf 532543) (lf 532543)) (node (lf 7449960491) (lf 1044957722250641476) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 134148203970596) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 9002812842170206535722) (lf 1138821)) (node (lf 1564827) (lf 9297969746852769595420) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1117012562409111628) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 122609103241290) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490135177) (lf 3408255) (lf 891813887463702584) (lf 13490135177)) (node (lf 102816082649227) (lf 1135006070465789996) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 1004393985764278284) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781943) (lf 7305739390291907379208) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 85772107874332) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 927837185985052718) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 12818513956) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105583) (lf 8560136003903971360780) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 123155503644736) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648939) (lf 1135009369000771642) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 122607492628530) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 1098969576328445988) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 7305793452179133595690) (lf 2483134469)) (node (lf 10805813393) (lf 1116978477548437532) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 1008923971792142422) (lf 118211393167559) (lf 118211393167559)) (node (lf 202318730371176) (lf 134155384815704) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 1155085) (lf 89620667269148) (lf 7453367414664683094076) (lf 1155085)) (node (lf 61026049810471) (lf 119852807749676) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181585) (lf 122604942458892) (lf 13893181585) (lf 13893181585)) (node (lf 136905775554793) (lf 74772965425160) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 100065759117356) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520925874) (lf 8264979113515059462196) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956382669815962) (lf 882810541465698342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 801722100888141844) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 136349643374668) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 109958679560256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 105015709237304) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 882806686598234148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 6936804531906789441586) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 9150512887853136592924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 860264503768612872) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727597867061) (lf 666607514057605128) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771571798154) (lf 819738704729260048) (lf 891820484265033796) (lf 85771571798154)) (node (lf 32439284424723) (lf 136347495530540) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430134419) (lf 882810540257738772) (lf 14430134419) (lf 14430134419)) (node (lf 8255332411) (lf 76971988254732) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876947) (lf 963865987970154542) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 981883680853688372) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1004400584847409194) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 801722103438393364) (lf 3227907) (lf 3227907))) (node (node (lf 85835946946058649289785356) (lf 1135030261601239136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714830349899919687724) (lf 1135030259721961536) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66528037642313) (lf 1044940129527726140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 107758314094628) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205138888510980100) (lf 3195253) (lf 1044932977064869938) (lf 9740205138888510980100)) (node (lf 1908903) (lf 95661806960684) (lf 1908903) (lf 1908903)) (node (lf 50033081294923) (lf 909832137216704520) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980549861) (lf 1098953083654012936) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 810727102059282448) (lf 1044946171204403274) (lf 13892706443)) (node (lf 33538930286643) (lf 7379508373079091216430) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254343) (lf 122606686879780) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675216444) (lf 6936777489418304241676) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 900819991233364022) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 900819985864589366) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 1044957720505810986) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 9002857866071852417044) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 1116978477548273692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564859) (lf 9298140907827865796680) (lf 1564859) (lf 1564859)) (node (lf 1958123) (lf 1004413780866187334) (lf 1958123) (lf 1958123)) (node (lf 3547567) (lf 7231889380094826070054) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7453313361573549899818) (lf 1204359)) (node (lf 1826967) (lf 837755297698627612) (lf 1826967) (lf 1826967)) (node (lf 11953940559313576148996) (lf 1135030259721961548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449731119) (lf 122609640079442) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 10201096236) (lf 909828285973217336) (lf 5033271307)) (node (lf 1053944579064422562) (lf 1116992771199516716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 66528440393785) (lf 7231970428395444469768) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805715081) (lf 85772108038172) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025198314593337364) (lf 8265069182209072152622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 127556167467044) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 828746454143238280) (lf 109961363947592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393259) (lf 963872580610654266) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1098983324385181746) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 93464394285092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9002893906963499352106) (lf 4630814725)) (node (lf 15100813457) (lf 8043681221830785957916) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 9298167939321234718810) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986896947) (lf 1099005865245966440) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 10939662380) (lf 9002893916859104002108) (lf 42333143965709)) (node (lf 11745452199) (lf 138546787123244) (lf 11745452199) (lf 11745452199)) (node (lf 13826064528) (lf 1044957718492545036) (lf 13826064528) (lf 13826064528)) (node (lf 141303956283577) (lf 666609713080860684) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 10201169964) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 900818886352961588) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 1004413778718703654) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 891794094777729044) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 1117005967487074382) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 119852807848000) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 1098983324787834936) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 101161244229668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 7231970451485188653106) (lf 10134560903)) (node (lf 56628540203047) (lf 9298122869240100470812) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 122604673597448) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724918087124272316468) (lf 7231790284410349322248) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973579) (lf 1008889889079164944) (lf 8560199085085080240196) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 1008923970718318636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 1004413777510744084) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 6789149493632830849036) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339658901) (lf 837768496938434612) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 9150512901047276126260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1004410480452206634) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 7305739396888977145876) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 783712100156801052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 981894675969966152) (lf 139100906021021) (lf 139100906021021)) (node (lf 16712016103) (lf 909834889686761540) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 1044943972181000228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989885118226436) (lf 3252619) (lf 7231970454783723536440) (lf 1188989885118226436)) (node (lf 1515657) (lf 1135002771930857516) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 122604674023432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298276040563618513076) (lf 7305676339897124077576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 819734301314039824) (lf 1099005860212703320) (lf 1187857)) (node (lf 33538661834789) (lf 7379517380278345973806) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 122607492284452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249050869) (lf 6936804511016068513804) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429659287) (lf 100065759592502) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 860290894866645042) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 8560181044298291658772) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 783712102170083356) (lf 270351) (lf 270351)) (node (lf 11806492703664705601592) (lf 1117002666804641864) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 122608834773062) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 9002812839971183280166) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 846767995316830246) (lf 286725)) (node (lf 1319067) (lf 7379508363183486566428) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 1117005965339246668) (lf 581699) (lf 581699)) (node (lf 16913350884) (lf 1098987173548294214) (lf 16913350884) (lf 16913350884))) (node (node (lf 13490004103) (lf 3187075) (lf 7305793459875714990136) (lf 13490004103)) (node (lf 1400875) (lf 98961147199532) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 1098983321566609416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130803) (lf 7231925392399170682888) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 1116971880478670864) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 1116988373153087534) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 122608700391460) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 828739303424589836) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 102264782553146) (lf 14429905047) (lf 14429905047)) (node (lf 1116994424628740248) (lf 1116992771199991862) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925349) (lf 1004411580500721714) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1098959680724238356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 9002839863767970807850) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 900805692213428252) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 981897975981359182) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 1098993770618060882) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 10201071651) (lf 101161244491832) (lf 13624254603)) (node (lf 24741897609229) (lf 1008908577555300396) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 891817738975625228) (lf 13893198023) (lf 13893198023)) (node (lf 66528306077753) (lf 7453367386077380771848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 981870490875019292) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460787) (lf 6863008549512073887796) (lf 134702859460787) (lf 134702859460787)) (node (lf 104575551798932480008470554) (lf 1004396186532397094) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 9002920912068589207564) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 109961364242504) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 981886980865081402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 1004410481391730744) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 882803388063301668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 909820589391822890) (lf 13221601413)) (node (lf 417827) (lf 927827290380402716) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 122606687084582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 6789032397843495747592) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017446539126980612) (lf 963880282359513160) (lf 9002920938456868274236) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 109958679560236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 860278798225293332) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410315284664) (lf 747674506507878412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243008891726479364) (lf 136349643374636) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730988573316399126) (lf 1135006070465888308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 105014501277734) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 6789167512429386874900) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 1117010365533585494) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 963883575726948416) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 1004411581171810364) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 103359999082532) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 882803389405626418) (lf 11208417415)) (node (lf 12282355879) (lf 1008892085954936860) (lf 12282355879) (lf 12282355879)) (node (lf 15638012103) (lf 860288693024784392) (lf 15638012103) (lf 15638012103)) (node (lf 16980549875) (lf 801715503818375176) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239495) (lf 702640711807500304) (lf 1044942872669552708) (lf 3154239495)) (node (lf 133603213598867) (lf 1135026961187029036) (lf 133603213598867) (lf 133603213598867)) (node (lf 14094467220) (lf 105013293318164) (lf 14094467220) (lf 14094467220)) (node (lf 16846250171) (lf 6789167508031340363788) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 963869286505037876) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 8265123228703135580212) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095537184) (lf 909820589593149482) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260681) (lf 9002839851673342902292) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638229) (lf 900805692213264412) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429913244) (lf 9150512912042392404040) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1117020816129425608) (lf 107764958068804) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 6174736420) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 8560172046994641551398) (lf 286739)) (node (lf 1826977) (lf 8264952078723155656732) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1117010363385823308) (lf 1630403) (lf 1630403)) (node (lf 16913350884) (lf 111063492919370) (lf 16913350884) (lf 16913350884))) (node (node (lf 10268844169) (lf 3539325) (lf 8560172056890246201400) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 1008905279020367916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 105012755988492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187983) (lf 981863889644388368) (lf 1187983) (lf 1187983)) (node (lf 31339638464533) (lf 8043681231726390607918) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 122609103093796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138689183988937637950) (lf 7453331359479384997900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462601) (lf 113259898847296) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 1008908577555349562) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 882796790993436708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 846770194608521258) (lf 2483101701)) (node (lf 6509830161) (lf 981870486714056732) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 981902374027870294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 202317723713640) (lf 127556167467096) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 13624369291) (lf 138548666662947) (lf 1098979471933538360) (lf 13624369291)) (node (lf 1351112876580175884) (lf 109955995140140) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13893165199) (lf 945860934504169484) (lf 13893165199) (lf 13893165199)) (node (lf 113643749955258445950943288) (lf 891787498916200456) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 1134992878205894684) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 9150404814656219037748) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331868874) (lf 1004403883113906214) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105473) (lf 1044912086343974924) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 119856968712268) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026805) (lf 109956263641152) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 1004418177973239864) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 1044932977064558628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1044928579018358826) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 85769423781916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 14965997631) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846315699) (lf 630578720528236552) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 702645114417414160) (lf 1044938474623041596) (lf 702640716170477700)) (node (lf 32439284441139) (lf 119852807847980) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 1004400583371014164) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615723) (lf 891789696731217932) (lf 8389615723) (lf 8389615723))) (node (node (lf 1243022086335799300) (lf 95667712688174) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1098983323579875366) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 6789203541226405904404) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 1135026963066355802) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 1008926169741606976) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 122608163684412) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 891820483057057828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3506545) (lf 9002902918560800620594) (lf 1122313)) (node (lf 8486322024707295297670) (lf 810743593928343596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 1004410478170505224) (lf 15638012041) (lf 15638012041)) (node (lf 139104933028021) (lf 891787497707962376) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956871) (lf 79172353753104) (lf 1098987168514900038) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 136347495825452) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16376168596) (lf 1098983322371915796) (lf 16376168596) (lf 16376168596)) (node (lf 14020102025499227619388) (lf 765688908641288204) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6641530511650192507012) (lf 1116991673835913268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937331252) (lf 9150593965840568942644) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 843877) (lf 122606955724842) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 846758099712180244) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 981870486713892892) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 8265123239698251857992) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 1098986074036666436) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 1099005860212703268) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 6936804527508742930474) (lf 1204357)) (node (lf 1826971) (lf 819740899189112860) (lf 1826971) (lf 1826971)) (node (lf 11953940561512800755778) (lf 1135026961187029068) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584211047) (lf 1044957722653294666) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 8560181064089500958776) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 837769590141796396) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 860280996711710732) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 810733705034629148) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 1008901980485681198) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769417) (lf 14965997604) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105567) (lf 9002857861673805905932) (lf 2105567) (lf 2105567))) (node (node (lf 6789122479188201341064) (lf 10201464896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 900822185156345914) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 1044940128856637490) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 828755793682972708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 7453367404769078444074) (lf 4630618117)) (node (lf 15100813469) (lf 1134992876326354972) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986823) (lf 9150593984532266614870) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990771) (lf 127556167467100) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 98960543219756) (lf 882808886963765308) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 123151745286188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101190289) (lf 105012756447244) (lf 15101190289) (lf 15101190289)) (node (lf 136905775554745) (lf 1044909887320686600) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 102264782405676) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 837768494254080052) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 1004410480183771174) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067521) (lf 828743699055018004) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 138548666662988) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 1117002666804314176) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 122607895281720) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 891813885987192868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 7231952437086679138354) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 8043744272225569259548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 1004379691844468744) (lf 57730333745221) (lf 57730333745221)) (node (lf 13724936103172250681444) (lf 6567707497755597504520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771370446980) (lf 83572547911696) (lf 8560181070686570725444) (lf 85771370446980)) (node (lf 92484965266054652776169490) (lf 138546787221548) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16309248211) (lf 1004410478975811604) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 1044912086343516172) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 1008901984243941422) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 1008905279020564532) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 860288695306485802) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 9002812830075578630164) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 136349643374704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714830349899919687708) (lf 136347495825472) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13282160193960349040712) (lf 1044957721713770556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 1044942872669356068) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 1098976173398622258) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 900815587817930796) (lf 12416508041) (lf 12416508041)) (node (lf 43435877294091) (lf 1004413776705437704) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104664461493) (lf 6789167505832317108232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 7379508356586416799760) (lf 1044946171204436042) (lf 11745222791)) (node (lf 31339638579237) (lf 8043591159733843034158) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 105014769303588) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025498824769596) (lf 7231925394598193938444) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10268893331) (lf 100065759297590) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 1008906378532094006) (lf 101717107974297) (lf 101717107974297)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 7305793440084505690132) (lf 3375377) (lf 3375377))) (node (node (lf 846764701413179532) (lf 1134992876326191132) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564855) (lf 1008916275210747976) (lf 1564855) (lf 1564855)) (node (lf 2056427) (lf 945864786217418822) (lf 2056427) (lf 2056427)) (node (lf 3178821) (lf 7453250308979743342630) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 7748461266753439596586) (lf 1335431)) (node (lf 1564815) (lf 7600896313666168111132) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 136347495825484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 115461539463250) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 95667712540707) (lf 8560199078488010473528) (lf 5033517067)) (node (lf 1053937981793255562) (lf 102258876825644) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 1004403881369075724) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440295513) (lf 7305757404690416893960) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187977) (lf 900805697582202908) (lf 1187977) (lf 1187977)) (node (lf 103916265447603) (lf 981880383795314734) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398278219) (lf 127558314950692) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 9002893890470824935436) (lf 2056415) (lf 2056415))) (node (node (lf 828750302635278472) (lf 927851484602286152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816351084699) (lf 1008908577555447866) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1098976173398679602) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 93464662720548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3244381) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 1008894837687255184) (lf 8265042150715703230492) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489772093634) (lf 1117015860944175200) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7718199347) (lf 1099005867393450088) (lf 7718199347) (lf 7718199347))) (node (node (lf 42334217707533) (lf 1116991671687872547) (lf 8560181066288524214332) (lf 42334217707533)) (node (lf 11745452175) (lf 109956263641132) (lf 11745452175) (lf 11745452175)) (node (lf 15034073232) (lf 1098983321835044876) (lf 15034073232) (lf 15034073232)) (node (lf 136905641238713) (lf 6789068428839538032652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 117657945423916) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 98961147297844) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 945860936248999974) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969249) (lf 81369766330388) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 1135020365996589134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 123151745384512) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 1099000916973879352) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 1044936275599491108) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 7453331380370105925682) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 8265123215508996046876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098123534404) (lf 860278797419986952) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13724936101522781798452) (lf 7305577260705321746440) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973575) (lf 1116976280136253456) (lf 9002920942854914785348) (lf 1140973575)) (node (lf 102816619602099) (lf 117655261069356) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 945860935041040404) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 6936723446222775697420) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345173) (lf 98966247571508) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 9298086853637220974644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 891817740988891178) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7453313349478921994260) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 810733698323677212) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 1008916274136842312) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257865) (lf 1004413780731969604) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 1098987168514752548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 846777890921480248) (lf 84122371432583)) (node (lf 1908921) (lf 819754091852234796) (lf 1908921) (lf 1908921)) (node (lf 99740291233316286277107722) (lf 105012488011784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834773) (lf 7379535394676855488558) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 105015708942372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249050813) (lf 7231952416195958210572) (lf 17249050813) (lf 17249050813))) (node (node (lf 12282159251) (lf 1116992773347541046) (lf 12282159251) (lf 12282159251)) (node (lf 12416622745) (lf 8265105215404137693238) (lf 12416622745) (lf 12416622745)) (node (lf 876579) (lf 1004406082942500914) (lf 876579) (lf 876579)) (node (lf 3178773) (lf 9002902902068126203924) (lf 3178773) (lf 3178773))) (node (node (lf 516129) (lf 7600842270470639566876) (lf 516129) (lf 516129)) (node (lf 96718788228421268288241696) (lf 1135017065582559304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 108864469696582) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 6936804525309719674918) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p31749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41fc0f5832500e205f48ae4253a14e1d64129914d892e12448a64783a2a616c484587590f06029c84d91618922429a8a9c5b1211610147dd82410eb2166c011915b0fee1d3c42982531e0a029c052909b204217cc2c185b922a5094e2cd85af21561d642d8908b0046456c3ff875d0f4a3eec1209159004216342c491612042441c12a82ab05e60c1483f825320b145863ff875d0f4a3eec2d89131211545760c88222a2b7101420b515384e640023acc5af2156454c7dd915b0eb245528adc58d0b160c6c1828f6120b2010409a80268eb345743ac803f0f073c1424b90a68eb345843d187590f063eec01e91530b1a162c013812322b6052c7b0515b82461e943ae87ff0f3a1d3c41284050b5e42ac2cd8135026e4164851863b099a1074278915aa2c33eec01e82410b3609528abc03f22ad45767dd803d080a09042d790ab0b3645740208f610636448c3ff875d0f4a09528aecfbb007a09048a985af2156166c2c6858b004e107c3ff875d0f4a095418d830522ba3d828afc241062e0a9412b515d826a416220fc405083d456e2c58585089211342229092a2a7454c8acc5b11f7600f48455157822a034a8a9d1530b62422c8ab8fba822307a408880cea2af017c800824300ba016c00e80130b5e42ac2cd858d0b1236c46d9825505e60c6c18b83051ec241fc82c82ef072a0e5c8108223226206440f380711e09454e030909322a645562d8908aa2a71e943ae87ff080e166c226841c8047112401151518ffe1d748a7c7a5220d453684d80a71e09452e24e84a7212616dc02a8430a2931d6443b865ea28f1a5c0c3835e84a70e5417740238046426c05880a720423c14129912b854e3eea129c0232136451c3ff875d0f4a166c1294023804615fe2d490a8804744ac8a487ff0eba1e943fb874f102210142cd85850132008c00d80151b6236cc226845b21263a5c2218445093a03d423e857f0be6408405685af1f7642ac08f809702fa0954111831b03223d82895cdb11b6600dc01d80311e0a3d8474b80a322554526202859b083d451e202859b014e3c1401b841ea27b204444387f684a7029c78280370162408412282531f7544e640888870f3944c601b8245054e169c129512b803600540508115012e449e0c8818b0445448e2d1803b083d3e3e32786e905dd3cee2d2831b04ad3b3e34b81870a193af60a688758f46216e43187828f2b081441d888d0f291f8e35a86bb0e591f6602384248f8f1b7429847b3814a033a1ebc41107ad1ebe3ab819302dd1d5e0048223031a05ba1ebc6050162122a149c6e7074904c605282bd053d01c60b780210012045c0674009826604c4111400781b603f4071807101c23b3c75e8007005e1034016802901b2034c05385b1084a002466284610c22182c2fa84b1097e1d1c11b856c8013103421280d3014e036427181eb08c2184430585f70bea1c0c38b8747096212fa003cebd006200bc0168029000e00140018d071a0a3cec06c80d30c22077c0f281eb014a029c37582231f863e647e885f300123f5c43a860b0bee17d43ec86fd0e5a3e3c1ac880904e23e9c7da82f50716448c89582930ea61ebc3d9885b0e9e1d5c3f187c707ae0b7416b857306d617627c7c031005e341489847d9806200bc7cc8fc30c221bac7ec913d0b3a1f6243ac031005e166c2d78fd9224e3e3c3ecc7d904e23ed23ecc6a7061a001c0018661227221d43a787530f5e1f64149828f07620dca893c031005e449c3528fd280131844018802f1a0a341c2d4860b0b1e17dc2fa91470dfa1cb435a85e704ea119c7c780091f9d451e2d48275227b184430585f70bea1c0c38c9131858e0b2a893c5b9227a17643d4d1310f513af6018802f005600b40148ebd224d443e2af8627096120261268329221d00260048007000216ec13184310f5a210c40451458e1e18cc4489143912621928a0c887102144fe3a78802a27b001c00085b904c544c64438858a25f221c3d74ecf9d9e070407e912e9d9f44c403880e3006200bc015802d00523af600480011d7a3b3420685b1084a11842718ecf1da63b642db84310d4a167440485d90eba217a89dc17d044544e642c8873226520ae3ac882aa26f16dc21851358ea6216a899c5d90aee195a896c5ad22591f263ac87c8900b1d4c4025131838203f4893912f80520362893c031005e00ac01491271d9a44b476b47ab91121eaa896c40d08d610923d8c7ab11121ec2895c7c50f62001c002800305ba15f414951299e763ed41958fc2a24f3b342d68ed6a24b221c3d451238aee15d4003800500060b7414991218f8e21f43d9511f820e212c3bcc86d0ef144760c08185004d184630885870c19446e0c1817f004d44660bc8177004d445e36e81b30a614456070810488030fb42005113864204d41765111a222444c1b48972a2272664888c36d06ce25fa887c1350c8e0bb284ec209042207ca844d089211a124c84e5089892a125c844510d8416084c0f9510ba15e0c5c7de4eaf889a116c22b8eaea20f0904129510584921644172826ea207441488391029deb3bd476583051e2d441e8838fcd05ee4192884c6ad13694416882830d05ea0c247d8510785f60c447d25103a20644168828301062e3e8a882cfc105fa416a881cfb320aa0c14842510180c6019c1114419880a106287fc23107fd) (ReplayFast.packedGroup 6 0x226c3874891912a1c3a42bc8990e1d215644b870e90a72244387458390aa160a3cdc8530b051e6642b8582840b1e6410247978f2e08123c9c79b04091d7e3c9820480231d7c008475b8eb600423aac75500211d463a880108e9b1d34008439187de0e421c9c3ef072514a62a9852889f7155427d44ff8aaa13fa27ec55509f912962ab84a488ff102423f44cf8816133a2b3c5510acd0afe12582bea39b156c8e651bd87ea46f23e3c55b0f8d46d62ac91b4a33315748cc51af87ea46ba8efc22f23013d863a18f60a32b17cc8ca516f882245ba8bbc65122ed454e2089152a247101489151dd846e1e0a7c7c24d1f1d200e1f78802a2bb10448ae474f880e1d3a3aec40d0eb91f6620687d889af156c26b429387ea0a4a163c3f9058d12c62af84b08537092c14d429f84960a7a14ec24b0539109620684248a5f156c297448f8822123a244c4110911121e2088486a2270934889435d87ee0d721b0c3f706c10d8e1fb836287570fd41d543a587ea0e921d1c3f5074509be124826e8543092c15042e9849a0ba2176c24d05d9136e20984da888b103c222450f8aba143a286c55d0a190d6e1fb835a86bf0fdc1af42f1849a0bc2175c24d05d50bbe12682ee8547092c1514447881e111a221c40f088510fe207843e8883103c220448b8822122a246c411091914262ae85088a17157428545358ab614d2298c55b0a6114ce2ad8532a393103c8e451a184964682767c55d1d9d07de12681f6a28f0fdc8a351db808e44b28ecc03b0839475e2c8867c905f213c41747d391021f4a8e9d1d30cb9475632e841d23a71ffc43c51d1825228d215fc2bf01520a7a8e7c78510f147360dd87c6a397017c0358470a39301ac2e68446a38f093436f86d905e103de07b80f3004d1076202841ca38b1b74381443982fa10e28e1c1bb01da088a8e0c22b10a2075c3c8c7f50f2146de11891b6a37f08e40cb51bd8dbe0e922b5c5510ad546ee1fb817b06b546c6424887f910221fa8c6c2bd053928d6202803b0296463420e4a25a36228d451283b113e910e62ae86930872143a8dcc471094e111a8dbc5510e86159c8498400a36346c455d83b3155515b62ac823b0e8e15b21d3c3f5074d46d611d856c8f6b1f9c3da45cba36608cc10881f08b8f172c2e3872c85b7091c16d51b38466065a8d8c3bd078e2e4a8d7c6df074d2e8e5e18a5107662e8a8d6c5b700aa46ae2ec80792353217c3b4c8430ed1450e11c819e8f7b450c3de51a781c20ae21d4c3f5075146961fa86df0751468e0d881f2a343181405882a0a33f167c2ec46258c4a18842cc451b89e6146a876c24501360a4255fc471095a111a484c909147202ec55f50d5a1da438c22a90d4a1db116c22790eca33b116c2cf841c92b744444b7895b06d6257a8cdc71b0e221b2a8ccc17d0a19465e103821103314656122809f05211ffe42187fea327081c108819ea32321d40a5478590861e128c7c5af0e0219f28c6c8010f0f1f9c3c3518b8e7e462630d884b10da21ac31851878c360fcc07082b6a30b222c4468866a3071cdc1ff51818aa21cfc2b4517f881e157c2ae8446a2fb1ae4360872ca2f70b1c05580fb091545e604f828e8f87221c3e141a18b32198c303419d833a08240d051778282136a1a1c3f1068545d603887f89ec30fb47b051738062106a8b8c40f00ca03ec223516f814e12228b6c55d223a009c0d68222a2d71fa48b4c8930f791e2e423888d0f15459e0be819ea2cb1cfc2a88619094a18cc8a1881aa2c71b6c36c859881b314ec56740d581aa005406c515d814e122a8acc2010205455630d8632a2a7029c24644d78dc2135c298514d8b52452e2fc860aa25715441188f610ad2424e3f8884d909e21327b0c231080520460228009004d200e36b81ab07211e0e2ac856c8ec7156c1fa86e90e591d7602484248eb3176c36141f78ca2050417641f583ea081c0fb47538b4209523a7c5bb00b210ca366d1070c1b01dc2bfc79f00e322243b140238afe173c01182850b6201c2129c11b01a501c60118e971f76090412985af2156166c2c6858921161834038825505e60c6c18b83051ec241fc82c813505de0bb41ca8187204244c4782804503d605bc0cf823901b101c60118e972116116c1298071213610242cd874e8c1b008c74b908b08b6094c038909b0812166c2c585850d9a01ac22384ad0c1a1d3e3d2875d0ffe1072306c0231d2e3eec12082530b5e42ac2cd858d0b12161c6d88db304aa0bcc18d8317060a18347b0907f20b21bec37f813505da0d5c39646cd80463a5c845845b04a601c484d84090b36424c02a87590e9e1b3407e80770ec61d4c3fc841c8eb31fdc20e46cd80463a5c84980550b9e11c4845845b04a601c484d8409100644dc364c49d0979160626284e4882f1b3438986c884a700bc7dd407180e2162c2c38253080e424c253848a84a7455403880231d2e116c12987f70e9e200c2c585872296122a129c59b083901c60118e970b36029c782802b0b62422c202845b083a008c74b80a71e0a00ac05890212256166c3ff875d0f4a441c7dd4023a2aa16bc85587830c76416431c90a30b0215f43ac8099004200542cd858b0b1236c46d98415214e453401184170fee1ffc3a7875d10221e941298f05014e028c05080a52136408423f851d22b2136c7dd84ef22be)) (q (ReplayFast.packedGroup 6 0x2d6c59784a509462d94213847308ea05f45b4850f03661c6c29948c1819a45b23eecb6f11822d6c5b88b6f0e7e03749108a13046a046c4618569109621ac3ee8630918b06b40d780269187001c29b917a918308c45a240dda43e037445fc237103b48d4308435586aa0bb240bc7790f2d185641d881c898f06c48d240dd91f62dbc90f800716e22a4c1658b5b097e130c31380fb118203742a1853716e62da40d986dd0a66029c069804503e208cc4b740dd8892127405f873f045e230c45f91df223e2124423884b105a205c3bc886b0932126c08186310c5e11cc018859f0406037438686150c2e12c4213843516ca13fc20e87f722821e6c26384809183157c5ad8a9316e2487c00388c5118249442a1853703ea2dcc5b4816902ae06cc88b86dd09be14cc8a68485094e009c0438470a4a323ec39f921f000e447c037896f0466057c8cb81eca49f06b40ab81f0a49b109c252524b9036492643286309673468c59c52478d1e1cb2922c4752487187425152418dc60e9c325c64b0e5948fe30e82b6a47b176491dd1350f3d48e631d879aa46f1fc4426856aa4631b9c1d4517ba2f607ca90fd2312466487c5b952358e8e1e0a919c6eb0c2148261e59208a46323ec5098b5b044e2dbc910c545168a48848c6522f8a8e1cd42b45221878e2a4a909c5fb053944ee2ae913aa3f71cdc8f5c4010de621dc3f54b518dba481a0adc15b02a2009a57dc82d09f9001e5b88b450e82001c47d91fb245e08dc1d68afb0c6221bc43888210fe647e41fe81fd06ca25bc047916716ca2cbe25c84b716a247ac5ae4afb96e2001c47d87dd8c360b2457d400796b62dc48fd83ad118622fc91883dd168a2ce45498741045a02fc8fc922124261fc43f487eb0fde2bec06d820101be0374071877b0fba1edc4358b5d020e0ab415786310c5e189c00382870ea61c2c163879d0722099c3a682d5165d48c65ad91fb245e08dc2ac8b71075a2dcc3998b45045a47e43f687f10fd61fbc416877b10ee21ac318862f0e1a1c2c30c861b0de61bbc5ae8afb0a7a194c07d83f916d206cc111896f02e247fc0af817d016a13a45b284b3020e13145a8845509fd48be5b891fb075a2dbc39f922f07ba2d1411891f9231a1fbc4358b5b0a6e18c45b486130c32186c36e81b30a662d7457d91a101f60b1c139827112de057c0ce522f96e62dbc1d68b5b0a862d14916c2312319478e8f18630a4571864318522989a24662913c61b242147ee1f491fb16de487e3a3921ea3f7284c8fd8b5aa4231d04908522584aa488e3d38800a44303841448103230e45a43bb452b8dae11d4295521fa36a25ba90ec2290a8e463229ac6e90a69486e342817509f948660bd835ea42f038c25284550c6548560709213880247dc08142e78dc606d417383aaa42347f4907d1e90c611e463c8888ea41b082c10c8198a41705ec1b052098e6e1002903c1b30a6548162e68444a40706a42a086d10a55480638084eea3ff08cc0af81ee8c6b06f437485328c5f18d4383862ea3fb08a48fc51fb875a08ac2a2918d168947e63a08400a3ef1dec3f851f58e8610023c5c78b03b147ce28084e4a31b1d0c8c651f190d618ca8f7c1d90f1615a28f6c6dd0a6547ae30c8429094947a63f98870a3cf1d343fb51e581820aba8f1d1c30ad547862b491c3909a21ba3c6c1070ef21e328dcc82b0ff946168c286f2a35b08640cf51a790ee211a8c6d18d080146761ff918d8fe221342b45183804e05540cd517b83662da288fc22f017e447c2b4517980b601741115173a2b2076242bc20510ad1df63be8870a2bf10d4287513781c60412899c1412257194417750ff882246e20d0c5af03413cee2ce9132913711548d64899882245ea366c02f0d99225e016814a912b0fb489548938ab6470a446c0312339222e124918c87e70fcc8d3488987da460a443c40522e522062f9917890fb101c89b486d80723cea427c5a522bd1d4e1208752822300fc08847598d121d62098c24b02610b5e12382d6849f0904127440387da100a15bc3f3056d0a461228290851f0914147448188121202421c22d222915a62a88568885f101c2174433880e10ca1a2c3f106890996121826484c3090c13042638486098a12fc24304bd0ae61f982b888fb102423e434787e20d1a15dc3f305750956120825484a30904128428d848a0a3212bc24104ad0b7612382dc85b3091c16c483d87da43fa1ffc3ed07fd0ff61f683fc87f70fb41fd441b880a106a3fac03b0831133620584cc8863101c21844cb8816132a293c5530a4d14ae2a9852a8947155c25147938fea1e4a3f9c7f50fe51f5e3fa87d68f831fd43e0477d8fea1df2102c84f04091e3e427878e9033213c40c4821909e2082407c84f10791dee427877a8fcf213c40740118fce00423d3c7e70f4d1dd63f387748ed71f9c3b547cd8fce1f323adc8430eb520de42188368ee7210c3b9486b90da21aa40fc86d103d1ee643687b88f9f22043e7482d910220b2406c881101921de446888a9077223441d4817911a205a3efc88d0fbd1ede44687b690a7224c429475f91261d7a41cc8931071206e449881a8fbb224c3ee486390c621da420c863108120d643188348fcb218c3f247db90c61f6a41fc87d107d1dbe43e876e90672224419479b910e1e6a3a6c8870e99209644388248e1f) (ReplayFast.packedGroup 6 0xfe4694c5cd00d609ba692cd251a5238cc3538e2e9a531ab43548e3c9a4b36c46dc86a51b7933ce01c830f2599331e1fb83f9090e12242c7801b04dd324e2fc915298bf351c69a8d25198e317c6a585ad08d61d7262fccf30b42317c3d188631a8e34d46928cc71a5a0bcc2718d4f1a8634a49784c5f99e6317c64980351a4a331c6a38d35009234b4179912d0ea6352a62fc11b1a4a331c6a38d3509c6353c6948cf323b6352c2d08d431a5a0bcc352865d10f61e9c02492f5005e317c236816502d6025c00d80d0a5eb33cc2d092f49a8f351c97d849719264bf61fc811b05954bee679803d0b4e34b41799225083d1f763d3825483af1f740eb52f9894e0f5a971c0dd04ad34fe03084449a63027c2f9847e9a4b351c67980391a5a0bcc6928d4f0b4a09546928d4f1a5233cc2d28d3f007234b417987a50f461e1443192e29a4b34fc67980391a5a0bcc8c88cf31a5a0bcc9538d251a624bde3808610a5eb34b41798254a5e7010c2368424a5c7053432f86eb25c54bc6352865ca5cb070497252ef823e025a971c1c107ea07441f28d309a5318ec9718d289a7f04ac0948d3f1a524bb61fa83f725d7050432882f0a5d317e430352e780861092972c6eb07c94b8e1fa83f70c6e18e417881411a7d45268a487a2a5c3093c3d080c68007000c002829122420b72692ccf3054a349296fc3f905954b4e1fa83f925a5349669292bd87ea0fe490947cb8c7604a496f82db257a1f2a96fc36b0296473c32e52dd83d60f8296dc64705d54b0604d80c89a5b34b467947a18ede1e82696d2c11a5234b41828d4f05fa34c4957c3f5256134b6696827f255d4b5e22c841ca55f352c2d092af1a6a00f43a987a50ffe107422b8d42a55f352c96b8cc7255e00e496652d987ea0f8a96bcd4b0e321c9c2718d4f1a861b0c96ac6a5000d4b4e052829aa59b052c43a8752a56f1a6c1c34d3988aa16dc02a84329a5b34e495b8d35259a34b400352d180724afa967c87504a934b6696821b041a350c0cd86a909c6353a966c21b0e320834393819b09c61b1a95bc5a7007a09543d28785256e4b3466352cb889a16dc8cf52b79a724b0469485a7007a09543ce88250f4a1ffc95b52c78b52179a961c5c108894ade69687190e4e350c95b8d4f0d8e1aa400352b79a864adc00384e1083a34fc28a863f025e133295bc21b041a067c38c872705021b2a69ccd2d04360fdc393895b25864adc96385e50bba25846a192cb1a6a169c22c844b04aa317c69c87a500c211143c2850d259a138466352cda55e052a965c3f712b61c8438c820d042a19b426e8d470f0614c4964c96b12d214e44b852c787ee34b44ad92c58e321c9c36552b7807a00e495b52c387ee34b44ad87190e4e1b1a960c3f507ee0bac17492210c8e048c6638d4f063600e42d292bfa322095295ec78502954aee12b865d2573218c3d152b79a6a138c66352b5808644b2959c63b0cb94ac638083e2a55f0fd41fb812302520ba469452ad870605940cd52ab878a2222954c03d22a2456a325c64f0c954a9e01c824ea54b199c33a862496e3173c5b88470a54703ac921522f82fa06628c1c5390da21cd4115922f07a2460a950c457233d4a7e01785a506224a7603c929b8afe095294cc053006201e48ba8418a52f1d1433686c6a52b1d24363529381da03bc01351f78e9247720ecd1f70805069605c81a503b14a4634a8362a51f1cd429c8568a51b1d243c1528b845e15aa1a2c68502ea0d123efc7df11214a0e2d3841c8c5721fc43586b30e1a18aa408d11b004e0b841af478b814a092c40845678f16159a93fd26309753b0e4e989a50a2a270a441d27f250520be28b892c89f707440e98ec283f71a0493e8883109a20bc2b581fb09f54a269438ae70a7627da943c5390a8e27ba942c539125d4a0e4d092818a2626a293fc5170a22271a93ec6810d6149ee0d681ec827704fc09d822294cb150c2a2853714c949e693c85430a8e248293cc9b70a8a24ba93bc1b107b207b293ac1b10751276e4ed853913990d568828354a4e7099c1634afb95f61fb28b6c17522d949c60f38008a4df0bcc9109102a3eb08c414483b10dae06ac8fa839387261f7c3f5526d814a49ae2fd829e898f0f742635269846247d2933c1b1235d23fe1b388fea4cb084c15f83a8a493214c9245173844e1dec3c79172a4c71114258526182ea1a1410287d50685497e0aa8163004d205e40b8102a4bb1344286478d8f1a0752929d253036e0ba292dc5af0cf949660298264a4af08641b1525383ee494c17552558da21bca7c7c2ef1f1e194429852538c9e14c2928c041012d492e40f884aa48306b40ab81ee90070b3c4015221826a0ba290fc1870a1d469e0be850ea307469c378517b89b613b28b6c6850685447e88f819f033a058c88c511f8106022c88c918296e700740b74b7180de04123c8c79103b12dbe02280ce96d305f48af4583a26a160a5b2c4d11d9d2d761fa924096b713142734b458b92111259cc17b03352cbe2708530952721ac3174a139076211a47dc401118707643eec78f0fe10376911841c800f03745b887dd096e2d7430c8b450e82001c92588c2800f037408d8b71168a1d043ee84b716ba186411e8007152618c443887f323f20f1c1d88b391425230e5a2896f0452284c0fe8b7101ba1f7425b8b5d0c32))) (q (q (ReplayFast.packedGroup 6 0x201e01687e18ed601e23ebc02d00aa01e43b0913f104a1f5c71184f3025610cc2bb84cc8faf16dc43e8433093a13cc6638e1f1c160d1423a851313951f2e02a87271a5a086c28783f719d6338c66f85b709e610cc40587a7138e1ab4668838705e6207c66144ff80aa11241fa871907ee1c9c34d86c30ce6199426e82eb09fe33ac6718cdf199a16dc279812f0c7e1e5e21984cd1056201a27fc449005a13fc7178d911a2a16dc18186698b4248f43a944ff805a015403c8767106a146c7118d8d19b634420bacc5f1a5a1c641068e0318e233646fd802d02ea1e0c334866509fd19a66968dff1a6a00b41fb83450d5a36a41c3866909ff37cc6844345939a14dc4e9417598be34b46fd8cd9005a380c393821b0a1e1c641fb86c31c0e167435289c712fe2664342817509d2131497684ff1b0a20c418387d70f960d12384ccc9084a09cc2aa84491a5a1c8438c820d042a1c9c27184df0d8614c43c187970e12380c6fd8e071bfe37dc2ce86a50c721f84696887b0f4e34241fa83f7005e1d4c18282f324423612384c20d0e321e0c10a87210a621c9c36183f70e1238bc7198e2b1c3616dc2ce8639114234941c382f3065634546e6802f0ea61bb48a448a18b3a176442e88630fc3195c2a1853d18751c2610687190f06085439085310e4e1b0c696821b0a1e1f8471b8e2309e61c2438c87270d860fdc6928d1d070e00bc19088a08fc3015438c87270d8634b410d850f07ee16dc3f08e2709e610cc40587a7138e34941c382f31a42207e01787528fc316dc2ce86a50bb2216489f887d086612742798cc71c1611d44e64797841a1c643c182150e4214c439386c30436143c6388c830f2e31ea2aac7271a5a086c28783f50e3208341fb819909c6137c0b286c3244215543f08c83103e31ea3f0c7190e4e1b0c2248055114638bc7198d911a2a0c1401787e091470fd41fb88a1005e34746908d1119f61a942798007174a0b3c5c048a180aa01e4038879f113e38f468e8d970b4a0c1412a489f80aa01e43b0913f0b6e0aec21984f31c4d155638c87270d86227c6fd40b998be332421280b908da138c13a84df043608342aa8271033d207e6438c65103e316a44fce031a123614703881f8d4a0c1400347e18ea615fe2bf80788aab155471584952296383a3cbcc8718fe31e435284f30e1330dc29b8c308aab1c6439386c3041a1e0c10a87210a6234b410d850f07ea0fdc1388d25138e15544ad89991312274c4e6816b0a6e24b41d9922c8aab36a42798dac8173317c664842504ea112462f8d2d0172338c6758cd908da31640158346872315fc883434780aa16dc03c8761227e10cc2798cdf09ba33bc15dc59d0d4a226a05ccc5f04e61c9c62f8d2d0436143c05c8c71038702d46c48c8318f6083410d81990e32085439381c318f213740f78c870d86235a0e1c20d042a13cc0f789248173083410d819900661c9c62f8d2d0a1e11241fa83f71a8e229402a80790ec21d9c897913f10b6228c05c8123024e04940e1814f05e60ba467d41c387d6071c0e680c10386227c15d887d1a390aee2ab80eb0c3a15543cb87bf0faa1f8440f82bb068e490c38483912329227e1fb89348aab155c075820483870fe449840b9a27e101c01983eb07ee0fe40a3814b038e070c05c874d0af6227c45688a1114e10c4075855506ce4982451c03300f21d9c42d8129114602e40a348a59a5a3422451c129048e0fd41fb80790ec21d9c3a6885b11462294167814a91af1a9449648d591aa0dac46b4d47889234b41fb83f91a8e09bc026801b003a353c2d0803307ea0fdc1fc807919b601c43cf8753220e0bcc15382e90536354a6a7c03308920fd41fb8e031c5e353c03c856f00e21e7c12a82f306060ba46cb4d47889216d46a38e031c5e353e02a8407006601e43b0913f086613cc71192ed09ba353c6cb4d478b22163c019844907ea0fe42d08df3080e01546a392cd0f4a1d4c8838303054e0a746a952cd80aa00cc3b48078a2a704a46c84d47848200cc1fa83f705d60bc417981231a8e1d4a6f9c3f507ee336c6c282eb05e20bcc09192cc99b704a418192cc999334b41fa83f707f2004c00a8017005201240218047084609bc2c785910b6a170c15182f1194e33247018d5f19b234246c285a1054e04a418191070f4a1e140a681cf1bfd33261fa83f90546336c6758c59198633242d0845500aa0a9c883879d0f4a44fc3b4843100ee127407e84bc99b70fd41fb82f107f20a8c66d8c5b18c6319415381290606093c3d28785029a36260e78c7e9a9718ec9784cdb880e0fd41fb82f107f20a8c02a8d89091a336c24a809d1a32352c22a8e369a97090402a840707ea0fdc1788d4b227e1d34219812b025213c426d8d8c9b13086c38c820d0e4e34d40cc86c31be6353c68e8d151b1234826f9c7190e4e1b0c6cb8d911b3a362622e86a51351353e12083030252351c3a982550b4a38f26a3c79d0f4a1d343c280b90299329e1fa83f9054632ec6458ca7193231546478d4708aa0c0c02a848b0ea612743ce913f10f9352e3b0879d00ee02fc9539107060616846cb4cdb99b637cc6b28c751a1a36242038245054e026c02a83030252350c9534d479976322c6538c99195631546478c97080e091c181812900aa027c3a98d438eb61e9269ac721042a13742984d2d87ee) (ReplayFast.packedGroup 6 0x11546368ca780be09bc63ac5850b1e182a4c3c33b17020cd2452c98718bd1f2e62f80b91a5a229462f80b910c21f2c13c897f017237bc5d2c6790c2121f6017887c97030fd41fb8953826a0bc2430c7cb1a0a218468e48ad8dda197a451c5f922b921866968d09089a0fdc1fc886118b6017c13b826f19fe16142c788ad10b2217c89f87ff083a456c0008037191e228c68684911a3122b696586a71a4219e4303486180aa1134202888d10021dac01880788f9709e438c87270f96218445689530d96341410d820d04ee2e940cc49538f9609e46828d2d1a123474226895304ee11c44b049538f9609e443092c5115b09e40038d2d1a12341468e844d115a33ec8e88cc3174a33fc3568d1490c334746908b81000e1a9468a47cb84f234b438c87270f9621847018dd91c0e101401e89530d8a09dc6538c7092a734b400386a51bf521864308953007a09543d287ff083a112c7174b818e321c9c13886c49313015403c48618e321c9c6f58def131231b413b8da50d8a1a9c00347cb84f234b45c087cb007209e4696840518ea380c4308ca784aa1e943ff888c90c334b44304c7598ea11342278cc698eb00e446b48a780724a723e5c2791a5a31d4653806f114e113c3e58cc919d5333695e8d729993086c393850f08e238bc5a684f309c2388a453c06f0ca6229c13c8d2d1c06116c95e8d5f1a5a33249578dc499930fd41c584711665329e6968cc7194e2182663c2731905329e4a98c759a5a2e066ec8deb10fa2626017845500aa4a72413c5930cf909e61fa82f3115a09e46828d8113120bf46f792b11b8109e617988ad1a5a209c68e8d0919f611345c08cff04ee316c0188278974b34546968d0904ee316c02a80311a3a11342db8ca70fee138489f8d1109e610ca5c0c2f307ea0bec17a8d2125623402413c2f31702229c17e82f7174a31d496c8826994f34b420e845921a9209e01e8d2d104d31d601e8d2d0e02209e6ea8dc51b46113420e882704ee31a25d2c03d1a5a381c71e8dbd089a09dc643827980aa09e420e48a7915a34b46ce88a71b2e31d401e8ba5220d31d61fa92bd1aa60a949588d7c974b113406e4b8185e622b4182831104e235e24c4cd05060a36024c3c6a704e236924bfc03d11ad254e01e844d11af037412a48ad87ea0fdc1fc82eb05d2164400e826e91570fd41fb8def25b63602453c3f507ee361496d8e06914b22946ec845510f92296696844d08b62182151c0a50545228e2c785b522ba1274218489f8136031a43ec27318d921861398c70906303748834827805e115402a83f910021dac03b880781fa0b2a3e5c02f08aa0154203870984f222322c1c3f507f20aee30280b1054509e63f08800838700bc1828752817316c405c41758b06176205ccc5f1a5a086c39382790a1e1c2405c875d0fb210940218c7118b2070c62a40b98e12317c05c809502e902e662f8709057609e405c87ca900b10bc4d647cb88da09c464187190e4e1b2c8848c668e1309d462f42bb84f20aec62f46658026109228dc5f308f90aee1398c7a84f302e462f871907ee1c9c03782790a3611ac0ba82bb04e21b2c6d88555931a25dc1b589b4857701bc28d846b02ea1c6410687270576138c3618783085d0aee037851b08d605d42248d2d068e0aec97685550cca1c643938e031a1237cc32386c31c0e1a944da4665a5da0fd41fb805509e601e47118d1100e2227c3cf86470ea60bcc175455599be13cc66c42bb85760d1e017802d19850aee696851b08d601bc0ba855509e6112415d834719d50aee02a840707ea0fdc1fc898d130e254c4bb88ab00f201c43cf82bb1a3a365c1818129049e1d441448099053635ca15dc2bb0cca348426e8d108ccb0fdc2d0875311360bcc1b682cf0d360e1c6bc45559c0633646848d85005a336a28dc06f1a5a0fd41fb83f90eba1f642128013002a005c014826f0b1e16442e182a305e2329c28d85551c0633646848cdb1b091556106806f04360664229899c8a3738bc6fd8d1519c635b46c8840700aa09042d0809b060604a43a684ff8f3a0952217c9b50a2626c213cc06f0172317c696821b041a1c9c287842f04f2067c4d6442f81721c9c62f8d2d0436143c03789ad02eb086c10681990aaa1d7205ccc5f1992109413980b908d615543938d2d0436143c22483f507ee1c240ba84ff18b2320c63d85b70a36321c26e8d3518f213cc095842f0d3619cc33282eb18ca316c31f85a1099a176489a8826885f316409584f318fe16dc3e58c650c7e13344138805085e12746638c750faf147c4e047cb98fe31641fa820d042a0fdc32382eb06460c9c6338c6903e21ab40e8892c8a3716dc2ce86a50bb2216442e882510c6146c63292ed18f213cc09586390999146e2ce83071a9513fe2038cc9084a09cc23587090aaa11243908719041a085402a84ff0f96146c6758c8b19c633bc2db859d0d4a176442c913f10fa10cc24e84f319be4bb4666878319ce091c31d88a10f3614cc2f4915c8a37015422483f7005a1f5c03c876700e2216c41a879f100e38f428d83871a3a0bcc2d282548a370fdc6928db90a364444711889725da04a46cb4807805a0aec44f92ed1b3a336c69047d780aa11247178e330b6e201c2ce88610bb209c469247cb88d613fc2aa84490e32083426e8d350f061f2c3eb92fd1965)) (q (ReplayFast.packedGroup 6 0x186411691f108052f2e8e1863290071dbc3aa47df8dae1f7c4014a2d8aba085c2ad8f61179614ec8ff8a2ca3e347c43f752cb8aba15644e1855f13720d944e286190e7e18cc43887f31ec2264264fccbd0b3e4cac65a92cb2662107465e86ad193e09f4400876b0aba157c62b932723922624654532798ae352c64a52cb997a4cac2cf92cb10be1ffc993915aa67f15742ad86370c7232c499ec13709b54cee2ae855b024604ac0948cb11936194426d5339882645da99bc31b04a94cd619e8386a66732a48e48c94a66300f46485327a65e4c9c65c532f8ab6157c996c5f9090d4cae2ae855f0892116c2268c5719524ca60308440a597167c2ae855f259632a48e48c950b721764224845b0882018462b53278922125c65653258e8e4772991c6e9037a0ea28f5c7370da247aa902c06b24094c861ed91aea50b249c9428928a63f0de41b04ce788ae167c6734e5787120a82688c09d092a344272ace57060a0c1c72a4e579cae0c6c733514f8ee6453a98ec5c108853af61558ebca637216c3b853198b260a8298bc4cd001610ca98ac6dd0a5d4c4e2fd860ea62317ec305530f857a49aa986c5a1220d3af618a81cd1d7a095a985c5f909154c26302848ca60f48ec88353058b72014c131530387ba0bba980c5b708aa015421852598b72496297fc5b708aa176297dc4b708854bd63d58750a5e30d2417652e98b0e161425384430036122a966c03d04ad498601a802f1c951f2609782fd05ba498412b400d8f9215cc128879d225e1f0c00647c985b2000c3e487a3049d160e64c858305fa328417992aea37346e420f45838b4e00f405c84e1195e18fc0978583193a0cfc9664c97a4c209522c1c4e1195e160c650820d0e321e0c6598cb70662169c01e82550f3a1e9441287ff2222107c20e853708b225ac0ca8c548b07169c01e8c9704ae1e743d287c30ffe160a006c2d905ae15f400682908b07138420f8caf196e18fc097849105ba0e2c2c1428383320a0c0cd51918e8615a2717c5a7007a09526eec2a31bba169c01e825325fa3264645812906064afa6eec2a304a602e46c08ca319aa38bc19f8da51bba04a418192b11bde18ec8c852b187ea0cb49584ddd9b0233541818dc11bba4b4c6ad82a5254d37766e08d8119aa04a418180391bb938be181803925d237049788e2f049d4bc60948ddca5d300e4181812925ca4bdc6f752e58b4a18ec966c25505b649863e1879ca32300e42d2919104a9490e3af87e891f708a447d51d1823603528c8c3f50f4a1e8c3c28863029a4b9432f5111825e44428aec5a7007a441a8a4d151083d444631f84ce9c7b0fd45408a830766277a64bc2a5257a325a717c2a525a6356a713c33f06e1388e2d792e89c3f0ed454148858fe622123e6c2dd0f9a1e626f9c1c107c10a8e97e8c8e84a70fd41fb82a3191e37cc690864705e2005c01082529be7382c5c08df29c17164c2c4860a9c07119c2f34dff8e421c643814df7a24a098a151c2cd0546169c2d28ca3115637bc179832706524b4c6e08cd51ab600e466882a5254e37763d28785029a07446f342a385464b7a6dec0170042034a6d4c01b01a5354e00b8c7980420342384c7a50ffe107a151c2a30e12046c64547099b7a36a415187091bba37cc05c803d01fa0c3c12a87a50ed236b43c28c7899a3048c6684c79861e00f408992ed07ea0fdc63c8c870256191c0a68d5305e137ce32992ed09d9377605c803d01fa0c3c12a87a50ed236b465d828118a936f66d4803d05464bb408d8caf191632746de8dd9197d36f618d8dbc9bb30fd41fb864706460baa6d4c2a3194633546d492de9b7b095409591909b5303f41668da9007202e412a87a50ed236b40898c6c9b5b014c0394da985e6362618d88aa85471c241fa83f7170248842c982f3064a36246f58ca31b820a8c6ad82a504a21e943b4828118da00bc96f80b900a603f40394d8d84ba0a2c3cd4d8987ee0fd491082f3007a36243eec7dd10f536261fb83f524420c941798b810c6e202497e8cbf1942197c3768cb6929b0dac4a64d858b12164c30742a387ea0fe41514d4b80a601e2384c3f507ee34b401e870910122e04910863705e60c843a987a310c64bf465f8c9d1a8f1a9c32e47099a5a352c645803d080a02e46a38c5900a6116c3844d4b9a5a00f49768d4b0ea61e943c287ff083a115c70d8d798256052a6afc017003a4bba6a9c1c11a9f005c010811b01a1352e97683f507ee0bcc175864709d9351e1fc8113059534b697e8ca29a23147c23f4d0d81fa4b7a67dc0772352175a675cca3054e356a673c6ad0bb1337e66f80310056328a66fcc6d006e31522c1cc970b0632aa1a3c039068e316262fc2552446106a05ccc5f04ea02e266cc03d0062316a668c12b07ea0fdc97682f10c8e389a664c1290256331e67d92ed1a21329e04d809d1ab6160c6ee4c7186220952452c031083a45d403b486182ca065a13cc769131102e605c82790f971f2c2d0859f1a091f2e6f585a71a3909e605c8c5f04f221843e58deb007a34b470182550f4a1ffc1398c83089e107243ec58f0c0d1f2e62f80b910c209e43e5887d080a00f412a87a50ffe223413c886107ee0fe4653803d04aa1e943ff8d2d18e2113420e487d98be02e4452887d04a922963cf913518be34b405c8dd90b6e0fdc1fc88a50bb2) (q (ReplayFast.packedGroup 6 0x125425184df1c4a147c38b85590e4a156c71886c31822156c2898c14936f15642ad8a5f0a26298a4c0cced039e347c2d2831b259e053a4b8c12b028d25764368d1e928315742ad841322ee366426f8ded1a3e00dc2d183051163107c91192cc915f15742ad855f0912121c010859309b521e62ad8c92900720043c3814b0606347a34ec55b0abe02c4302848e899315742af844908b211040308c8481d315642af84c881cb0394074874c899326ec28989bc813315642ad8e3910f202644e789b713a9026671c84c9013238e42ac855b10f2276c34e820f042e200c6eb81f1079e0cbc4b8480390f202642d78d1f100632f415393131ae9200e71c85590ab621e44ed869d01320cb468f895d03d6324c6768e17060636646108e250a3e272c2a189ae813338e42ac855b10f2276c71f898119da270c4ae8b6103d632f468f83051b3202641538d75072a0f8a04cce39013213262ac84c90a72250a264c55b128102664c08ced1c7215642ad887913b62d840f58cbd1386257471f81c10946157c4e788af116226fc4ea853702ae347c18280351b32308471284c90a3e385c61782ef0b22164c2478099003602c48bf8d751c0a0a9c960842d100530be71c88791386257471f8d1f060a36644c08ced0ab2156c4ed8b6103d632f41ca8949054e35d25b0ce3910f2270c4ae8e3f1bae0c5c68f49c3930233b471c85590ab621e40b589da930338fc71c85590ab621e44ed81c10d3a083c10b814303e22604179831f1b32347c09480390b4a05169678144930338e443c8e3f12ba0c6c68f495d8ab2156c96448799a3e270c38089c3185e07044ae8ced007226043758e39094631442ac8e3f0b4a0c6c4b5814f12be1e143a1887916c21a043304c2f92ba33b44c08e390ab2156c6178e3f063625ac4b4853b122d30be38089c2984315742ad933898034a64642495d93861c044c0895d1a3e38e42ad8e3f180232f40228c9302de385c09b81351c4a366428f830512d130064c089c312ba347c71c8559184230bc29d896b1802250a617c55b12d230044a04c21922e2454600c305054e36646ba8b7f872a0f824e4c03d2291257668f89c91b32270c0f58cbd07ba0eb44c0869d06ca257418287011c7d25762ac855b12d625a44ae895f126606ac36b874304620a9c1c983fe9393270c1ee8981026a0bbc89585910c8e2722516c497083d27262518e250aba157c71884e509e63814230843e938738e4251871f0e2e156410782170ab61c0c4e189c903e6324c70b84e11c4a19b428f8e311396144c4e649c99386260438f87170e0625c46eb8e39094638c427084e31c4a37b42798e05139204d46cc82fd1a3d27262af855d239235340b78013008a01042208cbd190a112424b92989387260438f87170e0625c46eb8ced062a347a4c0c69d0e3e1c5c4c086790e05260617986eb063e1c041958d991c7e33b468f81290c76169401c814b239e197a491c20f042e156c4e6853b125a0f7c4e4469d9c721c7c38b87250ab6260436289c30e062dfc1ef8c010d3a273429d892c8d3b38e46dd87171302270c38f8b7f0e060f7c60083db1c7e31442ad873b0d3a248c4938545135d248e2a7855f0a76248c48d86d7145a24aa600c5590ab624a44e5853f13612dfe4c0871f0e2e270c38187250d8a38fc6dd8e3918a21564600896f0d3a25ac39d8b618a9e156c2af896912ca14ec48b83dd12ba25b436b8a2d8c3245124e1ce390ab21c5c39289810d8a38fc6dd8a2d14ba270c4e94a5d8a7226de29b89b6945b156c38b872513021b1471f8dbb139a270e3548e30930338e42ac855b138625c44c0867913b74a144ed89cb0a8e273a4edc53b0a8227524c0c9c312e236ec71c820f042e26044e4c16b03e1260610e87250ab60f7c193835f130225e44c9836b0ce627324c0c5590ab626044ca897b06d619cc4e949818a72266c4c0836b0ce6276a4b8ce39094615642ad896b12d214e44b8866d12de144c71849c39b76128c10e855d0e4a157c68f830f05ee33b46cc88091c6213841b091c91c4a13cc70244a38ab215742ad84a31b7628b44e089c31c7214ec29c892513922d84336867914ba271a5b0c71f0e2e157439286c50e06271c1ef8a5d92ce0db44c84a5b81d648fa516c4a3145a0874107819a945b38e46dd821d0aba083c2ad815f02ca2dfc5168a5d180238fc3368e31033e296c29d8c310a2e02545f44a5b94b6145c04a8a3a94bb15742ad8b610a76282a516ca2d0aba156c52e4b7f82ca36ec2ac855d16fe2d8a600c3111a3d2dfe10e87170ab2157410787250d96067c61b836916fe09cc1b04bc784562f2c2b44a5d986614ec52e4a2d8aba156c29c854714ad20ce41987f8894715642af84bf259615642af84a3097602442ad855d1812087410781991c7215742ad8559185a15140af8a56894715642ae855f094630846058475265e385a251d2cb043a1564107855f097602440cc92cb0aba156c2af84a322de385c51684751c7214ec0af8a48945b15742af93271801128e96585590abe12ec0488c85089230bc39f80fd06ca157465e84a3180214dc44a8bc689471cfc30c863310de21c442687f3094628b42b444a38e7e1864319886f104200ac0fe822b22ca128c02a8475013a01d4062876f0ec930be2ac855d0ab630d46068c2f264f14dc71c51c38e82) (ReplayFast.packedGroup 6 0x2fcc5f684a1093e15942b185250a4613dc27a88568d3f379422e8df10d4a16742ae855b048616e402985d910b22174892874d10c64964272841322ee27546c1863705a219722f5c72500221c5c3618797001e167c01b8a2d10021e9c2f5869f0d4a345c3a983050efe364a34fca55137d17be2ae855f1a8a47246fe45eb801e17ac2dc85b713b517ae0078e3508ae00dc2cf8a2d0fee450470c89c30ff244d4400876b227e101439287170d8615742ad89bf0d561a7c3568dbf09ca27542c885eb082645dc6d082470f3617bc6a88277131232222f7c4270ab2156c3a787e10a2611e44e58bef032a11c22f5cc53224a003c2ae854f0abe276c70482430f3617cc2f585ef0e1e1f0421f917f08d2013464485d700ee461c1314a558b3e15dc2dc85b713b6139401b855d0ab6157c2099177145a1ff4431865d14aa47246c383051a152956695830519e9276e2ae855f1aa2472470449bf892e00dc2cf84050aba156c4df8e191c6a28b43fb91411386139420991771b42091c3cd8c1501d315642ae855f08f230ac611853b14aa057c07449d58aba156c99e49c38aba156c2be86371a224cf471449bf806e167c51687fd10c6215427249bd826a0bba42ac59f0aba156c09b84db0c6e164c2c486570dd618223cbc011001e385471d859d10261e5c42a8de90926107c3fc91351c5a1a949504855801e38ec2ce87170e4a137c71086c31c5a1a9442a845d08a2257664080991c012156409855d0abe20542798e01239202646a48c811057014c8d548158aba156c2af8c31184611d46074797902600040028037005637a464084df013238847168e010c7213cc2288796902715742af85b90b6e1ed66a491c91c0113363808dd287cf1c049894011816a003c1078217002233a466e81ef092a027426687b51026137466b859f006e28b43fb88010eea03240e983e719a5204e67480b5041e085c0f78ce10a3e15642ad89ef15c6074c9438cd30e022b9a3dac09d092a0bcc4098825198a168401a87b50f4a1dcc3ff80c9083e074c66b8cd309ba0c9c67084cb199d204e179879d198a1ed62d0803504ad133600884cd19a60aac66244cd8b5e1c0466282a72626332a265c51f22210f9e380882522820f9c2658ce10a3e344488885f3199e0e5466544cb8e0216bc38f855d042e156c209917726260eaa008c00f09c613842658855013609143da8e2d1c4238546f4840b0be6167c01b8493083e1fdc400912f104a204c4db8d95025e18fc26680110f3613cc02685b522fe3802409c38921da0a9c68d47b5801e138c27084cb10aa1ed46ef859f006e125c20f88010f4e44c468747b58be625746f1851f1a22205440987b5105644446c189b7071243b41538d0692bb17cc24a859f006e107c3fb91411a22344c153895c936f191c09a832905dd215638f82171aba35a46b58d6f1ae2167c01b851f08ae1dc43fb87f92282209489a8d11222215d46aa8647026a0ca417783a9231e1a6c8cf44cb89c2138c05a800f041e085c2ad84cb1a0e346c6898d0f0b3e00dc24b8a2d0a3e02743fb88010ffa20943ba8841222233f4323813506520bbc1ca81f31a06074c064854b079e2832265c5fb0b5e003c42a84e309c2132c05a820f042e156c0f989b71bc6377c6f48dc30a3e074c4f749b7806a16844ae841d145a115c716495d806a16848a844cb806a16842ae855f055625746e18dd31b9e372c6e4851f145a1fdc8929141104a344488885750afa35fc26784cb1012002c279833d1b8e47241328d3292bb17ec4a0c5af10ab1c0430448038b4e4b323fac87f10a91f8602c85bb0861160620a84ec899311a499444a380c245fa215c7e10f3102662ae855f1281003e04c84a3043a083c0078cbd085616bc2648ded0fb213742718e251c620664279858089931fd42648e308feb38c420a932f1c2e15742ad895d19da00ec273841322ee366471c81290922200c3fa495d88564cbc70b8099094608742ae87250abe138471c8e250922347c28f84f3007a381420c91c90fee353441291111b3220241b08195180110ae2158e38899313242258e048857003c65e8099043a083c2158ded0b621f644ae846d033125762158ded0b62003c65e87d91c62128c26f8e2509e61184702442ba65e385c04c85590ab61054248842b02ca057c68f895d13032d5c504853b16a9257671f83051b321dfe61084e4885737b471f855d0ab633b4276803b2246104c8bb88011b321e1c09483070295003e007895d1bda00dc9978e171c72125404e8409094615742ad89811c4a104c8bb84e11b3233b471882470252073c0a3877f10b61d343fe8419099210ac7024981813202d410b91ff12ba37b401b932f1c2e38e424a84a3043a1574392855f0a3e2d6c0b28e3109e638148e484c908321fdc41291111b322024323836106fa463c4db81d31bad257604c84a3043a1574107855f09ba138c7128e31033213cc702894180c21194220400f801e38e23b8c493083d16062328e04801f38fc9978e17013a12544c08581128233b40e780c90ee21dcc42d87a5028e003c4ae4941930216049978e17092a38fc4de894109c92606019803719da26f46f645819c7e02642ae855b130226f46f685a3145a1ff443185811c4a104c8bb8d9902ca057c31d8d1f05560c146eb865f0dd60fa24ded32f1c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc8e4805f1a1637d46c38d6118e60904204863b0be61ea23d9c59d19ea34f469d8d2b1a4e090420480610c7617cc63087a98f321e9c0e1400381d22d546008011001e156c2da857b0af215bc2dc85b70ea6276c1108c930a4a000c69d8d2b22fe013400d806118c200bc0e1879d0f4a1da43ff807701fa15fc693809f0e9a04bc6a084df083a13d22bfc0450e3e085c2fd82a10f6607ac1d34003801e15742af91c918a216dc6c383050ab6324c29285770aea1c7c10b83ab1ac2027c2158dc707160a941488003225e1e74427442b86564b72110c55d0abe4cca074c011001e15742af80e90b7216dc999800f01d216e45aa85b713b616d43d48c01008a08842bf81eb085634ec8bf877f8036035a2bfc5a106421c7c10b83a924420d2469d8d271a6645fc1528317009a01846308251005e15fa110c045001e16e42db89db0b6a16842fd8221014a34ec150917f072a01340308d3318c20c5c01782550f4a1da403b80fd01a503a600787a918020c8409a8b5500221c7c38b80e9198201143e08d510efe05bc0f587030c211dfe2ad8c931c323084714840b0b4209040ca8c89005e014c03c8761224a098c92c82b1067a444c93686370efe35da3e0c55b192638646108e290816003c2d0824104b20d2411089db222635dc31b85f304ee1e6c6448761005e2622074c27101d110ae60083491c16444a110c3492226164c09840e98f5230041908b550022003c38b872504420654361882b01d217ec93680a505620a841ca88a1085600bc029807904c611e68928760885731f423c8c6a81d3156c649800f0b420904610842b1a8234f46938d45081618e42f980e88857156c6498195001e16841208c210f821a946b78e111c3a31f420485f30c7200bc029842a8f83003c2ec885d10c60de4190871f042e444c9108637075207ac32b86eb0f8120ae2d08c95196a315c352882a914334cc6a28479862e4b52110cc010642088460088a116aa11e44e548a196aa3004008800f0e2e1564392855b186e4cfc3618cb50d4a22844da49cb826a1c7c38b8217008a05bc0f583a90e0636141774479980204d410782170bf649b414e829f072a00544e542218f523004190813518422d5400887290e3e088438b855b058e1a7423c8c951a8234f4022816f03d635243818d330a3e0c5c3768b6a88f30ac400787a90b4230041908b550e2e1c9423c86a50d86176442c9125266a098223cc7a918022d54008800f196a0c8409a8c210e3e1c5c022816f03d61c0c23c86391c3911e62d084791b9e1bb471644799c2209042ad8479062e374c6e5851f139d11e6204855b0abe197c5b58b5f10e611e43cd47a9980230845aa8011001e1c7c38b855b1922348c6898c931a1e1d4c63785fb014a49b415082b1072a340c0988cf50f52346c381851f0dda273a3d4c7530b3a065468b8c5d0d4a014c2ec87a904c51d4e2ae855f0ea531be2ad8c931a1e33e42f982450b3a3084689863908161e6c4398d170d4a48cc32b4c53814a0a7a628c5fb0261312638b87250d96463a61bc0111971306e5f38c1a905700bc4154c358aba157c9944c33808a1c7c10e82170e4a04d44db8809004e0d840528195075207ac0b7480b8ed6202a618c053253930be4b5851312cd308e2798c309837327c6524c0f89c630025aacc0100222f9c5aa4c01802232345f3c5590abe2f9a5f6c5b10fb1123e2ad855f014e123a5f3c11b097d2e0e228844d1bc92d8617683aa96ab327c2718ca495cf1ab451247cd825e18fc3e64011a65e004252ac6390cb9290e010816e8d9b014c36649cb83e605ba4e1c729044226fe1658271058d233609a816e90af116c44347c186560fa23cbc5fb05411dfe2f9879a8ea716e42db86a399ea4724685466588ae47520bac55d0abe199422040e98d4a05d2008c0b5041e085c00880e919d233740f7849519e2003c38b85590e4a339436186a50d4617ae528853b1835072e521853b17f103a6008879701d217ac0e584950e2e1c9436185590d4626d460d815f0a762942351c55b1829072e3cb801101d217ac24a84df001e156c3a9877f0d4a1a8c70e851f0f82072c2b5855b10a21fcc4d7855b03960d940af8a4b03a60ffc5de41cb8396292c0af89ae8f8315642ad8c108eff15642ad8e351c52147c608855d0ab6144c60447538ea61a9c3528db28ea738d43568dbe8bd7003c70c87530bd61a9470847538e2e1c9436145eb801e384426f8e0d0bd61a7c22e845118ee02646fa469f8ab215742ad8bf317f22fb4940853b02be290a2f5c5590aba156c2308df509e630c461b8537181d14962ae855f0b7216dc69e91c91be9148e2be8575262d13d62ae855f0b7216dc250cd372392376a074c7970022003c38b855d0e4a157c36185eb1bbe37c46f286a5094213d469b85230a3e03a46f1844908a227546ed8591087d148e69b821d0aba1c942ad88cd09ca45dc4e68d8306c606545c1833f1b4d03a62dc82430d4a1674204851f1bc62754074863702e913d66f88de50d4a16742048c490aba156c2af91c91bb616dc228849f09ea147c6f1841322ee27546c180e90c6e091c0ba44f58ab602544e6449f8ab215742a7855b0abe127a250c00f1be23794352809d0812312439287170d8615642ae854f0ab6157c637802b08ba1a7c69b91c91bb611c424fcbe717f2) (ReplayFast.packedGroup 6 0x123c02f845100061c5c39285cf0b3e128c24f80111802325467a8241094235042708d490d8605d434f44a1880e157427988c7119210743fb913f104a148c219879b009a015431c863f18c2354469583291865127e6a4805f08a2123c2ac855d0ab6127c5f48beb0a6e2f6a24fc05f08a2167c2ae855b09e6350420991771a5604a42bf8a34891f017c228855d0ab6173c2478d370b3e128420991771a56128c20e88010ffa1e1c43184f518023524094849f0af232522bfc30319e915e60e7814689eb13846a8817510a9128e01e8cf48943123c2e7849f192a00440a184e6893f017c24784270b9e11c42ac855f022a12fa247cd49091e34f402f87170e4a173c236849f09be138c6a086c302ea13cc40a449f80be08742ae820f0ab6066424f84dd1a8213cc3eb449f8e2e1564392855b0b9e1b0c0ba83451369123e2e78879192a00446a4869d1a4e017c228848f1a6e167c01d841d10f2200464a8775092e073c96082a719e9123e0a18d49043a156410782170ab621e464a81ef039e11b4110c199124e248429b89288387017c22881430e2e15642ae820f042e1c942ad85cf1a92070c69e8879192a07bc0e78a3b147e28f428985390396291433686c28387017c2288c470286157410782171a9208846a881c309ba32540f78d41039e13cc51d422188a21c5c39285cf0ca61a94361849e838721e469e855d0ab6352423684dd1a8213cc28f8be882eb35443528d4481d30c3c07481751a6e09dc6d3417580be1144181830f028608742ae820f04fa35ec0cd8c211b5e13cc23689a081d30c3c6d982771a89017e02f80e8826328d40a392810cda460c4d540e98aba157c351405f8b4215742ad85cf0b6e300402f885d082645dc27084df1142276c2f784a1060a235a02fc5cf0b6e00441108c010af21ecc01785a10482000c205875313b618e402f8d3b01d21e6c3ce8255062e128c2c8857e81d317a424781311be9017e3a989db0c72102c2db85cf1802004411080450b4209042bc87b300061c7c38b855d0ab6157c8e48c931a7a017c3cd85e90be6349c05282a101d21e943ff888d094216c430780d707ba1c0a074c5790f6600bc2d0825503860c5c450839509e9017e2e78011044215e43d9802f0b421e743fb8255111a0c4425080e90b62017c22481748ea716dc2e78b54894315742af84a08b6f16dc2f744f58aba157c27a45b78af21ecc01785a10aba157c22e8cdb1142308442e8665025603a42db92bf062a13d2332c5a1061e33cc00588a68b6f050c2bc820f043a06643d9802f0e2e1c942e78cdb11420c7c2db89db0d860c6c352896e8b6f15e43d9802f19b6228418f845d0b42000c32385b70bb21a6c8c745b78af21ecc0178cdb1142308442e812b063e117442f87850ed2051c03e81c101fa0f841ca89c28af315e43e6457b80723af22bcc469186914960f58b6e826317cc0988d60899f00e499b44a3860a0c4445080e90692444a217c7c3048e1e6c16e85e91cad000e2da85b90b6e000c3d984a31a7610bc4508525099d10be2e785b50b7216dc00187b309461d4c21782f30af203a43d4830913b6371c3238c488af3128c33244cf84ee03a2001c5b90b6e133c450852501d2248c22e842f0b9e1d4c18180028a4b10bc17b8752899f248c03785b70b72087438b8559041e1c942ad85cf099e03a40cf86cb0d5a26d41a28812899f10bc2db85b91396149426789da8a4b272c21786470a4a0c543a945258b7216dc610885d139604ac016842f05e615e42bd85b50aba157c3cc91c922fe1f042928d33009a00743b082210e9a0bbc04d83951a4d14962dc85b718422174095802d085e0bcc2bc857b0b6a15742af91c922fe1f04699804d003a1d843a682ef072a349c04f88790a49272e491845d0b9e000a491c5b70b7217ba450c55d0abe22823d4c42f06221d4a267c31b0ea510be2db85b90bde16dc2dc84cf13b61a943d487250b9e1c5c361842f06fe156c4e6855913a6204c4918a5c905719b41f444cf899e20ac3a985b90b6e1ecc22e856f0b9e00bc12a87a50f0a1da403c800b139520ae21785b70b7220aa4e5cc0f10e700e40a5482b8132199613b8d3a89eb371c8e48d32899f13d42b788d70ea510be2dc85b70cca217407485cf085e1d4c6008011044217bc2b7857711ae13d443c852509c6276c415887310f620943d38255000a133c28f8812938f02540cf48d7807a115c46b46658b9e10bc3a98c010b7216dc07485ef0d5a15bc2bb84e109be276c27a803d0cc922866c391c91a5510be10e820f0286066c2db85b90bde03a439285cf0e2e1b2c356855913a615744e3855b139a10bc29b881290bb15742af8d41239237e2415c56f0aee351a3e6c2731a751f062ae855f087e45fc224804d00f11ece2ae855f18e6472463047a98ca616dc2dc87170e4a173c36192d50bdd15fe600801104420c44074857f0f3309c469d457f808a15742af91c922fe34cc00d81eb01ad03a62ae855f1b564724697405f8ab6324c600800301d22d5402f85fb014a0a7c164857e80bf003c4ed8799001e276c02f859d18021c5c3928cf51a7a34ec6958d27048210248bf83050be616444ea8d410f9a0e2c69986c30bde0cac96a47998b3a15742af91c91a1637d46c38d610482102431d85f30f321e9c0e1827718e5017e2ce855d0abe)) (q (ReplayFast.packedGroup 6 0xecc5404d2b87860ebc4f14d2783720a7a681cd0306c5347e269850c9a1708443e34d0384220eaa67cc04502dd33d62fa860899e70924126835c91231c7438a8702907720ec44845bd8b7a179a311c5f50c1515fe311857e99e327cc1e58af099db104c2cc43d187a22792670c3850e2a1c8c67044138826103c2844ce7849a104c328859899c3179436549cd86d62732570c3071f5506ae36b81ab0a512b7656e8aeb0a222b8256ec5170a2a2b7252cca590fed33767ee844f1fad336e88e850e99af134c8cc4cd381520a7a30ac52b0c2a22c2667c93906da24ca338c3cb13e1154e1c0867087e3154c1f84ccb8e7615aa662c0bd13cd1f7e0c3836287e30fc43ef4c0ba38215a203ac05500ea34e20fcc1f91815330673983051d1932f61038530993f0dd419d4c9585be4c82648c545183d32363a1919c986f1cfc2b547878f0e30da637c5d518dd080e10184a499130f7c3814c09a1aa3022642c45b08aa3f3a63ed29b00e531be28b8c6e98f300f420f4c7780120622639c5d516452c1e2ea8b0698df1cfc5e5856a98d700bc44a845500aa1832630c18706c131766fb879c989f007404b47e78fce21ba5f4c13d17d1222611483cb1111313641d87ea989300d48a7889e8f2306a43c8925483f3395473183031d1d07761ca833683b7076c0fc81dc988f00e488348fd863613e247ac8fd06d223d261bcfdf1e7a0c1c7d440cf8146033a606cc1f0a263032619c1bd075530b68ba807c981f014c4e54c0b9caa39d2604ceb71d5e3aa25f5ceb31d7611347564be9872e0bba5b5c517134d1ac639886550d612a765b58a9d06ce2aea5f2c9430a2624fa067c1e3019d28b60228a2c8f631ec4131483d846220f24b7c01512dd2e0e1b589348ce31c5439186710bc61b125b5c36906da2a625afc51712752d6e11885171079297609a82ec94b344bc42b4a3b801205ba41ec743246e20f251ad1a900ed28b60f58c7902dd282e02988a493b7099c1b049cf84ce22324e6c6830d65272e0188077138745d444349a3a36215aa4d0c7ff102d0eee1dd83c5075e2ab21ddca9f07762af24cfc0a501a525be00d809688f300c422d8053260a11e403b4753805e1d4a3e4c63f0f9107ee28981fa8b07094c2c14923860a4b9246bc03919b5229e18788a686ab019c1aa48cf845a485244cc3f911311ece2de87b2893f00e424f4771806e1dc2464c5b919cd231e01b8a2c916303ac922452b835614aa454c22f231920962d388248f33060c3cc48a1878e47f244ac02f261922360bd931e910300f4930486d8452482242ec23b22cd215e122888090ab0904436483d8e8620f2414c55b222d209601e841a902f167c42b44f98b4e13e240ac5a325ad204e34b921e901716f42df872c8faf0bdc71347cd89a206cc298444180d211023e0c211041207ba3d9c5f50b5216623d4c5c50885019603282228f3309ac1b047958f2a3d5417e8f3e8f2b0c5417f8faa8f0f1e1c18283031efd1e1e7a9831b20dd003605c8db91ae6365c152838b067e00323a9c39100e5160e2c18ca28d47192c177469f845208b446740e98a2603a233ec4910a3e132c2a5883f1051187e1d783b3141d17be1d783b3141516de30c80e30fe21fbc3bd882110d6485c082457f8c3e16622bcc7431129149e39986308a47038c30c84a489f300f445844f7814a0a8227ac7450d85128e29b91de88f719cc20b4433845e4a3a216c36b13a503a639d927c816f18ec16d405f841e085c2ad85cf016e13745f3805f196a3874008814303de38b40e780e904434cbc70840e98a3e1254525405f816e13740748e2100be13cc2e7800300be02dc5f3845101d216cc10e855d041e085c2718c0103de10b411092f303322492216c21d0aba083c97981991359088665c8033017a08849798c80844301542198075901601d2074c05f17ce02dc2ac855d041e085c2ad80e909e6138c0f7813102ea302c29f8c2c82eb15742ad8545028f14ec60441318ab215742ad8a4914ae14dc52c40e997ce02dc26e85b3041e085c2e78cb10022050c0f78143039e08742ac820f0ab64bcc11040b78b9e02dc5aa40e58c8a136a05bc17504e6050c107821d0332017c21385cf08e203a45c1859f00761074400876b0f0e1fdc0ba87170ab21574392855b0abe26844d1899f134a22a42518131016e048c09581291c3a363c94086470d9619cc97840b7885a101c2a7814701ca1d3411581a908f613d46278c7d1c3a01d427c80b7102d13d62a784f709e631343ca85268263050c107821d033215644d2855b134615744d0803b083a20043c386530c8a136c71681230261128e0a1855d0ab614ec27381470c8a048c26d40e980be2e0c213821d0ab21574107855b0b9e3794251814301d211c40cc89a113462694940866d135614e46f440e9894615742ad84f51bc6191426d8d070246168401c80e9257d13d6251814316b5128e6f2805f170605d421385cf0022300465284e11bc613cc6f484a304e611c2251c55d0ab62fa428f88791bbd1286323867c828b00e40a2449f861e0952247c2bd053505d60ba8d44838715642af84ba82eb017c10e87170ab2157410787250b9e114424781751a6e127c0a181c3033226944d084f32502350426e86c2893f15742ad855f0022300464a84df10f2350469e84f317ca2fa423a8bda82eb) (ReplayFast.packedGroup 6 0x1ce42ea863310d221bc4168202a31b07640814343859e0d0a101c82104051ace2ea86b2a3070b1c165517f84fa066a8bbc61921a945be0af81f0a2db18640a7487d8b0a21f270fca811c3e2a528b2c273032d3d8633684f494b71cf41188f610a2e48da3dfca5b254620843df405f80be003a0a7c741241e0ff20a4c14f000a0522877c24100a6350e6a1824e978f1cfc5e34bd9a1fa115487747358e7e1cd45ec4dad805a36b21aac13906a924b636f892c9a3f1a3c68f4d998e72366240ac0311029318634b8c60957f0f74933440d881a2afa8a8c67906751ea625687a8a29f0ccc3808336a1e72fdc5f8853b14812f965f28946a1c34384794849321e517ae2f58c14a2932ac455189e8a06342dc62f8fc69f3310d44094f8b9f963c541539030907f084429847fb907e1fea296c0af0a5a06fa62fc5a7007a317a763cec705523e2a774cf99054a0aac7744fa99f523b2a8a2c03d25c5035e05380d6a25708a482a4e399c722182891c73f23c218c282ad05510c1445e16f91bca223124c95450ed8b42115402a860c9bfb17142568628954337f45504d6f9aea35ba71cd1e91c71435682a91f897532ea43114e4d9c9a113472850c188b6113c8785055a3d2383228dc09f0a3540b65118ab89f333e641548ecc9db70aac1528eda9fbf3c447e382a72059390e1528e429f533f0c2498fc49eff47349854f53892e13e279ec2a71e3d39961548e649e4b16c431140dd9006169c01e80dc9e43168c7f74ec386760d2419c4ebd865613ba32fc63b0cbd3ade31c865e8ea7014c3a94eaf80a61836017860d04a93a3688c819e985b221c0188c2c9ceb026c15392e09bef169c6244aa1954228c250dca1b144e2abc1de8b889af737dc6bd4e578e8247c48fe4aa1971e0ef455b4a1b94360f1c1d98aa09437279c1d88a1a97072e0c4a3492d87b60ea248cc919125935ee6bd899495470ecc1e38aa29c230ef45c54a239c2227cc1d88a229cab0a2452d4e3f8baa18ca704c231134910b6216897a9913168462448618e82100a33bc4930aa7169c95444fd8a1e220a25bd2371ec1103e08f8121059217d430585a9081e0dfc27e8284881f0b242fa860b175212b425a84b70b5216c433b85530236047c207871d0e2a3224309899910c22adc5e88bbf14622ecc06085d51ca23c74702c44f1e4137e612482849a4f05ac19d4b6b8e7e478a430cd7b132e31bc4c5440f881e0f7c2fa860b0cee2242207ce3f023e04846fc82c90bea182c2a985a9050a103c27ec4fd10c129b611887430ad6424c934440f8bea182c5d484b50c261c8c6fb840f0e7a29b46a08d271c0a1fc43f7884d10d615ac3188b6a9c0b1cf42008e091c09349e39e89d10c6221c43f984011c1224a2536c5f50c162ea425a840f1bee184c6938a6c9c7f37e4164836507020dfc536cdf70bea184c3058ba9096a103c39e84030fe21fbc426886b0c6227444d385170ad5103e6fb86130e4629b42074dfd9bfa28841d889f09c731d043164e318b7219a2713c66f0d8d38963a0862d1c2f47a48fc4e11878e0ecc5544dfd878e0ecc5534c49854e3122693c36b1bf932468de8d27235d2e161538fe694db1fbc4358e171c221d0c3188c9114d9103e6fb840f06ca2e146a08a2524d247e461f4b85925a2e1493483c7128d385e3f887ef109a21ac8c88e11987e38363a08630881f0fec2018741081d38261e383b3126d381648f8e0512512e7e5cf8289162d3816637892a9bfb25d44bd8c6f12f92d7e5af89429bf30b242fa860b096e2ea2207ca6d078e2bba206c40f081a11c26fbcd7b045224a20a0c14109d537d636881a90a8214a26e5c2f106712e162168b8499db1c8c6e54cd78b5e12824d1ccd719d903a639d8513134603a26f6c211043202cc88c4de3845e02f42a291ee8d6322143584ddb80b209926ebc16b03e9241e104878291ff1954398822d06da4aac442927c91eb3d6482a83031f6523ce47988f5120d23ce47f836d06d623ca47fc8ff000d13f60bd84fc9a7b0b7c69e83a69b9f00fc04b48d591aa237a6e5c4ad234d0e461c880789b9304dc2724dc7886e01b248cc91d06d624626e1c491092e3c926dfc53b177936ee78890c1092642da6d7c9d713a2144c4e24dab8b8a111a6d3c64705d91ca63948b4317220ee45194d998e761cf45e84d8781de01b26bfc97d06d6265a27ec06709f929862a2853714c135ee118822b123920463cc88109aef439418290669aeb35d422b845d1d3935d685d84591d4535be86590b708b63a826b5c813110508f611e878299b703bc0c1806c975316145d4401f803e006c009826b223601b2406c80d08bd220e4418ec28827104c66d4d6986da25826b0c59f13952df61b68b7c97fb1cf43a08bfc957f2afc2e284709a9b145c2898b0c8b7b16a42de4ba98b0e18a259bc1a9034e2ea2508c5490a823042394c72914220ecc59b472987860ebc51144fd8e561c7439487151a9910a605180a10445080e3408429040613f26aec5ff053d3556167916c9aa302b41114d4d8b8e09ba6a3c0951a5d3516119815d06fe172c0f8808b010606b40d78027049a0cca6a0c2df264234f6108835e8eff004c3bf4d3b88b6393a69bc5ff053934ce28a89669a5f05941bf819c9077023c0bd83792285155e2c885930c5114ae2ab852b0dae20ea695cd2b13be))) (q (q (ReplayFast.packedGroup 6 0x1c0c3768aac88570fd421542d781720fd426681231b82328c12981eb1b020f8419f832b1b4900161fa83f7152e048c1298ddd000a3602091cd05016a4af46754005800a0fdc1fa8a97099a370468280b902460bcc19882d71bde1f1449187ab000200bc1328c6d0b720a046f5412387ee0fd454b84cd1b82341459382f7060a36949588dee800b0fdc1fa8a97099a370468281231b0204bc09480051bc233546d2832b164e0c142708dee8247048c1fa83f725d60ba41928de102563352002cd05000a0fd41fb812905ee335459383311bde169464b921e899b341415284c9a57a356a231c3f507ee0c84174442f8cde1b921f3c5b9067e176442c91250f86099400582da848b091404d874c8007346c5f38002813327542724003800632042ad855f085e37a404c8e15090e161c9794099800632042178de90132168495a800e813332e404e8003190210bc6f4803507ce090488384c90132118c71d44c9a56a0042231d1e906364b4204cc7a50132380420384ed23d21d6c02c805f04f63522217ccb9006a0f9c2d391070f4a1ffc3b8932f1c29000e65c803507ce10bc71d85a524ce118c70a91070f4a1ffc0018de909fe1072001c3e7006a441c3ce82410ab6157c24388af091217a42c38e21002a102c212879b08d6000c0074463885e38ec2d28cb9013a1024264803507ce09042ac855f220e13343ce87a51bd21d343b491e919d200442d6869d01fa118a34ec07708921d72217c4c9085d13361f385a709fe4442264c55d0abe014c02a87b4885f32e401a82410ab2157c217932f1c2a102404e84931bd2138c67484bb23d2112423087511c0201c44c4448f89e634e2217ccb90992385434e8d71013610bc6f484dd1c42102c24744c99972102404e842f1bd2123e24791e909d9123e01a83e7048215642af875b0eaa1e943b78895018e03f4007846388d61302217c3e70b4e13fc95443e7848210bc2478de9080a00f42d3887908c632042648e1517ce32e41f38011013a124c8f4888723ce014c02f82751a911326217869d1ae2133471144638abe118c700855d0991118e231842f1116017c02c800f000621e42478de90b4e26e44128c5f0fee1fe4892913504ca17641b4827d1b6d26e634e8e15092632e44aec0a522ad222e23785590abe0f9c65c811509810f9e21785ab07cd21e62478de9089213fc6408c351c021134140800e89ff11242ae855f08b6113c00792611c01123e21785b3091e32e41f3c2a7055635c41f38dd2891f10bc26e8e210b6608742ae820f0ab621e40238e151c5a109497984e308c233a40cc8e01091e13cc4e08475135913b62718ce8891f13747108e2d028608742ae820f0abe13cc0cc89b8885f10bc231cd71054e4a12217ce3b0b4a1a7470a928716de00e418d842f197202742318de9244a1dc2231c5fb063600e48f492670b4a090427f869d1c2a10243e1874d08c6222c6a4805900a62572231c389072a0b746ca442f9c762dbc18d91e9250e1a7470a840924ce169405284ed2516365494787c3085e0b742da84630712123c6a4528f863600e42d284fea517029418d80390d3a385420492670b4a09041ca82a1053617a42c782bd1a92118c3cd84fe88c715742af80030b76003c7008463087d13b60528b6f02864a2c6ca8c2109d94a2e5b78e3b23d2499c18d80390b4a1e5c1c48c9705b92dbe9438b6f001e16a49884b6f99d2173c0088cb9014a07ac08d8b6ea50f374c155928597ce32e2940c5a90c11133615284cca3d304ac09491e8a4cf18ec31c91e99b2a308471047b18e6e47a40a74571813615be93385710ade1ec41475267a20e31743ce8575225e0a3a91dc5a1112a48ec97f4c5d98ba441a849c23b033518b6385862c9ca7475484988609c8b391472983051c81159e1158566a4c3170421f41b7837606da377c4010ddd25e64c9836b12f149562d7860689071b842cc84830a65223e0de86e9074d100644787f3080148de345915e910b22143574411882216bc91b41b7836e009a922c38303391b963a283830d8d14d60de85348dc31b8437285989d6f169437683171d6d48fe2d188c68a5f17dc2fc852ea46f17e42cc51398e924782240d1390901035e02280d6a467029c0694833883a20cc28c521f8c760c1416c5217826e009a06bc1eb01ad01fe03f9142a42b00ac03b520f8e9246d2646c23119194826331866b0afd44061fb868d0e5940d60589308888701ac2214cdda20209ba662d0352076115473d4c85817e33123c3c787190a3372221c5cd08851e1e7398e6d089a39ba0fcc1f908a61e1a8ffc5a52575193632686490e5947e62d884248c87190c320872ca3e31b7c1d551ef845a45561e484009b67055c0b480f69b6336cc6d88222896f1d0c11884b68d131a2434385988efb1d04421877d22a947a638586ee89ef17ec27b41d9845a07628f1c37d2415478634586c283b3076408245e18d1a273a2edc5db0bc145668ac81d4a3ab1cfc94551cf890a12c22f0c5e122c5473611a81eea383198c27a51b1a0b242ac1828fba80fb1a2c287407b80fa000403d47fb8ff6152a1ecc3d924e946ae2e4872ca353202c2f3519fa32e07ba101c515040546768d082c6a2cb09c48b240e589de03942735191845a10023dec61b05721ef43194e3f8c3618c43de82b88c671ce471f42038c32) (ReplayFast.packedGroup 6 0x1e922bdc49d260114a6182831706363d4227cc4f906060c5483244f99eea0bf47ab442b8452097612e8860864f08ec0bd8379138d0a2e34691e284bb1fbc43582518e8248aa0a6c6810a2a1aca0a2c5410f21035e115853b2302284c29440599a2a05346e68059255e38cc19380d700b2051454340d79c5638cc19385a5257a35b402c80b904860fd438c820d07ee1e0c06b8145151e2a0445b8a7f0a6e0a2c12e8a8d04a2494c3ce92391b21051671983270b4a05346e6842b0af6338c274814525da454a06bc059041a1c643c180d7000a16c4390821507f22be429b8af7229614ca215c14d1b9a01641fa8df2864f01641fa83f70e1d05361068215075a053467181f1064e07447154327864e01641fa8a03140a0ec471e4327829a338c18a8d14829b0fd402c83f7244236440a68e3306020eb43908719041a085471587030dda2cec5a3838b076635b450a92d303e5053606b84e30009016617980591b224bb470d8e2b064e37340a68ce3065234547198eb70b4a21ec3d384f904a1053668a80591b224bb470d8e2b064e37340e8812b05e600e40a6885b0f4613e4953432780b236449768327064a13a202ccd150e1201646e684f90172086c1fa821f041a08541fb838b152e0cfc2158db089f30a9438440599a2a083410a821b043e01641958db1066238cc2d282f309f215ee95e8d6d01ae001405c82a7196607ac5f680d5089203f40898eaf18f513e639387190d8e0fdc0b2825a80b3035c0028059080e10246fd862b1c1d016697e8cb31a2a4af46b682a70136035c00285b119c604a401c82f30172090c8778c7b008613e41968e3310aa1e743a680591bf6119421244f9859a086c10f820d042a0fdc6d8819b066e19cc12d40d7882a035c2bd84f919663774198858089f315ec06b870109f20bcc96c44f9a57a35b427c8d148af7373431c8d150af636446e680d7007a169c20a83f9196637749368d6d07160a943a846399c5634542bd8d9105fa0aac7a940d79a2a38cc31c80d68e134af46b646398b4e38cc2bd8d91060a00f495e8d6d054e095c3d287ff118e38aa06bcd150af63644182803d0b4e10546598ddd0c72373406b8e2b1c1e38bc24887088c730fe49368d6d0af6364431d8305007a169c42787a310c622b4715458187ea4b7227cc2a709f2125c715457b87ea0fdc2bd8e330b020bcc18d922119c51606976857b082a0fd41fb8581244213aa2c0d2ed1c3615ec7198639082a094c01e85a70e321c9c2c08b8106420c942c886c71b9a0aac8a291ff08924b1c6924581a5da16042bdc41504a6169c1fa83f70ca626dc3238ce305d63344193857b1b991d4627087c91c351c3e18d830519c648846c846e58aba491a36ac64b05e11a7606088fa8cb3061c34b826706c518f628384468c57129c230930b002a47e2303c5a7118d041e0209216820304040fe81068b071ce43f6862b0fdd13fe106821b033113b610883a687270ecc8fe81a707251336029859f08b62292264c29b01523542205c66f082d0e3e34686ca865f186c39f8bcb23a90b8639f918923a90b6e4da836d12c50b5e2d0825085ab17e424642d38bba178c2cc42d18b06323a132cc770445096e5c18938838f167c790412d806a095c3d080c28247165c2c6860681cf163c2c385e6816f0b841ad4057812a0672002cd05000a02dc02b8d2d194e00d40968cd501ce3604455831b05a1039e05c83f70606039c0918a7e825b34146968035194e02dc02b80050172090c1fa83f7244236040738123117229fc16982f71b4a09fc13e8deb18da014c97a92588247090c16a82cf04b622dc6a140e787ee0fe453782cf14e102de0918d2c80af0bcc0028d05189602e41f583f707f20b5c6c0832f14e22a6402b8ca31bba4b4c0a18d5b07160e3c1598dc1066207ac6f789e10b4a18ec114825103aa1e743c487c30ebe04b416d405785e6341401a824f05ae36043ce912500ae002c0948cd509920cbc16b8d81000a02e41c58dc1065609942dc8deb0502086c10683f7033e24d202bc79d0f86341401a8ca707ee0cbc54c88b907f229c416b8d8105e6001405c824318960fac16d90ef0e9a02dc2b986d50c7a31b407380571bde09f46d292bd1ab60e2c0e38dc1066233520e3c7a30fb60e3c15a87d70e7a1c3c0a281c70f250cbe16b8d8105e6001468280b905aa0cfc6d2832f1b820cac66a8ddd0072329c205837f1139102e68280b921de09f4636432f800a0e2c26442d785e6001468280b904860fd41fb83f925d6094c6f0803508160b5c66a8321064a2e041948da51b8218dc2c98def053a16941278d5b0f3a1e8c431832f099a363453a44cd876a0dac32c432f87ee2a641d989e102ba24d216bc2f305a30fdc1fa92eb1bc2341412980350256093c3d2878510e5001668280b904860fd41fb83f9000a0b4466a8ddd0072329c0918a731176096c16b82f3049e1e743a68129025636049758de085af0b446ee812319aa34141fa8a8106063622168c0051a0a02e412183f507ee0fe416b8a731176096c1978ca7006a13349108a811b020b4417b874d1b4a1e7413f87cb220d133600283f505ae2a7c10d820d099a0dac49b92ad1555133600283f505ae3694215c37f126d0cbe1fa800505ae02e468287210e32328c1298d81067e36942158dc105fa2a041978def1bce)) (q (ReplayFast.packedGroup 6 0x3c2ac855b130102662ac855f16b22d5c5a98cd5167d017e00785590ab6157c6018c050a76291a007c05f265e32b4007846b0385017e2ac855f0976124424a805f17ce329203ac09909dd017e235800fa65e249c24a8c1b265e249c24a800f0ab2157c25d846117ce32a2007d32f124e12542ac855f001e12ec2368be718ad003e9978927092a003c03a805f16aa00b4121845500aa10242ac855f097e03f403b8761227e4c0423b874d17ce4cea03ad32f124e125400787170ab21c942af82471802137c36184bf01fa3084611802f00ea2f9c2798cb0984715742ad8d231a261a9428f8c22848f4cbc4938495048e30865f38cb4848f00b40a1800f08aa01540378409043a1c5c2ac820f0e4a156c3618199068a13a43528c211bda36843b08247025244fc3a68477260136a63b48dec924f249c656cddf092e2f9c65649278ab2157c25d821d0ab2083c10b855b08da2f9c6568011039e050c0cc81ef125214dc4934175802636a2098c17502611f5641087d496df2dbc7f98edf054e3e32379c73307a61bca07cc0f501f2374a18fc2f105da0c7c991468f8d1e06042854e3b8d4a115c8ad85358ffa1fe443191351e750e9e0de86e926460e9c2c081f70a6938ce30d8e249c5b150c9164e2b9d923c2c1828ef29c4f0c6c7a74e238d161b1a710c4d10a15019603480649c3702f48b94d3186da34c2659c1b1196538567e683071f49384e07c802696730ddc59c4e0f878e48b26b6c1b31ad9342e2688d0b24b91a3e28488130d1e0bb2700c5b122950006000800b029537ee6c380268ea30dd41bc8a3a845708ac3a84df38f06082492e4def8a86448a6f6c02d00f117162e291aa8d6309d4163466386da1ac495545298a52198a083c529020d0b4e29482d2890714a424146e18a521b820dbc529036d36ce2948db2918314a446048c58a522312344c5290d1137ae29492089bd314a47464de78a5237b200fc529003d204629488109a8b14a46a2457f8a5215fa3d9c5290f65378629492a49bb714a4949415b8a52056a6e9c52924bd1e2e294878a8c4b14a43124dcd8a52447a0d0c5290341371e29491629b8314a488d4db78a5244626d8c5292239009e29480268b3314a42cc4c2f985e001a6d2c5290fc6180c0d04419806e1062674c73719d122961d688a48ddb01ac376414d8e72053231ec2311ca5127e2e4863c838f169c0e3417f8b42127a03fc17900fd02de0bf80b68d0f1a1c8e047358e861cd26cac3db222d118e09a846281ef14a467180f6981708ac6054d91806a39d203ac45500e907ee39d81fa9b1b03e46e349cd8e7a27326c4c4750f7d35c607e8d70857349a48b582b89b030c1431d91fe9ae30ac41654d6d846645ba6adc17d00f9354633684169a93148c40d88652455350e8f883e09a731cdc8f74d31845a38e2696c0e303b134960b581ee9a37136c27445b7845a1d042db4d15845a2182682c219058d33ae116917699d30ed48c84ce38b1a165c3054cd58c3208c486a4cd1a1a23f241829062999715149164cb98c420b1a37bc73d03b108de11b81ee8deb1bdc38286f48bb714a4336871b0bb613d2629c3a70746180c6294bfb97f628fc2a08bee99670f740f84ca78b7216842ec4ca38e461c5436146f38a8e1bca34fc69f07f5325e64b8e9d08aa42ea64bc44f089a3a8a2dbc5b710c1321622a908699033a542268e9898f7113c22d909698ef1d1411e4c6d850211ea625c45b208130d6133828497971a341b049b7806226da5ddd0891e0d2e0e38d87028d3b439c78e849521b914ae0d4853f078e1a721f7c3ef0e7214aa5c0cf0d09223c3a295c6190a552dbe76d8ec696d709bc1424af785920a7a556c23303da08440cd4aab8976130c54cc0f109612a362f2841695030e1402b4a738926431a0ebc1d723211bc67e09027054e3c2a368c6d10e6e1bc247dd0711df6124c83444cb817623ea16ec03d0b4e12448dc84ca825f04bc1c582dd22424652538c5a70ee1284e18488029393169c4e449b9a1c226e486d84951e35271e82c83052155270e2498f2a8ae300d42b849b98922125c79144ed85be0d741ad871b09d926de4e1807893131c6c38886c692ff1d14713497d8a3e34c249bc5bb1bb5165630d8b6a8b1714dc30a45298b1616543054103845e040a27cc52909f124d63bc884b0ad1248e7248e431c8123ae30c8b6a917705f428548b9842208240f84329a6421b7c1948702916f03ec88748af862e3eaa456c37d167107760ee833a915716bc30548a5914a0c5c27c48a5914a3d041808f34914b0bfc18c8fb0913b124c862488b92c2145c4b54887894e4c2a43dc5c90d2e34fa2b3c1a70a8a0ef4060856690f308ac29d8c0a90e7125c2498e1290ab17d42fb872c8faf169c3eb484f9f0a3cfc1828f548c8b13bc32284e690631bf427748278e8a1b2a3efc587104d1f163e2897c8cd70c3c3af46638cc619ac2cc47d7807a20c23e4cfe90d4e3faa3e2c96d06ce265a3dac1810a191eae2e4868b088d1e8635290108f2702740634791977e144c5dd47899f7e1a947e046458c8a10423afc5a712fd1d6e0be868b0a19035e0d480d68eab08ac29d85688ea31514891470f845e332a1f3c63b05f60f9a384c6970fbd1bb62e68271228e09ba359cc8511d518e625384408c0b129c22145818162181414f427984f2) (q (ReplayFast.packedGroup 6 0x3cda6d2cda51c9a116c7024ddf8e8a1cb26dfc3772431369678c8f1d08aa392a347c1f70d1d2b861bf8152949717dc37185988dcb1b94349859885374394845906721c60a6c805484f909e292c5708fea9b4336847e784511fad368622b844b1fb9364e14a802685cf0b9c1d586e70b31363e78f86a71e39362e78286a51e1111362268f791cc2113c7be444d9b16116c2268e5e9b17397422a8f769b070f841f486ff15ba47c26bfc6950d22166269dcce307f20a541cd8db70445349e0db85328c0318042af4d258e721cec5fb46bd8d6e1af42af4d239fd23f4c2268fda9a2f39c47f4845b1fa5344e34c855e9a1f17ec2cc4d07873602b43cb4cfd8736088a67dc6fb0dfe157a5bacb7506d22eda4cdc3d31335054e105821902a6065a46fc06911bd3396748907d08b241fa662ca33077a2e421f3c3e7198a434c35490ca998b1a9c35690cc989733146728c4b1cf93396226844f1d05325e30786d90b31239606080bf11c9315e64b8c57216533767958d3b1e350f9e84290830d4a41fa14dc6a70b3a0f9a052c0a518a60a6a66ac59f1859192e12c80b90c960d5c3ab8598996b096405c82231b821d32658d03d209612448284cad8426082c0f84ca98e361c443624c179952305c5134ca987920f1c5224ca58d2e1d5a64dca41078e2ed263cc047133d315e85f845b1d3d30c6842831b1eb1308e2d892e698431bf43214c1b896212fa40ac5b10c1514d635285351029305e1e98bb8982b014c2dc8cfa98230c4c7e64c038852034a600c5c704dd2fce462822297cf04d40134bcb822e0424111482b846a06c40f7454f8ce620aa0d0c54f03412a7654e8a7f15062ef61b580069117222c0034b73836e14c25b1c01d09b52d76059802696b34bac19b4b578b4a31725aacd7f13ad2d4e5e583610b7e179a5a6c7210a65133e2d284ce968b36c42854793806a1e4a290c521000d2b7632582ec959f0f8c69283e4819302740e7803301924c6c0a44ac1a26618d499c45218a42145c28a8b6294cb042c1114a4b909e0c6c181907694773b247de81cf1e6d275656e8ac91582144c56249c18a8e14e451e49af837206d401348df8a0e2d12068c0450316064421488df01a2077c32f448d815e12320b0c3f702f6088a0a9c15302c203da27cc4f91c2a3ce24bec1650ce60cea493c51313810e561ca913291bf338c214804502b6034246ec23b11b705f40cd48a18b4e31e243cc0f7058d215615e858080cf1674182860c80c7019c03182229023015422a8dec9017168c8ec47fb892225f23fac0ad04451f8e1c2819c8f5f0dd44084065844623143c54003800601923a8c0030ea1171600185c48f17000c51d475780062152132c00304c9132600184c88dab000c36a46a380061a8a3a7c003235110a600184288c9b000c32646438006190a3a6c00319b91cb600191008e4b000c893471f8006202a325c0030c951c5e00192708d13000c3c5413b800604ea33ec00316b9197e00191788b8f000c2e3463f800645f230ec0030fc517fe00187ae8b77000c3ab4009800600222afc0030e59088e00182228abb0f7c33c8d268ab71a2436345598006077c51d454f800617fc6d2440994ca10222a5c03500663cda096c1cd055604b2290cb4f0a262d32279c5bb0f3511de0d4887888df144c00342dd805e30c216dc33d256d091e017928322ea091a15cc4590fad091e0178d4a844300dc20e421d80420a8210bc8dd11b6144c46f420f80262dca0ffc2970751003e02080951199000e007800283f7096414241d5808205ba0e5c1cb17e50726279874e83871694182865e826311343af412f9c5e169c9118c7880eb18fc03a40e98b46474c63c40998c3a0ae203ac2a5025d017e6df8a2880230b6c4c6400f801e156c07480750382017c237809902ca070c00881310a76304c5678619079a2ef4392855b14da395c28985cf1ec23052008c1430ab22b4460c83cd0c3215642ad8c11035230645688bbf114208a40084099801e156404c89b080231fc43c781d503f6004204cc075001e156c29d89ae80eb18440e480e902be1bac0e480e9001e05ac03a81ff0132138468b8de51c3a00f42d3841f0ffa21042a5851f0441026600780e9039205ac03a81ff02ae1bac38f87170ab6157c381932d1c160eb40f583dd01322754177820f1a2633f4683867d1a1d083e10783051c5237c416e8e18841f326c6c78d8b1b06181c28f87fa83ff055c38f871709c61c0c71a8d171c160eb41ee809905de0c146c9407581d205a400785590aba1c944028f610cda382c896807483f7173c71241c981d2003c02f89e9149e18644908165038628a42ac8a4d04620f0486a40e9801e083c10b8be703de11dc0e48a4f0e3e11bc38b805f0c321cfc0748703075a003c0fd90d5145107ee0078231145103a62ad800f149604c4237854f0ca619e433681c314a2144c3408921043a07ec074927d0a4207fc3fa421d843a083c392836506d2285c8b283608393085c1078be703de017c2ad800f08ee14ec6098619048e07440e490d5177911de10b820f17ce07bc123805f001e156460c8a4d0c3207440e490d5177d11be00785590ab6102460e8c110a822932204c24314a614e452542478c223004107800f043a15642ae855f097611bc2358ce5033213bc3368804848714ec2a38c168387) (ReplayFast.packedGroup 6 0x2f1c2384e299c5211c26f4c0491bd1237e46f84b0a1eb083410d819ea1df082c8d64e158b82385214cc299058d110631388b701f6467221fcc61087e11042e48360a1d74c4431182c693434c1423c87ad017e2682871c62721c13f6e73884551fb5438607d82c6a1bb48c42cc50dba5d613a25e3c55f0b8a1a62330cbc708e1196e6bf835c822f0aa47cb40098212045c00441bf873e06fa2b9c6610ae6196a72ec16d1cb9362e6c58f0aa1a7108c01350b3a39211c26aec435097d2f1e25a844685830b046ae4a938c362f1a42cca930fdd0b861e4922c84c700bc65380530b72216442f91250ed2098c1708076a12f04f41d44c3198623eca84acb3505dd315e62b8994a11b2b042c09322a1132b740fb813509d1421e25b8ab8a0a341447e14d779aee3f4a77bcef7060a3c7a4ffc61b0c3227fa833c34b072e088a831c8a51f4f0c5c17e9068914b3f641808fa689f3229427c50319b7640c2828d0291b223c326f2c6fd0df23792820c9910a262662173ce21110506d60da82e6a05b093446246c38e4e1c643614cc58b0a475a2abc2ef0aae1a8a59ac1391669288e5118cc5205936867bc8610869f09241a780648f9b1c6c3e64d239b42348a1c7c749071d40be34686c28d8b1c9c38c86c49fc706cc8e64bbba1122eec7f184911e01409e2d787570df2182280cc5a1247a441a300c7570c0117f62fe8486935b26b476350179b4e191c787c13d02723c3c17546018cda49522fec5fd0c01404665385a1260d40361e983c7168d26b64d68bde826f04dc0ea4141826a0502804c3f70d1a1d5a7f9c6110e8a3de43614fe3a1123bfa7efd009201a12547704fd58e1647ea565cacb155d3f463a287029bcb0fdc6f24fcf8f12037484786a521213e0e79481cd1f053eb62078cf49f5726b44d84aed95da24e2447c71b0e221b0a15dc4bb096240d444782ba9ef316bc37e8ed58eae182a768c5c70b3134ae2078cfa938743d44e190e2985730ac6958fd5092a3b32695c49109263b52615ced11fa2125c7f1453588b614d2096c315025915c615385709407280c69543d198560f42501c3c11405090e2a282428d63189c3584eb787a6479275ac46d1845127e034849e9d4702340438ce3004d171e12c85c683af089c0eb47b187921ec2265c3c709950ca61ed8328978f15145e34bc58466467a5bec315062e3d9a3c8c79117852dd618b83011f59263e5e285471451162e4c98983132a253c2c5898e96c32dd41b38b7c82633ef48469095026242b2216c42d132925ee4ca896b06ce25ea4bac96106ce25d20dbc1b704452cd609e8222944300840dc8b608c3f288430f8b4107722e3a30fc61f07862cd2510ca310c3e28823cac7951ede3f1c18190609c3f36c42864ccfa1f23f9c8758c6b1d69315e75b898a8277139c09d80e4946f150c2a28a3694cb00144398ddc935b267428889ac928f333c4a3411d823a29925facaaf1ef22fd2372c6e50abd25f654a897d15052af61dd8e1e87a33a8c1e88abc8ce319c455b444d8f0e113418a8c569f3f0cdc1ed82f0954726e456a8ab113d22a8c1f34489815e12227bec0cb019a009a4a4c949127123060c288c0927f24fc4a14f7993ce0f0c5424f7785be32424bec3cb13bd0e0e1c1897c95d712dc5754aed896e250a338c67115d925264a483cb12292b2e56583cb13cd3a8e1e283c313ed24fe49d8511127d3a7e75184511d3d350e8b389d497f7350c1f44b5f864a0d6a545cb5f128d171e05c85c688df2a3c2378a8a97eb2abc41e8ac483c7078c5e54a458b8a3852415c82b07c527065fd89c1148a14ec5fa4b4d842a2d327aac2a71cf13d4e76a82a91f3d3bbe15582a51ddd3d3e83f8fbb05563c1250ac21101663702502cc2b140a0f2450a4d59a57a356279fc3bd140928761d883c71439368e6d18d57054a33fa501c3b1078e280a79dcefd1f660a9c80b4f13a05e3c4c1538fc885a30b446ee4f2387ee37040138223027a0d8a776cfdf1e463bb41528ed29e470aa41558f9c9e3341fc78282a9204135666808ca1054e35620dbc1b709193a3619c927705e12eb62d792b1175a1af26dfc2df1b7d2f8e29f853b17bd2f6e5ed8f1917c506060c08e8c970b41345c28f289e43406477f82a71f693c662898bde9e1f0fd41114e3589be066263ec02f18f938a6034817d088d36de2d38c0e977310ec0134baf9b6e009c004819a8993180c14e439d89920fdc1ce839b1c6913261fb829d0992180c7144b9b97be48b45d74b8997362ee41df8b8897370f241d88b9a9dbf26a44ba836b131530ae1e083cd079e28da5d6c6fb0bee183a591cc3b18562eb430a8b22972f2f745858bdf175e47d45cb4edb940e15145a74ec7975e12dc5ef4eb78a2e266274ec50109cd3a5605682a09d1b13542854e7d8b52182a73acbe90445292e52583aa9cc3029c25843e58b524b1c43e86ff0df61d3a14bc29707c91b9e39187150d8d1b8e37186e705a5397e393821b0a1d39760ac802699fb33f42644e538bf2379a27ec727043613f402c4e4d8eae1822460c0cb11810e76301839c9867275c4d3851713a11ba63748c329c8716bc3ef86089c7b06d41118139075538d61118e2986a6157a70ec003088d0e761ce829c9c333cac3538f2c9c2b000c2224e05979610a40df4df18b8e1d326f2cd7f0abd0c1e7e08fa3060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c04682cb057e2cd46c9909486c73374165434f87ee1b7c1cf9265044502ae24680ab05a905d6777815f0c220d8c77781e5008a36f491a923311222f641b18eef008a267c9198e0b0c220d3c0f28045246a034c050889102ea338c4998f7500ca13941c3895b1b46300c2818c1a9eeb2d446de84db09c90d3e1b18eef008a382c308899f098e26f488181e5008a36f406980a1112205d41c383f7069e21e41654eef8c224c941b18dbd09de16c470080470c462f6261dc5b109dd0d8e0fa815f06c530c67778f1296bb3ea418b8c2a86c7184499282cb03ea18447058ce316ba0e1c138910d213a22445c182c706c626f409a8295097e43dc0b48026982312dc4b54b5d859607d47058611221a42744488b8313b629744ad8abf2206258c5ae82c721d646842d88bba96bb055c0b48ce304e609d413482bd118a009c85c85f90c1616c45ae4b4f84ce31825a0d0eb05952be67e4831121a12bce57c8af3169e2d0218cc31916fb3dd45be8c111e712df6186830b1e810c666188b7d1f820c6479b4085810a009a372c7130dc929a6534853f1875442e25f8467096143e649682f0a1ef021c13581831b19439e87c8fb2a1bb442c8404a638a8a14dc5314f75861e0c241888f7496bb338c5ae8470a1b309d48e5826ea19b3f3c01150c786ba0d6c483c713120d430e3918878a18311c42598446a13f427c84d50ada15e429c35290ac9c5309d46304a119c52067a174cb3505d125565088954a0bf417c86383051f89372e00b80491b9542e60d780b2a07b0fdc1a68756941b260429b854514192496492891e9f4f40f42614f23a4620a4c103821303720d340368f22983f1d1c7f240c9892a0322603c46110252f6667184611f4e12fa5e1cbd91d71244e4898bc3183e33ac603503d88c2306a7f5c1e703c2197a797c0351fd5313e00b8c4e838f3cbc0e38fd90b3a3f5a77bc3f505d123ee4d8851713690c5e18b82fd11f501961fb818700c93a1e27c8a069b9300bc0394d33981234cc0034c3d89ca303426d4c1d8fae3bda5d8cead060a3a1a4abca270a7e2ec24aacc1d0a7e30f2327c95712aa25621d4c2e90c9e0ea23a7c6f90dfa1d3a606cdc909dd2cce6068c18940f281c5994edba172124c8614cf98e7218c24aac51312a929ce6dd889d94e61a9478a889d217529ce53990bc99eb40f4352903a851b0e2c1464ba38d4a3ab252cc7d7083a3f8452c8f9c969f16545a148a5914a22ba5a4cd8510fa16bc2088cf509612cce5a48b3d169e3b6c646400999f2002488d4a0796662cf41d98a06946f48147678d28931f28dc4c74a3d8a6e151451e44af895e11c25cec14f0c36187e30c8b148bdf187c5d187910a2617bc5ce50b3982e11c25f5c4b32165249649485111249088677a8fc7006e3bd47e3822110021dd4063889f17d5202640481f709cd3ea67d48ef51f8e124c539830520bd3e9e70984b09ccf15e42c54e499c92157a709c0f51c25305e3ab8dfd0abd22967d38fa9114a0c0660b83011f5e14d47334fa78fae3e9c7e342579102169412b92b903853e9e3eb8fa696db14dc4c94af9896e2db47088af8a16b3b2c3eb8f0c97071c4c5c14de79bce0662847c4bd047a12ea7bfcf7f26594186002805908b2115c641505d87420c5c3c350558c36053a815c6e50a1929ce5398f169c93171c31442b99e223b2c72482b91e19403e2668fc29b6302cc6d8457180a615c2096c09b01fa04b2718c6a51c612d7625f8437095e129c5ae4c17982e3b623d0c7a1201d3fae2dc8c5c9fcb371c3814fc79f86417418290bc9e5f071c2d285a121d1200e61588811006095c2d0869c9e1f3f243eb90b89d27125424b90b49cc321644304e118c3641526b4d0e71e5e124c87b4cdda1c612fa669d09d16ea0d8a668d11305da05dc0cc4b7583ea468c4de452d96ea334209fc13f0a59320605e810098f73b042498f6c8443071c1104c1789263f925f5c09d20552dd65ba8fed05fa41e2457cbeb182e0c044574c17a0ee0bf47f54beba19a41841828fc68dcb1c6c39187270dc912362fc848c89573c3c17641b78bf212ac0db4b618b8a1662595cfc91e72073c76546d585be36fc38d83a48c07079460143a197d6430486c845521d1087630183a1043a1b52338c671169d287650e8e11145119c65fc836d17650f4e1e9867093371aa43568f3287a7266c5ea83d31461266e1e483c714d500ee01d80311cb51fd65b0899a815302a43fa499b9336001a0a9c153058d266e595836b167919f633e90dc9213334c67e46b38d66242248ec99b1ad224724cdc3c713352e2e66e8b8b1ca2115c7254b8b88b2117478e4acb982e2b2a472cb8b18f63202359c8e50d6525d64ba898a8ddf1cdc3774d69879224ba642c98b1ad226a25cfc0a11cc12e2e8478c851d25285610c8a14815702ac11149d392d6274c4ca4b03960629b45cf4b0396060a245c54ab5896e017a458cab314ea22c455a4489a34a4c8c24449d386da274a4c8c98b132a14444c84f9f9f3e0cea88dcd5319f11ed617892eb0f69446622d87d69f6b415c7da83052121254e19a8953067513ae26984eaa22f422c2a98fbaa0fb41f42a98fb2a22315b4308509fa13e1a9485045fd89a214042fe510f85de13e2880c8bf01a9110e3a38610887f110c21f50f98fae41f2206c40d21f13a9622e8ea4a1f3) (ReplayFast.packedGroup 6 0xa9c826441d9f224c147384261838e26e4615841d0d3a3f7c2dc82610f5a449441b879d0a32441c67a86a51e79107620e87d70ffa20d428c867d0d4a370c6b4467d99620a9c79884911e4d064e13f827106f215b40af81928cbb1124516867d12c517f61fc85f9094e4be444385fd1132006c6d54577a2b6317c3fe87f910c644d42bb8fef25663eba2bbc5d90aee16e432e8f94940b40345024e3b98ea1a647bc4e318dfe382c311860b2622136c2fc8b510ec60f82702c6110cf20e0475e800e979b0f248fd4add9dee2b72301c0d5008a180a5b0c75716c12dde0f0816e8ec71ba41a687628fab2c145c78b77179a2f246aa87d5254536ee6a38e429b63464c87780b29b473f3c0034d939d723a2c1828e709b1b3cb477c83051da529ae25f8a5f841648d2507c5c704dd23b65068a0e8a7b443447644098b9a11c2121c24308122934535853d14bd35fe77a849520bd2be675090b7200e36ec94c430da1ba2be418683091fd9343e608850a98f729845334a2f946214dc51749a38ed2002c03c4955a14e3c1424b908a8dcb31ec7b44559842a1562244c6e513450f3e93783188487090c4aa41b587ae1222012c02503690eee1e783ba85331cdc8aa40f381e60a62358c0fb0d612f9e1268be68497092c6874aa3882e2a8a6a1cd431515046608c8e04996b092465a464b849a192a2acc2070ab11d461fb87509a0b0f6c7bb42c199ba3c5a10ec2c104391b7636e8f0c99bb40cc1538fcc99231ab43548f3305563fba171c2e31afe0d843128d049863186458e4c1f98623d4c7894c11842208646d841d39006074c0e88ebe974739947354b95a10e2ba250cca75096e29ea1dbc3cd14060edc50c4b3f93b62b3610c92729513099c43c4a4384e2438c1654965802a290a1e7c3c1076e0f3c5ca48eda172055e0b48157004d234e176909705d5200e7ac9081039e3bf23d9c7b3079a0f0c55b47b393e20f0451840b193a625b44758964801f003c6a380b08f1728748a44117822e3cea2ffc9e513e227cc31e88e0822f0aac08b44ad8a7e27c210bc2ab1dd20a942488eea816318440588ce3229a31d42d48217183e12fa10bc46701bb22dc16540b1895a18440588c0309664cb46718c75042e1d1c79f800f05e6112416582b10bfe09f413880d50e8e1c0c36f80dd0cfa287481886dd1f86401485d90bd110238c236ec75f1d9639ac7c689a11f9519f60e38c2b1372220412a875f0cf9037606a80dd1562452456988ed19d62b3206ecc2b100626e406e867d8f3a1e7c34e8fdf224a44d49828ba3194d17fe1658747066a04d438192350e36471c10489da895b184499280b1842e003c25680b0895f167471d44ad809220547928159047f17e45ec40b1897e085c007823f010e11a4058442b8bf6324490940b199c602c472e423f885612b425f8217001e11c42578435086e382c11f8ce305960fe413285ff21c602b472e45ff99c609c44a981b91cb910ae25f8217001e338c87b837508560cd40208469026a02c401344ad842e05ac00740b1859609cc45b862701624382215c3751b450c5e93d8e8c842f184410b8c7519c613bc2d88c1e842f0c5c10b800f06ea0ce42d8860b0bf24c44311800f0c223e9c109892d21b50d3e6de80d5098e0bc218bc4bf001e0ce410b837518ea184470582cb04fe09f413883f921c6189c23884350d3220c410ec21d0abd0c06165827119b9085e19d800e811b1d1c381400f811a18442b6800e82eb2a0c54889df08562a22007c08d001e0de46c9809502ea0b2c13f827103270fe40c68e0b0c22338c0b1815501ee17fc87585b103261c5425f88791b1a0c02007c00f011a02540038d9302ea382c3088ce3042e29748c990ef235e306c1f387b3229a442a10bc08d012a43bc7e44193895a1c6c36e84bf22be30f2046cd9302ea003c06a8c751c161844671808d0e8e48d43818c1f180612cc79f82091706303427286df0b524cb426d89bd03260e1c32c82ca8327001c1af83e712b6280c5dd8b3e811b003c0468365070e3dd46178192811b003c003893302ea0354224808d12b6258c46980bf1b1611ac15f41939822257a046c1750596099c1fb823f1c1618441b18b83262217ec1ae85a90119003e10b86110ada085c0ba8d93001e0254165827f04e2064c2d880490c464c440aa887883270fe46c9818d0326338c25f84af1b1a438c1118301815a374a10bcd9302ea31d4705861119c6085c3a38703183e300c79f84e5181a1b7c2d4800f026e136c4de8471070e19643768708842f364c0ba800f04fa05d46c9800f070e18441658271042e16c402490eb119a2e0c92b421782ea364c007827104fe0b2c1c383f7047e035430886eb08e212fc7cc84af21c6129c3c585fb002a1e5c1a788af042e20145f280bf1f520c5c1808ecc869f0d2c1a7400f9c16184488189bd026a29740078da30b524c4433e91a50e2608444ed82ca9c3b465c238922f1c393f261658267050a16a487544ad88e212fc2568435178d3dd67cc84be9e7f16c47f24eef85da0bac09e91a49b27364c2774da3850a2d0613382ca8cfb4c443118c751c16338c177864b0cfa084c5a04d938b62182c2fc862318ea18446718c1f059612fc07d8fa69837280c5988f3f1505300e3a391c4950f02ec54348e3817e238a15fceff0ebe3b22046cce3050a)) (q (ReplayFast.packedGroup 6 0x1d642538b5c80cb3bb41db8d59183e3e2c055851916ba019477a84af19b905de0e380fd085646f415d875902ee286c12b42bb9dda0edc60f8f8b1ade072c35282c0853b347c0b2808f04720fa41f0918f0dfe1bec1fa84e5021e0aec51083a31b0e0a721d1c501182d08863c5822084af279c5648ac51586349423b41779716095c0bb845708b223b20bbc17705d339b422e8fd684af35dc4e48d16836f0c1412b406d84fe01b425a808f036e11c463a85fb088e006c57b42bb87c20fd467e41b780da12d4072808f08e231d4223801b261618443758e0b089205941b2883b070a0b2488982bb237a06dc3ef800500b20b44439878b0f2106de07e82e9036e11ba174ceed076e1e447d48a73000d0aee1f0918f02f106de45788a50bde08820bcc6e9187905de6248bb108ba40ea036c0e502c605541c2827f04e20b2441d8177031a059404782390576043c671806d004e12ec0bc8581015a12c439585ba82f312ec67183650c22382c88991bd02f206dc8308059143635644ea42bb81ca058c0b283e107ea05dc0c6823904e2043c03685bb03720a766718dd282ef0394902816506ca023c41d8385059209fc0bb84bb094e18447059113085646f40bcc1790f160edc5128729143627542ea89c282f335bc57c8bdb140e27547d48d590fbd05de11c80e5070a20ec087816302ca023c1f083f50b7606f43ef8e0b187904ee64d8ac681cb0dfc4208239033205ec0bb84ff245e023c164827f02f204ec25a8e1d0b1e0a741d380e4827705e411c819905920e14420817b02ee465c90684ff245e023c40e813b01ca1d2c1d382e9099234dc15d413b8b0204ea15dca45057504ee8f6813a82f308e40cc827f05920e14047804b1082338c0bd817902ee465c27f922f06ca0ea46f383a3089a31d487f444d8c72113477683b70bfa18443ef92351d0d11363ac844d155e2b1c53b89e71436489a420c37f047206640bd9197241a13fc917808f07d20f8427386df03ee2fec16485810a6604ea41bc10f04451f7e7218e0b1c751b5e38d8711204d0ede1db8c1a811f047c08d808f0472067c36b846b0842108c14282490dc114b62d086ad1135051e29681468daf023c36b875d00fe450c2c285ad02f60b245b546d7811e06722c8c5910b12179c5b546ab9c2a0e4e902828481231b5c1c9408f811e046c048867d82be2f1232ec59d0cb914b642088ed08a622620a3cbc3028e20dc7f441478cfa0c14745845520d50246355816302aa338c6ed81650472024423185bb0fbe11840ca818d107609c49108d8703722f9a048c9130d561f7c210816509be05540b18091097206540c6811b096a11840a388bb19c60d9411c838504e211bc6c38027112614649888c1e828f22ec08d8195031a22bc2968ce306ca08e41c282711b0e009c449932d141a051c289841c941b1ecc6bf89809127224c3908b728f231e445ce8b3292271aac3ef816502c608e41f083f5021e11842dd81b9122512b657184ad15a126065df8c1922da301228cca0d0a322602489c195031a338c6e9827100d906fe05681be91db330475d48999fba43c4182906c9083114422e867d1d120c147594837860a41d241ad07321f60c147f347df8d56058c8fc47d18b62182c3118c7523f217e400992628f9f28fc5d9852b17dd15362a68c188f5b16c43d0c61118ea3f92355c11b0d550ea61d48cd08d57338c11c811f03321aac21084230dc111be541846f096e2a3a355c239023e06649068179245e1aaa3acca9113be2a145418a6f000e186c2ea82291c711b8630593111ca51aae2d886110c16188c63a92350bf249fa347c6111c164c4487c46878b624c4233ecfdb08ba1144737422b8c3608aa32ec6a50cad02462718091023e0672048c385012117f674f845d08a642fa048c37f01221f7c40a40918cce19b404884e30b6608e497384ff241a48bc8cb81611c7515c656d8ab722da2ba2048c09109c62a046dd409189c619b433380908a7f14fc61c40918122483411c919702c248bc27f8e3a8a9b30fc5e88ae91872299c6cc852a8a3323b429f8b66890b14fc5e78c25045245da20ec56114c617aa0a3c41d028e292220ec5450a6e295a1fec56100be1514517431d89a21b8468942cda672423489942618042135470f425f90261a3a0f3c48516a1000e13e800283273b841538ff480074b7c13f827108e2184400185af0dfa1be433385c504960b2c87590e314d5000e308827f08e209c467182cb00061d1465186870eb2176c8f09171058e4be47e88d0723da30f2032d0631f8d000e30884e509de0b2c1fc82b104fe11c41388e0506ca338c0078e0b0dfe17f40c9838704be2d440f081691b66079c61e800300c9097e19e84ef001e197451683ad1c1630342728143038e1bac238844907c205bc31a8029187a13c43848697086a0b341ca8cfb097e184c2b0826104be0c7448987a119ea0ff43528fd71e3a15c475543fda1be3c7c7568fd9013a0a9c029856e863b3aa481c8fd31e3615c4805425fa2b61fdc3fe9125106a097c20e831d0a31097e1fe85530a9a0a9c7fd825f1d051536728825f1dc90ff67c98e7304bf014c12f431d883a12bc355831d0fa21f3c43587ed0c620ff45e0441da2b61ff442087f7224a296420e867d0a9a1eb415380bb1ff236dc74047ad9dc64c14727467d9e52) (ReplayFast.packedGroup 6 0x342c0ba469d9aea2e2c77484970f15064e50e81928c330cac1908611085646f41b2806509be47e440a85830a5e12d423086ab0c3214243c5868f9542289429b89268a9b1e2c5118a250baa11ba27dc3ef06560c8430887e7059210ac8de806506ca2e0c27d87df096a2f94685869c89f7019454587de8753288c1d488eb1541117e22f84fb1f05117e7b78f11039e432220ac73f15dd0fbe13f806c8693186c86a431f80ca26c218bceed0aad064e828819316de282c73542e590fa16c409193131495064e1728c5f032636447578e7a85cb317c0c98eaf1c9501a60348188825f1244097406d89de0c5c1728ce30fce0d9420a85b1102a3c9470593110bee17e418f88d306f60d2481e834b05921cbc087811b024207d484a863500da11842118f2280db019425d8a99084e0fbc5458c571116307c1e0806c87df01946bd8af308be307c1f78f8b0f660f041fe445f97ea28645ca867d0c36117a18fc5b126220c5c17287e700ca13e418f837b04e2046c4998709185e3bb218fcc750c2216c4032829d070d0c5e1728611021e048418b837506722cd48e388310e050c5e308840f05ca0ce41ba8ce30fce16c4705931104e2043c164811b02420c5c59a82f10d1e0c7c10881b90a9a11846c390d28a9b12ec2a687d08b073bb43ef454d902a17e425d8a99084e01946bd85f70b624c4420a838106ca2074397854d1516315c60f84030fde21ac03683c712420ef420e85830c5d01b67c5806d077a10742c1c5d5147a1f3a036c0650bd601b42ea89b28a9b01946bd838106ca1f7c60f83ef1f1615341de841d0b0618bc4308869101a255a2a6c06512422ad439443ef80ca0fbc1de841d0f22175425b87ce87df3b1c55a85eb0baa15321cec23112bd0b96090810f04e20b243f386111c16338c37f86fb07de0dd441584b517520b9467d839d0e120d4c111883b0ec60f840d981ad22f51d8e3848e3d0ec645ea41dc611096a2ea467d835304461bfc1ce83750b62118400f883b0846231241dc6110df60f8471e8e3109d120ae30886ff0976480440a8ca50fa10fbe3088ce30242043c138811b05921f9c03283ef070e20ac25a8ba919f61a2c2778e0b0c221bec2d88461262220ec8e681b3035a346a41dc423107520ae30886ff00ca0e1c25d882b240120ee1f084ab17f638f451082111bf520ae8f087d087df18446718c751c160484087811b05920eb43f3836507020f7c1ed8d2b0cfe1a6441584ef096a484c40a84610bf220f41088e2100ca35ec35586191082399c591883b17922e3c1f78bce908301944c0922d131918660328d7b108201944908981131a44ac913853b0c322c6a420c48513fe4354517483d8446108c608483ba2da435430d8b1c905731d470586111a561a6420786fb0dfe12ec900881d902a17e454c83a309d11f9e26486108fbf0d942ab4791931617544cc4787a3c224fa3acc9f114da27923a5c82b07d1117e2ea86330fce117a394c3c7177d155e0328aec85cb0d2c59a855705ca39d2370c06512d615e44af456b8c2a29b42b5924b11611aae03289b30a9a0ef4733469d927a185473385451229185653d8adb15c612b430a8aa68cfb2bac55d464989724bea29fccf11571107620e8a68877b31ec530853e87530ea41de8a1f076228aa1dec3bd078e2e3231cc54509590ae650183b70572306a242c545090917f649c8c8d128517be646898c8b7712d42388c75088d164628085c90c921a62290c065107a263227fca350bb1056e0ad819a899b279c5638a77244e2aba264c7470479129e2e284448917116422b8e7288ef1c24948844688df35a46e1869c889b1be437e8bc6883f0924035802687671bfc1d94409976a29b45fb43b9815e122a1d9c25901721d5c16243a9956627ac1d98aa4858b1bfc37d8cfb058a39221cfc73f18150a766718dc71fa1095e51f8a6d144d02b6056839f26324252032c11f023619f40324239887a204a110c3d10771067e50d91af1595042e1b3836d170d03be5de8b2c81db1d34142408f9cf6465475340738062107c8ba807280ff30240a3852080cb046c0328ce300fe086407680ef1ba6042c8df407f823e019411c919302c201940ce81630472067c1108ce300fe023c1649111075212d414e82568753067c0ce8163081243d48b391930d560ea2204cce30b5e1b821d4cce3033a058c0b283a9082e178c37043a98752440c20485211e9e3bb43fa85fb08564a046044409953a1d621dcca0512f90ea62c88a5c874f09d45a942bb9836417450d4221823e34bc110806504720b241f483e107ea1b7c37f8ce3033a058c0aa8ddb044605846f88285053b16a43704257942210241424221823e01948c940e58f0e312c1538da480cb047c11c881d00c901b65cd8a3917c62f72032c27f01ca0634047816500da347c07e883b070a0b241389113053a338c03285af24b61bf4270902b085617e4149822104ae306c50182b9953e0ee44f242579ade0ae47878e9314f22ac4569922713d108861db8b6f183e3e2c6b7817703963a4c1538fc319aa2e8a0e5c923099a3c320bbce79099a40a20bacb97039628f469287ce80cb03940c6816500da20ec1c282c904e2347c889829d02860d94308842b237a1bac047823901fa13945c184d1234e01940bb8449096a4cb40ba8b5d044105de30884bb02ee))) (q (q (ReplayFast.packedGroup 6 0x10cc90789f0865f24540be806f00ca238469789df065e27d41c2868b10ba4a5c92e89f107a327941e8928911510cbe19789f2871b27c41bcc51706ed0cbe2ea837913e2145c19743798e7224540378d2f13be0194470856d10ba27dc1b283790caa27844f28683110a3452167c9150eb61a2c03c88b30e8a176c217872d0abe277c0fb89e107ea27944f18a0307c20b3c6be437793e60cbe19789f5122a0194470822f186e212c43588450ac227942ff875906da0dac1d689df13c20ddc31789e313ca0dac4f0836507da45a439f8551122a019447085cf0baa1a844f38095186a277430d9187071a214a1bbc91506ee462c276826713b90df66a389e6865f245403288e1045e30dc42887f30e7e158419789e113ca17fc8c88367075a0e0c4ef432f8e7e1a341be891500ca23844f2832f23210df6346891506fa4a5a197c9e5122a019447089f7044233a46df89e2840710fc4094103a22a277203cc9f3086227d408189e70c261c8c319886f10420cbc470891500f2080c29189ed084e469a218c43113e2483c48a443193e61c8c2529297086112961c2891488632454309806511c208bc2b14103922a1c5408191b513e1040e0818915086227ac03284a511c110c624e810300f22384197c0651229040e4fa8ce1122901e64f5862713ba03844f986130e46245419789f1045e31bc03c89e702062da43bc89ed10960fce289870e865f189c4ee89f30c261c8c2598ced13ce27b428a86330baa1ef4434825910fe05341b2920b13c227344f24079922a27ac31389dd01c227cc3098723045e31bc4f38b6913da144c387832f1092211442585d1105a45a43bc83f3020a0964029802b00f222343b089e1227e10c490d44a581c6159425289148acb24544f284b706da351c4ef44a58e76184c391851313da469c21384a510362194309863113e5158e4fb8def13d10b062fc88aa829f2e2c6b782c105560aa40a7845d1f41155e233931c8a9b42446c09056846326c4118898c8a4301944e844fb800a327467f8df71aad12a62d285a7212111d601a8b568897422c4e48fba8857327424b8db4882b422c62f8fba87ff067411d8de887f713446f987830e3632f21f7c035220d0e46017839084c74b7c131439d8baa2892131c27f04fa2e94131434388b20d0a1c4c0d506f718441a9d32509850d0e2258eb084c7098c0018343097e20542fc846101b90d0e13183218006205430887470bf63c9414f878284c7130c13184bd064218443a38f25102a17e43ab923509d2082c3e8850109610c86277826384c605ac06a42c19ade2e2c1558d1684c70e04131832b001e130a131c32b04c6184491a8891053f082c4df426387020cac19082f30c2210ac1588271264a300c3a3800f037240d438186df04a2286c35986dd216909462a68d6e837301248fc41798bf6484c14f81b90e9905c6491814f97460aac7aa402580be05e4012861100d3223c7e8402580be05e430886ff23c20d941f7805f070205e41d680650396184437f8c7506f6009411a82c903c2043c111817123ee1bec1ee874d0e2e053c13182512426382c52e806901ca3fcc33f82c1135a0d4c4c88e0907f61fb43e9838920aa2dec1a18b9887132bfc57e8d5516190d4e6c68835092e35da160c06512c1098e11a81e1044612d4238849f2165094603287870aad053e9098e0b14ba184434d806509be205402491f723c220a42fc91f9089212d4160834b04a2098c1a98e6700ca14dc2b1856513260ffc3f49169029e309c5d38e55163d053e8b6814f0c362c6a1a9c06507120d4c5d58c2918722c841448d8887132f3c3ea847517910d4e8b689ba84c7363441a8495208a0a9c7f0425180ca260413185ef131a15941fd87ef10d609445d08c1323ea2c62128c14f04a2186c58a4263896e364c5818bc11f3a3fe4131904e86970194370896312d614dc4b442c180ca0c7c2b885fd00ca14dc5b68ad922da2b920bcc5e30d721b0476a402580be0e041f7806512ca0dec3088e0b18ea0f8437f8a5d23c20094164926b02f100960328815009216c42fd802502dd072e0f5800883271cec20a417780ca2bcc057c39d12d5017e13f805e811f338c0ab405f815e382c308811b00ca0e1c1a9805f046a09c45c18cd280bf0fbc057812100ca0e1c08787510092071c014827112ca0b2493583530fce382c308811b06ca03f40bb834b212a0e2499180ab011e2dbc60f805f185611bc10b8e930395017e60f85190bd6064c3d983c100bd064e7c582c10d4a064a047c0fd063e30ac23791070f3a44bc25484490fae3f7c366808e895301945458bf5172a175433e417781fa1c248de84a916de0edc7c5817703960a9c8078e6a895301945f2855686a702bc03283870fce0fbc705861102360d9437f86fb021e0b2409084fb03c20f7411189bd030e0d4c67d8c171e4a2ea425484b523da35ac2ab89b900fe2e5a27dc3ef015e01941c381210592043c1388e0b12ca0f843a8926b20ce1ba4024870918790c7e032893c8327148418f41898abe0d4460040af87de05ac1f7832b09f61844190811b059210ac1388b6f024246f43f3815919c605b46ed837505e6019407e8b83183e18640e385830d3a064c0ba84b508e219a444380af265a006c1118d0b031119a660f846f185616e44408217113a19a20bac0651106) (ReplayFast.packedGroup 6 0x96405c80ab097212d423890d90c22472468281870d2e3b3c90982231a5604fc0d18ec3028605d45b2817900660c7c4a286150c722eec237873f04a32b9c605417982ea105c60f809307ce32445dd878a82eb3bb455140ab8242184491a80890c2216a408f8221050a096405c82c90242046c2d7841700ca01fc2d88587097602ac0bc92e91a52481468286971a560942055c40f0b520a1412c80b9059216bc20b80650b0a05d40768d291dbe084454c802305ce02aa0bac5af0b52105c03285871a0a484c50d84cd04ae220c34b81751a56307a12bcd7b0812095c4a892270b2a2eca0bcc5a9050a096405c85af082e16c42c28c091a8635ac0bc80e4844308843084277927e3eac060892484cb2adc5df80c11461088608f85af004a1c6439087030b5e02242d88ebc83cf019401281b387ee1b0c1c3408980ca03f403f85b10b5e16a42c485850236043c090811f06fa13bc272820f12ca0224164828504de49ac0d983e907c21bec37f81d9187a0e8c40941d9837a1ba41aa82228367019403f85b10b5e13bc4b2811f0236048404482c924d6083c07e837d021e16a42c48585021a088491a8b830366342c9918661088a0aea0d9c5af02cf059c60f830d1265059e28c87b307fa04761e183c10065043620b806509de083c27283e7000e0c348819095059a4c8c12f8649012710742f5408980ca03f408d808880ff01fc30840898b5e0df4040c11f004901fe2d885af09de4c941bc81d9046a01942d785a90b1a162403f8211042a06bc0d881b3023e07845c184f500be02045ba910306be256c1a5408182ce1ebc4a9407fa64a0de40ec823500ca03f42d885af0b5216342c481f307ba0f7c37f89bd06fa01fc040902f00be024c0448277023a12ec6e0870903ce30f2040c065070e13d4345802501020434132407f83b203f40328379046a07cc1ef837d07ba16244de93250b6216bc2d48417046a01942c2838d228e043c08f822303060a143309205110601fc6428022871b08d42c2811f01db0b24076437d8b6216bc2d483f7000a1b0c95e895b070e10ac27d4379823607621bbc72310f612c20ecc5b103b2000c1bd432f981a3a8a0ecc5af0b52105c2d885890c224c9426184bf001e1bec37f81d9050a11c496f82cb04d210d412ec2670819076630885af0b52105c99284c3001e0f7425f807904e6040e22082ca81f30b2c6de887881bf07d422f803280fb0a1401282ca80f311a42614033820627d403e89f313ca01e448a806511c2097407c89df02ca0674197803306d627846a38b3913ce08ec1c640338e8208b443081d90fda1fc407080df10fe1dec0808e391eca09cc38686170066400c7df8b570d5d0cbe08189f513e624542ea837c81f3097408189f500fa27944f98741122a0194470822d00f20db44308d2d0fe227ac426832f0baa279c2598057012a27c42ff89e9232603e435284a30e363a6c59789ee865f08b41b688610fe21dec08087ed10fe1d040ec80df01c23a6469882730e1a185c8018fbf08ea1aba12ec10313ea27944f9891500ca238411685cf04ba277c1b68e6084bb245403e816505020672081c9f313ca01e448a806511c2097408185cf0efa27742f089e106ce277c1408d2e820709744f9807d13ca1d0448a806511c208b403c847b082e277c3368367044227848c885e10fe21dec081425d922a019447089e513e608b443087ef10d60974167c5cf0c5d097648a806511c201e44f289f30e82076406f822d10c21fc43bd8843020201f423d84170cda153c1108e912106025413989e71ffe3ecc2e98f2e80fb01f425289f480fb245403288e113ca08b44f9836510c21fc4426874100f209744f8807d06f234b44f689e713d605f421a8e2113d2128c4f7425d84ba46d448a425d86ca2454197891500ca23844f2822d13e621843f7886b04ba279c2ea862e84bb1c4c07c825d13e103e64f289f30e82245403288e100f201f41bc8d2d13da279c5b489ea80f301e44f6891500de03e49069197059e27c411d816113c21a142b689f7033a0d9403288e113ca08b41bb89f51a5e277c331851504ba279a1bbc91500de03e43f142cf922a01bc07c819d00f20ddc4f640f980f227b448a82cf01f227c41bbc07d065d03e6167891502ca277c03c89ed00ca23842b689f706ee279c1c280f913e90dde167836504b90cbe1c289f484bb27cc48a806511c22794259822d04ba27aa167c915059e44444f842cf922a01bc8c9816513be01e44f6806511c20b3c03e89f50bca2a348cd866d09c214c41e842cf93ce14441bb40f98a2a23fc4f2407d8a260dda03cc9f300fa27d419789e7122a01bc03288e1059e1c9c34b89e1085e459c917836500f227ac07c84270a46208c3f983ec81f30cbc4f3807d13ea0b3c34b89e1085e2454037922f22ce019445d84df000501e648a817d00f222cc21a80f91c4212c4246913a885f1ce448a817d00ca238411d89e513e20dac2bc8d150fde10bc4f584351c4227bc29b89e8885f21ac91542cf865e279c48a817d00de0194470915f234e27ac213852310461fcc167819d06ca0fb668a89e4859f24548d3842700ca238419789e702fa457c4f5852310461fcc03e89f502ca277c4f2836d1a2901f619789e7122a05f403288e100fa0b3c3459237084e27dc92e89eb13de27cc291881b108a)) (q (ReplayFast.packedGroup 6 0x34483c849120e2228c0628a428143046c13e803f05e63ec46ce905b220605fc0678f57145a1494050872482a300a4053906902a2057622b907682a300a405390691f6241e424b803d00123ff42d0841b0ff244d40688e8f04fa416c464907681a33ec401e85a1083620043b580091a963ff2053cfb1014e3bec15386872029029e7d8811b008e31e406a80d3202a029c05082a520ca07a47928611246a3e9a014cfb10b4236748ae889505ae4c341f78c4720d23a3c17980291df63d5c08a846d01a2077497740c589ee035455f8610814b00fc4cf407b80aa113c90a4009801209d483d400980120af480a82b11f62367c6cd85a104e63a3c138905b018a3bec13482a707de1e743cf912f226a215c14790710aea17c42f680a500f5031600482c904e2416c1398e8f057a40547d880c51eae0544152829b20c9054600482731d1e09c482d82c9018a3d5c13385cf05360cd420b8a9c818b3ec4187815d0382035203dc5d900f6175a052c45b08aa41a4315906e80f71ce4350924880c7168422a805180aa0e42004c2bb00123d5c13a907b1f6209c482d817f0f4a1da4408906f0dda48142248664801301ec0048efb04d23ec401a827520f6168403182ab054e01448329015073616049879071100e02944b281c1157e41e424a80c50eea20043b882e520d1029603282ca80c709cc74788071f6209d483d88950f4a1da4635806280f70aec179827520f63ec440f87a50ed20b2c07e90ed00c741bc3769205089201ea028cfb1054e484c80a400980a2002413883348013018c6ce8051014a058483280091eae05440e8907882c30bcc00484f8814b01440528271220502960e08fb100c60144832815103be029480a82a504e20cd4499415184e63a3c13a907b02ba3d5a031c05104ea41ec0318f5709f205440e082bb02bb3ec40f9881e82a3019406a406380ca014413a80d502a2011483d82491b3a08cc0ef815d00c6314c01380a1085205840c69077082e0f3c82d86ad000d054603281511aa5014614d805104e209cc0ce405184e2416c13a907b1f6209cc74783ad0b420a6c7ab833702fe0c3c3d287a30ed21f6c408906f0b9a01ac69486ed067a11144b3836f06e21124340873d0d5a229c03d805115f6464215dc2731d1d0a6e0f591d084d3027404d907110aa405212bc1cf006508960e7907883e721d40a441dd841e016c009855903ca197a0d7c1af1d763ab422b8eb8835f06bc22c845b21f906be874845d21c9069e4a5894f06da25620a3c537124e0d1209bc02704d60bc2098c0530721041e13482ca81cb0b2c1618284811f07cc0d7808e81bf31d496340ab99c6230484e40898e461cac7bc889080ff086446f40798b62022403c800300fe18442b684c280ff037c03c808904fa09c405585b10006098c1b2807f01aa16bc2d4859b0b0a050c10789650c221bac26184bd0e8e48d48718c0d044a0a1c3cb816f0dbe00a438183ad16fe039408383870cb211140a38d32820f1a6c89c8445028e348c1d087dd0ae5039635980e5055a1eec3dc878f0ef61fbc34f8a2722b2240a072ca85183a39146c68ed71d9a14d476c407981120b2c03c8089097a04c4072810700fe022406a86270c2204dc2d785a9082e256c011874707f216c43c1820709de303484481d5050a0af48f88d83079e306c6728f3b1b4504de09880e500f2022403f85b10b5216342c28267169e0a146278d3f03aa191445b4131a222041a072c6110112041c16592df00f201fc06a85af0e8e12f43c18627040e08ec072827312de438c3cb832903b9039617985af0b52105c2d885890b0a0a1413382bd125a254c67d86990262139428080e504b62392098c6b31dbe0afa083c0790112130a06fc5af187502ee77680de812301040cd407981120b2c03c86110b520224259807f01aa16c409881a708e2021c2d785b10b52105c3a391b5001e0eb43c18587090e11c403784e50416081c224858d0b1213bc61e8143026e041c40982f307b602cc1438091177626e4237891911aa096c3568b370575024620b8555057e095c0488a29149e291c67588e6812302ec4828901121e02444884257882e095c56a41a780f212cc2c386110e8e16bc2d4841701121e0c106800f0b6211a41428beb23e60b12098c0790c221d1c2d785a9082e02243c1820d040e003c25985870b0a1f1c8f6930b003604c42348447050a1404162413180f212cc30887470b5e16a420b80890f06081c8f683d7261608341058209236a003c03f85b10b1216142778e2102862594192813119f649cc34c41318b5e16a420b808900f2003c30883db0b6211c403784b307ae1d1c3c1820d04120eb48da844900fe03542c387230c260d7c16282f3082e166c14d8131123223545aa825b057648440d38b9282630bcc15f8131059a44a424b8576859b0afc3af80351e42153214dc417053604fc3af82cd1e423f3a166c91904b615540608d8e8537008c3e4875f053501e62d785a9082e02242d885890156184425f800f0c4e03ec37d86ff00f211c416691cf065d0b3645b903504bb09cc8714079897e0fe403c8437086a097414242bb844e02ec3c64257882e096c8664221a3920a120c3c2a7204904fe3c486ad0d523fba055c2cb011301fc2d885af0b52161c2c280650112047c11084170236043c09082c9050a) (q (ReplayFast.packedGroup 6 0x1b9c8c1808b02be04dc0c78989014a08641198166814b063c0328aad014a49d209bc10d02be08cc0328ce30d7e067409b9277007e267c37183d8826f04340af82330d7e066c4568219202e04340d88ce30bba16ac1fa81a1149504360af8385033a022c0af8233070a066c0ce88ad082e466c10c810d026e2ab40b3c0651a760b2a09bc065014904360d883d9021904ce15e8284821b405c1d540ad9362315c4ce8b5b136901ee0998b7680d301a40da80ac80d301a408f8dff004901a6705807b19c6047c19d8285026a05b403480ed037a06ec09b4069821a046c5c18167096a4cb46eb84b900f601a463a8ce3023e019407e807909ca1e849888dc708c20b24397816f1a7a05d460f817997ca333a0bac0650126077418b909f1b161254402416f80ca05fc60f8eed0126201434783e682cf0614284410d896a4cb408d8dd7097201ec0348dff1706338c08f8065267213540e081bf00f2068c10887a10a1e1cbc21d846109de050c012816d135e0b240bc8175006624f430a86391776094423740ad897201ec6ff8e0b18ea046c08f806501da081c109813d212a12ac5ba80ad0c6a05bc99c8c07004a0b240b3810c82df3b3c274811f00ca05bc10784230b7506d62fc84b507724cb47bf81b509b23e3a0eec42d123214ec4bc40ed8382057403d811b00f2382c30585f923da30f4211811f00f2182c2fc931119c631d46ff8121021e088c50a802501d907060ae8dff00f62e0c671811b096a342c03c932d262207042118c1104c2376c28780b31771070608f84e508e2140c0e0418588c213920aecc75023e01ec0c286ff0df6046c1648121021e01e4988860b0bf202cc142815d084632d20e0c121106d063674d83051d0906161b284b9075a046c03d811f00ca01e430593110b2e17e401284b523da0fe4393821f07ea016436181e701660cac900842308c2104c6d7864f100a41542c5417f80ca35ec18f8be5075215aa0b0cf3b21cd01ee0b087130e221c643a28e0b229a16a4988811b023e338c224846708d613bc02f806501fa09d4090810f00f605fc10883610a1e361c4ad8c3d02da349a0bfc4ef0a6602cc1118c3d030a318472e895a82c3047c08d85e51c1645340e0805f1cfa1d5c2d4862304ea0b242cb84b50f4217dc9888c750972173c03280fd0892119c235920109ca050c090810f00f605845a885330c6a0c740dd83e119b639720b0c4e5075a019461e8c610a0a256c11183df0346063203dcbbb127a0584790841902fe20047348fb70ed601ea0c6c0651af615542168b55123206341cf41c1969a119c2358e5f187906361de818d13fe3894517418d890a0ef20bfc9c9054e12a473b8c0f1fe105867238edd1d9236dc77f415d8592096405c85c7023e42cc8e585bb0d2e43620a8c63b060a1a940744149845224e2093c319000d03fe46289af07c1029e192835c8143013c14a82df0e461c74681409789ca1d7427440618bee325a027c021002a0a5443c40019f36000403082711fed000600081492091000680e80971e960c3c01c804f206e01847fb817f0f4a1e141398e7f0002412c26e8d79208500060bf80010f45025e80e804f206e047c73f80a12089013e027903f012e113c07f409781fe013c81f805502363bac2d380fd012e272a027c11b1dd6025c053804f08d239fc2d380fd1859013e05380611fee173403586490b4e03f40938be117be1cfc08f8e7f1396013c1648e3f1615052603082751fed049e08d80971dd5029e07f80611fee116c13a9048812f125c8234061823e096407e8e7f005e018480e80a72096025c81b81270ed6200408d8eeb0c0e411a093c0d12089025e04b81510f0201c46d681b91e95025e093904480c339fc017805301fa052403080770ec21d9c89f912510b6025c81b815108d61184824903f260a1efc9804097805e014c07e807700e21e7c3b0912500ca38bc179827f0592412404b82db24b1054601785b30fb2411c77581b909ba3d2c82181cf12e101862248061209216ac35f85e70b8240fc22990448293359401240ff823e39fa050c4e320961aa47cd831101fe02842d28f4b0f46137c4318a552085049e017846b08c24124296903e824b11643af40ff80021e8c0504001a08a1f6c42d88631ace358c18986a9112e15cc0a48001024e04940a88f9b253e169463e837308ba089c39b904923b63bac07f9243232105460e89046814f407407e80a10f4a1da47fb80531b9102862d2802f18e1025e2dc85a1005e014c2ec885f05961da407e807680c31174822402980c2119404b400980521e943b987690f3a00247fe8fb10142029c2d88eb526223a3c80a802f00a6054407e811b00ee3bec224809b0372030c1128f5682a33ad474785b1262240548a080c51df6054425e849d02ba41bc31590710a36125483c415d80123ff489f87e108a641da0a8c0a71f621184235906f00c641ea062d1d10c22011c5f68e011b7a3c949928bd88143002406280a11df50316062906881a311646a540c580521e943ff8fb10b4e231c83c4029805241ec7d880d11df600d40a8915d049e41a423581b91eae0c3c0624151805241ec7d880d11df616a415393112029034600480a0818b09fc82d40a18236474430880c5264a0d8a014c0091f62173c01480a720d238bc0a88efb02ba028474782850236) (ReplayFast.packedGroup 6 0x1842033c00519c61c6427187ac804f00146ea8d011ab231a46e280670b4248ec271802680cf0d1c05c85b920321a942d0813118b2321c6ec88d718c9009e3528d21190e0144703400d8106022c013400580e209f405a807700e2019c006800518b6316410d820d07f207e49588c63190e0a9c47e849718fd02d603b80b500e2019c006821b041a0fe416d827d0656316c63281f925b24ac463186eb190e0a9c0db407780e2019c97e807384fa3152038c1370599019e002807101721f2c033825301a20a8c97e8cbb197e326422d830505b9019e03887cb0172014c002803100de003412c83f700ce116c96f80fd00ca04bc03b869b0ed62004142838705e60cac196860d1986202c69040679a3a34340338c491999019e24b8e36801b01c405c8259001a01bc1428071257a003405c87cb0e56087c0338073018634744df80fd0ea5030e95e806700e601c400680b900a6001401887cb080a1cac10f83eb08b644646228d0119ee026c4df80fd00ca01dc23c812f182a1d843b282b3056a4494122876f19f249640b980c310de05240e2820480cf01c400680b900a6001412980d105464bf465d8cbf1932116c6868066801b4af4006812d18ce04de08f92de825b01c495e800d0392001405c83f507d60fdc13e8cd918d2316c6218c63054a4c343ce87a3225e1f9409692fd08c63154632809b05fa0e2c1468a9705220ad41a085f1155204dc924412d98b631a495e8c6300e21f2c6ee8c59025a4b7a0e4cc8304fa36e2006c0710f9600140e48dd51ae63474152803d220e1e743d287c30ffe003412986071c6d00361848d7306ca02e46cb800d067e0e2c2be82d88393343403881c900e600141b281e911a20b341b287190e4e1b2c02c86ad08ae025448642cd80e207ee0fd80b883d30d9405c8259023e0a120e4c36507ee03443628253066a256c03288f280e702d403981e8825f014c018859f0b72116c27f40d1a5fa0b42038c27f025e001405c83f719fe0a0462d807100b243d406884590ec23b7c89f912508ce342449b81c9067e331a038c12f0502316c13f8cff000a0fdc2f282d700e20b344ba407185ae1794097828118b609fc0388d01000a0b8c705898685c70fd4337805908b226144c583b513550b5e140827f21e904be03892fd01720fd41fb812f05a232fc650825319320c1413f8c9d066a0cfc5948b27076229fa097c27f025e0014038828118d2319c1558a130f4a1ffc2d388c718fd04be00285a7017200f497e807100e6441c3d28769025d01ce1558d5880e30a0400292fd00e601c42d380b9043608341fc85a903f24b7c07e914b05ae1d4c62a42d781fa169c01e91070f4a1dcc4398c490f260002038c281000a4bf464782d700e6343403842db87ea0fdc192922085af125c68c4071a57a00dc05c8c5b19ee227c3b68071025f034402c407380e64bf4002828125be03f40978c5b0b52452c61582d71a421c0419892d885af02e402985a3059a272a097c28125fa4b7c07e827f000a086c10683f90b5207e48a582d705a232fc64e8cb719560c4409742d781720a9c4398c631b6e0b3622c805880e7001405c821b041a0fe41408ddd05ae169c16682a725be03f42d481f92296318c532805300e50b5e05c828118b6014c6618cc91bba4bf466f8005080a086c10683f903f24b7c67b80fd048a1d846d642cd9bba001410d820d07f2169c1f787a50ee616a40fc92df01fa452c5328c490f263592162c32517d10b0e7498eda857f101c27942bb8a4e1ccc8c242a995161a2c49f429b8196077c6e08bca852b0e0420b40398072133c96889a30f49034601880d085274bf4301428fa5fa1a22014c043005101fe391807e81e718840794283849a0b8a091c123169109ee48e894884d316bc6f24261844a0a4c8de860884a31c047b8424f82be236a123c385082d089603c931083a744142cc826d05d9017e02f8284839b074c4018f07039a3d8a0fcc5fb257a24220f9c5af262107a66ac82a3055233da0eeced71f420aa47c541c18bea18a20c3c1871f7d06fe0e78924837734945fc8743176d06d61ba83368363046c9194115822a0e220d6c61109864c94359407d80fa13ba0c7c6111c1636f498180d480fb01f4235807d0502063c73141a389ae120a0c7c18f1f0901f603e8eb51cc501f603e8e011f0101f606281a31f1201f41b2806f1f0a067420b91088347068c762407d80fa3d9a062c11b018901f6138807d1e81068e24a8f8680fb3d142d081a3005e16e40298c5d0562173c0378cef00f9068e7a281a3035a3b141538f4d0bf620547bd845b134235c46db41ad8b9e01bc0d041a38b9e01bc0d08ec5054e3d343438f87092e3dea0d0c6110236474406293250986000c142419b85ee00220c7c5a900de33bc0c791db225a3c9440a93110c22382c7628013002e3d042fb80e71e9a377c3f1863f0e8a0a9c7cf8e2315ba4b0c49d81f91265063e7bd845904ea3d141238f40830b087c39584b082ff414c79982a71fdd036601984ad0c7203620bad1470c9631820b7c18306b505b640281471ccd059e03292de826f1ccc3a083d4821b16bc3a740a38776043409b40858466338c0f881f5232e028c0d6803f010904de5a38a9507622cea086c6eb157a0efc1e48b30814b08cc0af810d0506057c3f1810d043204dc032818f04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c04380f502360a3414580cb03422d0410b40cb8a02141c21d84e702ae032c14940858e02057c0fa808501e90376992811b01ba12fa00fc2c10c8216bc9888701003e01940af8cad04a2022a00fc5af262219b4992870118ea007c37e811b059622dc0814087822609cc01f80f8803f190467181f5221a42e4270816902ae2d1434c8883010e007a045c5cb117232b4045429ba082265202ec05d24a10a466548fd0851b11843ec428b8b56170470141f98b56188c63a81f9027e4b1a13ec713236904be1fd87130e2204ba05fc0bf006509e666292c684ef142c483850882b71bac32e40018136027400040f582360e22061c22d2319016e1198ce30432016c07a815a8117338c0458083018509a6604826908ae0d0a134c26908a6114475542699d4a435a131c8591a71094e6f58136812305f411980c30122459a0c4c26d04d6371c0c4425199c60b2c31289be848b0a9c42b4223860e088c03e83030011088e1828e26843f207c0178278800b001414d405f800a017a086c005021908760028fea839700140e540a9800a02a20ecc00503b102ae00280aa80db0014036421b800a129a0c4c0050311085e002844c842b00145b0420d800a0872102c005178d07ee0028b3483f3001436b41f3800a3fca0f8c0050c0107be0028da083db001467d41e9800a34aa0f1c00503c50466002811883a700141f241c9800a37c20e2c0050d7906fe0028c20836f00145e541b3800a17120d6c0050ead066600286a2830b00143264173800a190a0b6c0050e99059e00287248297001438f4149800a197a09fc0050c3904de002855e82630014111412fa4ba134441f412d88ae19aa095c28b00ca2d02040c005010104a64b1836712ed040e8ee84be81a300140548bae818700141198bf2817308ec6e640b58e8a19b4002868b01021b1a056c8fb1339028e2d782490c8e335c2cc86f90dfa171a02cc0050b521aec35a85dd0eae14a4726403b9a523b3c8e440358076396c75a803b1cb601cc01a80710dc900d601d8e5b01463b0402c8f73006a308c7b4811f035a115c7b7403580b23dcc01d8e5b1e7202b47ac80a31d8200d422482731e8602d41538f490d0e3da462f81f316f902d622490110d5a3dba056c03b04fa396a051c03b1cb601ce089861101aa0e244ae932504e6131c2348103097d00ee01d8ec1018a00ec760806f00b201cc13881a080e73d647b480591ee6116c01d8ec100de046c3088e0b1e7206845a08c51069e3d4417b875e80773ce402c8f73007616c48a586871eda3d2415380670f3a44bc42b82b11ee212544038c88807701647b98f6908b616840378ce31ee2125c2a98c5f00760a9c6db89cb1e923d0c02a85fb057a3dac1388dfd1a520c64134925480b301647b485a922963db414082750146046c1c4861100e617942488251001d028e7b486e500e5016623580a317da3b040fa805881470a0472d85b1089202b45f68ec104fe3dc418c80a3092a452c7b640ad800a11247b784531ed6170496386b50d761802051c33b033a258a039ce5b1e8601cc22c8f6e80e73ce42d38e5b00a626da01dc07300763d0a039ce5b1e72209440087a7103e0bcc67180731d820a9c7a4930f057a17ec00d802104e2484c7ac831905ee16bc0e98f5080e7396c79c882510021e9c40f87f7228231447a480fd00e63db428d849d0c22035499284be80e70bcc9198c93002e382c1609323221d00ee72d8817100200ec3b5845b1a950096002802480e317e403c860a80b31acc032891f133a030449d404780922332021c30905ea0c2c79a402d9856307c10b82c3170100a609f87c91f75009e041808b135d00160b38047005a010c01380050172096410d83f50e32083410a83f70e4e01643c184fd1106347c28687b5050a137426f83370052222c08991cd07c20f3a023c043005a4b12021c043000a009c2d987d9008e01cc0218005041a138c10a81ef0e4e086c26e850d008e09f438c820d0f060164013821b18b231fc0cc81be808f010c0378005004e138c10d8719041a1c9c26e8d350f06143402c819911060e04336802d004e0fd4106821507c6028c6e881f11baa11744e040438086009c8fc80048087010c38c820d0f05010e00280490086011c01680270436083410a805903321b0c0f7807100ef247c417892880e300140238059005a1b0c393821b041a010c0248199004e220c28684d1042a07bc03881b307ee0fd42698dcb075a0d945458027018202b2038c02d196e32fc65d86a5012500b610a807125be02d48e68077005a0194013821b0e32083439380590f06143413b4077a5be019400285ad004e1c64106872709ba1e0c13f86c70bce170427e402d80e200b405a8c8a805b01c41408c5525be03f405c802d00ee09fc64e8dad0ece216c0a5830f191d00e618d8038816b00142d680270eb901de094812b19324bb46574071a3b60012033c5a1054e0fba013c005018a009c03381670e4e0014235821507ee3d841c3867901da4b7a013c02707ea083410a8ace80cf0014235846d03f5009e002846b08da02e412c8285000a031402c846108d611b4224820d042a009c033807103da0d9400281670e4e118410d850f00b20fd41fc8e010c224b7c0c28b4d09722a84336816c80e30014236846b01720964142806702ce06cc19c826300d2) (ReplayFast.packedGroup 6 0xf402890af00aa0c64842896103a2117448b90b123b607d202ac06f033a00f4857805100aa42c48ed85ad1e16073c2748063126600cc11187c1074e07da031c2250de10156037819d007a014422e88d7001213a41ca893b018a1bc2028c03d089211ac23090b1213242ac02a8fc100c6235c6f6821f00121d841798319227e097c24790a5072a2b0421181b10de100f67b181371d7e00f47ad84970212272479b403d826e3afc08480510a963cdc7b182251e8e00f47b2914d1ebe00041f785a503f201f2000c7a50ee61e748a08473000100f602891f9002a3d1c01e8e59026e3afc2a58f371ec622543ce87a5227e45043b981471ebe000624a851b00021b220a3c03d1cb218ac985857b1eb904260848f3680a33cdc09b8ebf007a39640a38f5b08d63d942d0810900a1051e2248f37026e3afc7b184970212154a028c44908c201447ae4137818a1844277801f23a1044e25c9100807b3cdc1408f650b423ad41128f5b1e8e00f407a8ebf22621e943ff88c71ec5044637e813682130a9c1128f46807b3cdc2248079044a01cc8a58f471d7e3d7c1538676806300dc018803d1c81040e0e6809881f33184136817481c3017c1b2866d082e03842f2805e81c30d4c16480e101f2173c1ef83dd075a017c3a29325229a39f45a89009035a25ec3e2867f0e7e18bc43887f324d2253c4c9897312be260c30d83f081f3017c3368365082d038602f836501a6017c33685dd0bc60a72069c66d0521017e1b280e107be017c1ee80d305962d0407c882916a244cc8d0835d06b61c8c56640f986ca017c069801f05962d3c5a08e0b264a30f4261846d0109038602f80d306ca0b2c04480e1000b00145c140e18f32276c59f82090432427414788b8819b0a6c0a3922c811f09ac0b7405f81a60d9400f8e0b044a131c04783df00be005c066816905de3f8c8a38d1a80bf0d94069801f011e0f7c37f8225098e382c63a80e10e46017c00e818304d606641ad405f81a60d9463a8e0b003e023c07080f900be0844816835a80bf057406f811f00bd03e611a824906b223140f181312482376a070c2c9003e023c67981ed038201e42bf408f97061e6411a924f19c63df404781f481a70d942ae895a818f25644a6894e813328a406980c7013229240708a4d01c7144c25b40e19452026452480d3018e1cf4490806511ce08b420187ed10fe293c0a681091471034e5148365018e0dac1b68a17124228240698a4d020628e452780d3149a0194473817b018e03844fe827d13b503862ea822d01c21ef47198259075a13b43c540d380ca239c04c8a49018e144c5278a6d23aa0eb43c5884509da1b548b48267050e461c4fe40999452026407189208133031c04c8a3901a6293452d8a2881a728a406380d31241026604c8920818f2484063838514a1031e4908a51025628a408880650ac2130c50b811314a2293c088806511ce18f407c8a390bca354406340f982222944288892101f22922089cd4706ce2822088ca51149a483c49041098fde21ac259922b148d040e1b58327142d038e04c8a3901f22944069836b06da293450b8a090a2e1a5c6df878b14d9026604a8a29013203e4528409994520194473817d01a62934071836506d60db450b8a0918c21a5c4ed8f991b7e09644fe8a470f16038404c40e38e7a0194473822d08061fc441080e3084e10d45238523149d038e39e806511ce08b420187ef10d6034c21c8ce3234e1c8c0c08a4f0c5e173c2388421084608fc24440d381c62374069836d02ca2822069c0e310ba01bc46e8a4f0e7a01944738d1501a61fb43f78a4710fe21ac2598a390c66175438686af0ada059452986551411038e527873d00ca239c1b28d150fda1fbc43f886b01c612cc51c86330baa1c34357856d14a619541bf8a0881c701944738a4f06ca34543f888210ef608ec116817d148e038c29180d3238616dc213806f14722dc471a88ba81f3293c9078385020621443f9806511ce356c21380f9148e22d4345874123221e2c08487450dbe094c7114109845a294c14c8032820701944738a4d0d16477c9149297048503e63a08d4881a708b40718d2d226e1bdc383877714a2206c9268d5a818f01944738d150fde21ac167806511ce34543f5887714a6091c32987b10065030e05e80c28073167401c400181fa000406340cf94da2f02065c4e5030a30f2055c48b05d1021e38d868b043500fe4b7803f1b9e033c0888148810b11ac142404586461c0432380850e8a1adc02282ed1dde00841064085864601941c38045869a07ba00fc6fd0df216bc0028623026d00162d793110e0200140fa801f02be011203ac25b222d011627182c10e023bb44dc893c800b19043808ce30cda01d40f281df008a021408481b7000a02ac63a8698810b01d402286410e46338c2d786f90dfa19b49928389097e36f40698e1301f22e7a03ac0851926190403a811b1b7a136c28080dc80eb046c2d793110e0222e465680851926007c320866d0596094487582670116032c1a7895b20b241fc7dd902121361e5403a90a2810b16bc8a58b50803f19043808ce30b5e19b49929311003e17242088085010e07d42718103022610f421d84ba82272f940168804820707d4671853c81f34c9416590eb04ce357410240cb85260d3c19940878c8216bc3368ce32622)) (q (ReplayFast.packedGroup 6 0x2140c38eb5054e00e473b40e5a5ee13ba04fcee702263bfc0928f0700f2452c7808bbb013e17cc27781270fee1ff4431914108fe03943fd851d049a04d47818ec90ca24ce41528efd064a018c177825f0d2e0e6410a86ff0c2103967798e2b1dfe3c2c2d192b31b160a0407241279dfe228476441259d920a9497b8efc8227184476482a51dfa1c0476480851d6a3c247238f0b007300040248039037200f2088c2c914e9040e3e6922881db1cdc20086d081bb3e2c0ee82a505563bc2002c611003e001427a800e818b0cec1f38417024d02fe01a88f5061e0be47d24067844a3bb201cc45d0071014e37c8110809f02f405f40218042013c177402f8132238c0194023806a00f40218c1a8003000474b80731e0a000474b8eb51f7625541129021054e112a000c00101ea008a000c0012152008c8a6803b01aa119c06e861080470004854802f1f763c14015802304ea400402982252296408484d809b0ade0ac4042908b092608948108fbb2116169c4038c48805f3eec78282a7044a4082000cfbb005e03b47dd8023044a452c06290212136012478282a700ce000485340ed9f76008c845845b044a452c810909b22c2445c20a82a7054a0bcc782907f02364744308818f03d61c0411140eb89424b6c6e3870103fd03967238ec91dfe049478240d9831a39a2067c23b245d0336119815f245d021613f86111c1611ac2d681f9084a006400b80df0e8a4a5c71185bf012e423c26d87d10426068a034c0250509018e1928a5c80bf182c25f85f9116d00ee08f84b50c22018c233803b0592017a01dc03b104d017e024861100c6046c23380790c1617e408f862318ea12d402a8085044201945dd805f016205d48a386fd0dfe01a2058c0c712322d54115842c810b015408f84b50c2201e4311806308ce0214032893d0c1617e42cb8225016207d488690b900be3c64402843b02ad02c6032893d013208c44d9898d078e489c30f90d4810b00ec0f6406380f2182c2fc811f0c22382c25a80650092015423885cf0bca018c1d6870109de03b408d8211058a07841648d7b04ea0d6c04280991366263472b861f1c662632042cbbb1232031c5aa8a930859018e02480790c1617e4308808500c502be5dd8102810b007c08f84710bca08940328449010a046c03a8099127a00440b08093879a258a03ac02d128e2eea031c611010a18445c1811f009211c42f280790c1617e41128065089203b408d8069042204dc1af8eed137201d2024c22500aa002c180800b04e201940058365102a17dc2cb8611044a11847928eb51c020154062810f058e0094380801f038a138c26e8d7b0176108c6878062801718447928eb51c0211ac02a800b00920394042c67900d20cd2024c46b0c22002c20580d91d6a031404282591c1631d4112881508c23c94700807900aa0eb41ef80b109be01240ac80af0a5e05945ec8b851af612d416480931b3203341de80cf1831033606680eb14da042661890d481d70ff458240cd8b2a186c71f90d501d62f22058c3db03da1c0437f914f0c963e7c97586990272142a057c61107be0eb406288150b2e08942308f251c02015426f804902b205946878bd91af60a6c6d782c921aa186c327400b88d63ad47928e0100aa002c07240518622066a005c0d908d63ad406280851c1618441128f2500aa019425a8121021e0b24028870103da2a3408980cd0016213c05780b102ed03363808065009201ec076400b819a017c111800b000e1a940c38d8a819b0eb41f08bfb037a033411180070a3242b2066c9d312b6004434b80cc80a311ac75a810f0242184403280d9018a021440a85f7044a11847928e0100f201542248c1f02e23bb40848261026e007c27183b7006a3e2c79d866516563b2c0288fc4826f019402a8a8d1706440c617850f042203b2084ce0b0c222dd4469825f0226011c6ef8c2f03de0c6206cceb5018a021440a85971c16184411284611e4a380406c810900ca0484087813700ca03140a48069028d0526032846b003e138c01981cd1aa2251a0a3d103126504de02a870103da2a344998947022646c41118be509be0124687411386ae12aa084c46b1d6a3c94700805501c9036675a8e0b18ea184411288151e4a3804235805501b203960728fa681b311ac2058eb5018a02142cb84611e4a01e402a80fd00ca0484087810909be01242978d0f02d603640bc4109a29e07ec8a886790dfe192c7cf40c988c2111c10784e680c7193c14d8e111b5d00ee14282c90075015625c8055059609cc03c861114be43aa02ac4b919c6015403c82250c22044c311914b18ea382c3058747035a018c38087830596081c10580b304a249cc8758417020e1a64064846104ee135486940c9882e11c42c884e480c718443a384b900f2182c0d68e0b18ea452c08988bf044a338c02a80630f4215b43a38783040e46942598449050a2d0408380c909c611c43d5810917761e2c0b041098aaa00b412d40c9819211c474e90c081931184336869909ba09da031c4b9064101562d4844309724c4473e878304160b2c13a8cb880774724280803a8017002c75a8e9a8017002c7e04051892a0262005d0ab00a201bc857803d033a015417980632162168422e881f25a21e940058da880c7476c785806301924284315909908a624ea02ac06f033a) (ReplayFast.packedGroup 6 0x183c2fa832d0e022eb472140038076000a044cc4f24a208740ea403b811200ea052c1f5015d022608f8025044a184402287010df20e9400f80db023e12d40248c7503de0b04238849f01121dfc07184470a024c52044c11f0092036c23886110df21c0404481c5058207bc1128045074a12e400f806501924c5428082c909c219e405d82b90536193c0528dae819312d40f7811f0092036c238849f0c221be43808089038a382c02280650cf20e1c06483510d2e2d8c23b40c9823e012406d84710c221be43808089038a12d463a801f00ca0e1c76780c881c7353c08c40db84fe00ea067cce31fc90336000800b127d02c6142808509cd02ae2df92c6814b186c70692270692219401981fd22d20adc144891a81172e442b38bc080d701ac389823d01162e0c39181d3023e0e4c03c914b155501ae389867900ca022c11e888301c201ac6bd89d3059216540d3408b89921a5c03280e10592022a046c0651865022e03280b10aa901a64a2802780ca23bc013856d15e201a45778731117e14fc55c91910fe200cc56985491c3501a69078027804e2ba403288ef00d22b7c55c92690fe2213404583f3070a2bba045cae9004e2ae493487f1109a0194477806915be022c1f98aee8117022c5748027157249a43f8877b0fda1f4c046806511de01a456f812b033a2a6c03783670af200f46aa8aa90202029412b408b95d2009c548837f157249a43f8884d011a0194477806915be0fcc5778c6d2489009e0468ae900d22b7c1d68ab901162a441c1802715de0d94071408b823a0ebc1e28233155232cc578402795720eb40468ae900d22b7c1c18aef0a2612dc0458026811b05940af8ae915222ae408e8033019a2ba49168ab880d32514055806902be00cc26f91990eb63b3c3898aef153646d457480cd01b62ae2034c945011a2ae4019894500d215b457480cd00ca23bc11387430af20d940ce806f15a624d46404069815625140348ae91d6a033a055c94500ca23bc0558ae9117e00cc113856d025e2bc457281a90a822ae429f873701da075c329814309dd036e1b5857881572514046803300d203a457281a901b625142b0806511de05f456980ab098612fc5b49237086a064c45d87551bc6131442283ad10722e0c0d586750cf2202498891bd155103a64a288bd2452134438987230d264c5403684e481b725140468033019b1514569408d82fa057c119917f019901a64a28af100d2151c29c803302062b92034c069157214fc9164069811a0d94034408d928a08cc127407d84fe38a2034c5791571013e33c808c804f2ae408e8a91144614fc1d68033009e081c0138944809f2ae464a8a9b06d625141c18aee804f2ae43a1806511de08bc45e8211037a2b9429d87550af2212c1b2877902ca065c0378027020a036c098402f805e013c034400984460024188807c81cb21b46269202815b152444483cb118502ae25f8f990985027e02889c680b7016c877409d875a067a04dc0ab1a2d021e16f835a80fb0bec1898f34801301f400482f9044501b60b9841080d32a1c47c404f805e013c06088e880bb3f5486a40198b623ad4042806900aa1f643ae8425002a006403691f70132021c20b83ff071e11ec02e854f0399021e034806d0b621a1c3118611246a31dc14f406d80d20154343806d0c221d1c2648a43211d01b675a806900aa021414285b1084a006400a83ff00da155430884c9168101b62d8806900aa109400c8eb5002a0ffc34387d9001624f2034c04900d201b438981ee80db01a42d88425002612ec3ae87d90986019411280f100da02b43088701017501b633681f1010e048a034c5b1084a004c3ae80851d6a130c04d87a9013a027c164806d00d203e4694409f898601940428713013e07cc056409f844a16c43ae87d90c221bfc05d409d8976130c07887d0813712ec26180f100ca021404d8417015a00042aa88130fa1026e0428eb50b62079c7d6914b153100d61878309006901ae4cb896d06da275a031c06316f22d0c1b48bd680c7042c077405d82522632018c7490bc604fc2ad402b80622204736802b1d9900e60c5805c806f02b4000400b813e045c04f803900163c8404d82a7204600dc37885af128213848a585e9203e4074538913d1a2100de01c800b1e42027c04d82a72046125c2d38037247e1fdc8a08063030e01ac2f485930bf2407404e8d1108fe407c28e933d000213c422b86a5022501ae91f87f9226a1ff44318497054e000403c815108ae1a9407286092026329c37d86ff049a3b447f840638b52452c80e809d247e1ff443187f72282125c031901f1a2217a473e40638b52452c80e914101d217a42c9847f08fa01ac28e849d0c764cf4031901281d316a494086eb0df61bfc0e1814b19ce404a035c5a9229640748a085a70482101423f847d0f36147424e85b500d61a6c2f3846704ea406c15f8ff080d7169c0748657060a1bac8098d852672018e192806304be31840358556822720cc29c84ae81cb18dc0ad8d8481373ef404f803900163c8424b8f970136184438086f1247e1fdc8a080790c221bfc8a5860b1f7217a423e849d211e00ec02a84be801716c4005875c8073027c0728eb5010a380479286111c161c040f680391f7a28ec7dc849501320f7c3e083dd2366258c11182eb06ae0a1201cc6f1013e))) (q (q (ReplayFast.packedGroup 6 0x114671804300420134164826712de00542de8284802b01141338365002a02dc1128a88809b099c05b817b139e08ec391804d002a02a4544404d939e1c8c133817b010e02dc006805902a50086022826706ca32144e791bb0e461a4401080b90ce1010e026804280b70eb42768b8880b30a840738284809b1584025c2c90985010e2b081bb19c601141b28b1112a22c04589806506da23c457a804d232229b43f7804b0d5a21ac76782030472010c04084c509a227ec06b8b0e809b0eb46a28b0113f60f1c53b404b9a9a2c4a022c6111dbe1fd433c81651a5e3ad4277404380b6024201bc025008a1844024808517da000c0218337006e16c46118d51000e000c0ce9311005e362c4b6893312c217540bf86a91e550116024837a80870124009c6110cce19b437e801f0df21c04001914f09ba00946718bed006e16c475a822523f2130c25e819d237a004c00a92350afe081c105853105aa12c40d98445005e0ae48a3895b1df900de0018043001200dc97b80be808701240dc403d817e00de021803d062a0bfc7d140339f6a116406c402580061844012803300b216a401d806709de139406f8e0b18ea338c8a680b501c64cf4022829c8067184400180330236089401d802500ce1f9c03280d3000601e48a58075006d00ce3088701023e000c142803304d6048408d82c91bf2043c112802500ce1bfc02e8131009a012c07f405d80760d6403f83b2809b08440f083e103b20e5c8a3835f0e46032a019c11f00060a14090811b0592009402687010065013643e874b07d207840b64033823e000c14281210592009403380650dfe1bec50781c9002601ec2774025844a00ec01280650fce35ec01982c900060134034805d12861654498405d95160aa44bf404d80060b2408d803b004a01943f38d7b0066019c08f800b009a01f462b808d00ee0f1c035805d069207a42e78d6f12a101f6001811b00160134164803b004a01943f38d7b006601f404580c116aa365451140c1986e165442580c712a221ac6ca839d0c5d022e2168d95154101f6001811b00160134164803b004a01943f38d7b006601f4060808b018a16545838950818b26942ea8bd281831f9c0328a6d134a14841a48c7280fb009403287e71af601f4536805d13a101f6001811b0016013401980250fce019403e808b94662d545e88bd71b2a3664045407d8006046c005804d0592009403287e71af600cc317886f10ce21343db8c37085a2c146ca8b8f05120994156404d8066000c08d802500ca1f9c6bd80670cde01344bf80790b9e2e0c8a583ad00fa26e40608bc10c5e21bc4268c37177d03063f38a6d00ba148203ec0330cde25fc5c183ad009a173c3a28e230076009403287e71af6264402e89d1134e14444e2405d9c2e18ba026c40b0067009403287e71af60bcc019805d00d231045338bd105321fc43f588190f6e01342248c190182152406a404d8fce0bcc01280651af600cc1e9805d00d231045338bd109760a643f8880f009a1fac3db88190f1e1f9c24e8c190182152475b91fb034a126424d8e2f0d9e120202ec7e7004a00cc1e980651af6017424e807d14622adc5ea8265177e1ccc0a28549018a18c415d886f10ce1b3c3c788190f6e21dc0d281db09320abc37a8481099d031630d82c9160901f63f390d506921c2c16480cd162e2c945008549179901763f3802500660f4c0328d7b132a1f9c16480c48067009403e80d100ca1f9c6bd803300ba038456b85452246186c1648a7c81c3019493c8e0e80bb009403287e71af601f4068892f0067038401980990792150c02e40e18a8e0f2c02e40d18e6a01943f38d7b131e15a489188470e16186c43b80d101c21bcc08840e1859227e2068c2c9161101f6012807d01a1035624d875f1d6d034603289d880fb1f9c032827b1256274490e8996804b01f408f80d1065a009203ec06500fa038430840d18236375a066c7e700d20d2453d407d844a08d403387e7023e019408d800b000200ec06682a91a8605ac339829524ee13ac03e87b5066d03161a4810880cf00ec0018019010a0b243f380650c2235440338069151600044a3893b128624c412d80e100d6350430d8d7b006631bc2a28abb144a46da033c0850c22354408f812105920a143f3806500ce220c0dc80d109ba0312068ca370a123b3c2858693042205b2062cd510fce019462b811b044a002c070806b00ee03b41e380c480cf02143088d510c22000408d806700d603b2057c38f0d1a032494a407f80f21844311914b00fe07b201bc011006d01c60388bba8107020c0c58191008206540328273059602bc91a84c0815f338c07d80d121c50206382862c809b03946fa851f23d5001600280d4808b18d490383e08007000c07784c30206040404080c90b5e089401d80ef09760b2407880f900ca03f4671861118ea0b040f780af0c461bf402291bd09621adc15c838710f6062438488830fa2111485b8ea1219626e46b7804d1ac1040e07c91d082032e9404040f98c22007c04040ef80f21f9c0019311148612f2001c049000503b679281ed0c2103a622084c081c71b6c36c82d31951036e308801f01a903265d280598192036c02c827881b7043402ccce300b103262f2803b1c860b2c6718de10bca00ec72182cb0bbe16ac0df824b00aa1ac425f40af8e02) (ReplayFast.packedGroup 5 0x660018057009200b461580351265004600c86110cf200ec16085af26220324001801100d7015c04a816302aa36c4142841f08e100fe671803e8043338c0104025804a0222033cce300d900c66718030805f0094017406599c603aa02fc02500bd01860128b4080bb0094928405b99c6018202cc025020d003e012800e80a7338c72e404f99c615fa026c02511ed012e01288e8808b009425e4043804a12fa020cf3b20f900fe2d7925b0afe014a01dc02501b5009e01282ca802b138c6b7400d801a00941a98026801b00545fb800d17e22ffc29c8bb505c22b1a013c025121600545fb8bb50e8600345f88a4121e606a4265806880370094261401597c200545da8bfd001a2fc445f8a410a5601a200ad20f134d00364d38be1002a483c45f800d176900565da8015075a269c6b6813a802b00545fb80fd00362ffc1a98a4119962f8200dcbf71c5a2f82006c00d148100167e580050036433c01d80272175001600280f48073474478a8eb521763f2c2d3801b07de1e943ff8038807700fc78a8bed000b00ec002403f8032125470090c480733f2c2d38f15118e433a013c9c90fae125c22480f51e29006e11280dc801b00345fb801b19950036006801b878e009a006cbfd00ca242c05e88cf16221584465801b001a008200dc065121602f45fe82290036080401c401b80ca006c4854039815a15b45ff401b81862f8200ac025121500360068281001a039c02282670562010c1b2801500362694020805b007200fc39180a6808301141338365001a039c00a801b0562010c4d28ce305be13b40478e5d007d00e6158804306ca011400680e7002a006c4d282670542016c939803f04322d7a00dc26702f6273c57080870e460a849394015808a099c1b2800d05922d3c158801b0142005496180e8801b01141338365050a0d94022804f0072099c05b82b10086338c020800d134a00fc27682a1009901061588015009500e613380b705920a1401c804113b6021c07b872324e60a8474a816712dd013e022836504ce02dc164862101e6013c14280390082021c3cb8878809f01141338365050a011413380f306ca02dc158804319c600344d2803f00b21b6c027404d86ca0114671804d00ba00fc02c8679193d017613380b705920a14928804121861e6202dc365008a0ac400a826701ce032415083350b520a0a02cc04504ce0d9401f84ed19c6013416489ab1276016c4d4898b11b2269c4c2822d04c61b4c35386ee807f074c158801519c60d94022804d04ce0b24142803f00b20b7c3cb90e309790166133835d06b606d43918211043219ec33c823724e60a5c32d401586ca)) (q (ReplayFast.packedGroup 4 0x464c0ce815f013a2fec1f34011802e06e401b40058022005c308870100261be400f85af00060014007931103f200ec2b683a5041e0ae46a8805d003200544ad8160800b005c00186110e0200f400986f9003e16bc98882c103f200ec01783a5014a02ec15c8023000a3b2c0968f0c8027138c0094015802e00540098d6e802f003c00e801b002e0bb46c2801b002e369c0fb93250069007600d801705da003c11d92351b09005e020827500f2010400d80032622005c20b919b0c8e4bdc4694017801e015400b91f9027a0074021858f04de01940a0404381460502020c135000604e401f8041003607dc05840418006003c8498d5e8037006c01fc055001d006e0308611001e48d40079325007e000c00d823b050a308c6af81d509dd00fe007800300360e3c2d7864724b61d1c0228783007e013c105869500ce0ddc142403589ca011c274401b800602bc00192c70156039c2e18361041248d4940401980060184142400f8c220064001801b044a01e4546800f0dfe006c63a805b0c46382c021802700be03ec9398435040900b66c5899b1c31006600d80118c2219b43088701003e00ec16084490b5e4c4406480030cf20044024806b00e2010404c80931279004600886110cf21c042d7803b05824c4406480030032138c016806b128d) (q (ReplayFast.packedGroup 3 0x15b41f44007844a00140018417007e00040078561000e003459e8021009a08b403788610fe21dec89b825d1695001e0028003082e001c000801100e6002c0348a83009617541168e608023001401f80010006105c0038029001e004400b8013022a00b486384ef12b6018c54e815f0106175415583e90071004e1398001807e0ac40028003082e005c00881c7050a04cc1338013035e09a404d80f50c0a00ac5c58019000e09543ce912f00022a744ad814f002a0672000c001213e1a94122902480330144019809e8027000c0028417002e1fd40099103001200540e5800b127500568c9815f17f5004e20b800712c2) (ReplayFast.packedGroup 2 0x78611000a000400383db0006009c99291d10e8e1e0c01f822500f2025c103820b008a438c8a58623016649cc02c805316b1001e63a874700f2033a002c6790003003c000800500aa09d401380df0006262437380310bf632e4105928c8003009c0028017000600fc000800f000e440c004802502be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31749 : (runProg 6 (evenMask 217) (s31749,get4 s31749 0) p31749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7338 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z5098,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R Z5790 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R Z6588 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3861,(R Z7639 u110 110),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5328 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1897,(R Z6016 u110 110),Z1897,Z1897⟩,⟨(R u63 Z3024 63),(R Z6788 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4840 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1295,(R Z5454 u96 96),Z1295,Z1295⟩,⟨Z2229,(R Z6190 u82 82),Z2229,Z2229⟩,⟨(R u118 Z3221 118),Z6974,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4990 u12 12),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1435 84),Z5641,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2521 49),Z6410,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3413,Z7151,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7429 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z5134,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1752 106),Z5824,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2847 127),(R Z6660 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4069 u12 12),Z7666,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z5353 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1990,Z6058,Z1990,Z1990⟩,⟨Z3080,(R Z6834 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4912 u12 12) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R Z5503 u120 120),Z1317,Z1317⟩,⟨Z2301,(R Z6230 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3256 127),Z7006,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z5015 u12 12),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1491,(R (R Z5677 u102 102) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z6448,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z7199 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,Z7458,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5154 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5870 u120 120),Z1813,Z1813⟩,⟨(R u113 Z2940 113),(R Z6714 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z267,Z4414,(R Z7707 u108 108),Z267⟩,⟨(R u88 Z1159 88),(R Z5376 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6100,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3115,Z6890,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4947 u12 12) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5538 u96 96),Z1356,Z1356⟩,⟨Z2358,Z6272,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7052 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R Z5042 u12 12),Z671,Z671⟩,⟨Z1511,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1511,Z1511⟩,⟨(R u113 Z2623 113),Z6494,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,(R Z7237 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R Z7583 u108 108),(R u65 Z118 65)⟩,⟨(R Z939 u20 20),(R Z5184 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1845 104),Z5968,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2991 u42 42),Z6745,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4752 u86 86),(R (R Z7759 u108 108) u110 110),(R u15 Z308 15)⟩,⟨Z1264,(R Z5406 u86 86),Z1264,Z1264⟩,⟨(R u106 Z2172 106),Z6148,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),Z6922,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z499,(R Z4969 u12 12),Z499,Z499⟩,⟨Z1392,Z5572,Z1392,Z1392⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z3351,(R Z7113 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z703,(R Z5075 u86 86),Z703,Z703⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5758 u102 102) u120 120),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2687,Z6546,Z2687,Z2687⟩,⟨Z3595,(R (R Z7267 u82 82) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7354,(R u1 Z7 1)⟩,⟨(R u79 Z743 79),(R Z5106 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z6600,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u84 Z179 84),Z3868,Z7644,(R u84 Z179 84)⟩,⟨Z1025,(R Z5332 u86 86),Z1025,Z1025⟩,⟨(R Z1919 u102 102),Z6028,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3049 127),Z6809,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4859 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1299,(R Z5463 u96 96),Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R Z6198 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3237 63),Z6979,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z562,(R Z5000 u12 12),Z562,Z562⟩,⟨Z1447,(R Z5653 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6418,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7171,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7434,Z35⟩,⟨(R u15 Z761 15),(R (R Z5139 u96 96) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1770,(R Z5832 u120 120),Z1770,Z1770⟩,⟨(R Z2855 u120 120),Z6672,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4081 u12 12),(R Z7679 u108 108),(R u65 Z232 65)⟩,⟨Z1084,(R (R Z5360 u86 86) u120 120),Z1084,Z1084⟩,⟨(R u104 Z2006 104),Z6068,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3087,(R Z6843 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),(R Z4917 u12 12),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5510 u96 96),Z1324,Z1324⟩,⟨Z2318,Z6242,Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R (R Z7027 u108 108) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5019 u12 12),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5700,Z1497,Z1497⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6458,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3498,(R Z7218 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7465,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1818,Z5914,Z1818,Z1818⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z272,Z4568,(R (R Z7723 u108 108) u110 110),Z272⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5380 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2096,Z6110,Z2096,Z2096⟩,⟨(R Z3121 u108 108),(R Z6905 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4951 u12 12) u86 86),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1369,(R Z5542 u102 102),Z1369,Z1369⟩,⟨Z2368,(R Z6280 u110 110),Z2368,Z2368⟩,⟨(R u127 Z3296 127),Z7071,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z684,(R Z5046 u12 12),Z684,Z684⟩,⟨Z1515,(R Z5728 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2634 113),Z6504,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R (R Z7244 u82 82) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7596,(R u65 Z129 65)⟩,⟨(R u84 Z949 84),Z5188,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1851 104),Z5986,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u106 Z3001 106),(R Z6752 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4785 u86 86),Z7767,(R u15 Z318 15)⟩,⟨Z1282,(R (R Z5412 u86 86) u120 120),Z1282,Z1282⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6156 u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3166 127),Z6936,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4974 u12 12),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1398,Z5579,Z1398,Z1398⟩,⟨(R Z2478 u40 40),Z6320,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,Z7118,Z3357,Z3357⟩⟩,⟨⟨Z711,(R (R Z5079 u86 86) u102 102),Z711,Z711⟩,⟨(R (R Z1552 u86 86) u96 96),Z5774,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2700,(R Z6556 u110 110),Z2700,Z2700⟩,⟨Z3614,(R (R Z7284 u82 82) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7361,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R Z5112 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z6612 u108 108),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨Z185,Z3880,Z7651,Z185⟩,⟨Z1048,(R (R Z5337 u86 86) u120 120),Z1048,Z1048⟩,⟨Z1929,(R Z6036 u82 82),Z1929,Z1929⟩,⟨(R u127 Z3057 127),Z6818,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,(R (R Z4873 u102 102) u120 120),Z390,Z390⟩,⟨Z1303,(R Z5470 u120 120),Z1303,Z1303⟩,⟨Z2247,(R Z6210 u82 82),Z2247,Z2247⟩,⟨(R u127 Z3248 127),(R Z6987 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,(R (R Z5006 u12 12) u96 96),Z602,Z602⟩,⟨Z1470,(R (R Z5660 u96 96) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z6430 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R (R Z7183 u82 82) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,Z7441,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z5144 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6680 u108 108),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4119 u12 12),Z7686,(R u65 Z239 65)⟩,⟨Z1129,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1129,Z1129⟩,⟨Z2029,Z6080,Z2029,Z2029⟩,⟨Z3094,Z6853,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4937 u12 12) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R Z5521 u96 96),Z1333,Z1333⟩,⟨(R Z2344 u110 110),Z6250,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3265 63),(R Z7033 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5025 u12 12) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1502,(R Z5712 u96 96),Z1502,Z1502⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6474 u108 108),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3519,(R Z7226 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7485 u110 110),(R u1 Z90 1)⟩,⟨(R Z886 u20 20),(R Z5163 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1826,Z5942,Z1826,Z1826⟩,⟨(R u113 Z2958 113),Z6728,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4735 u12 12) u86 86),(R Z7729 u110 110),(R Z295 u102 102)⟩,⟨Z1238,(R (R Z5386 u86 86) u102 102),Z1238,Z1238⟩,⟨(R u106 Z2110 106),Z6122,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3127 63),(R Z6909 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,(R Z4956 u12 12),Z486,Z486⟩,⟨Z1376,Z5549,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6292,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z7096,Z3319,Z3319⟩⟩,⟨⟨Z690,(R (R Z5051 u12 12) u120 120),Z690,Z690⟩,⟨Z1519,(R (R Z5747 u96 96) u120 120),Z1519,Z1519⟩,⟨Z2652,(R Z6518 u110 110),Z2652,Z2652⟩,⟨Z3568,(R Z7249 u82 82),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z154,Z3832,Z7611,Z154⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5314 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1868 u108 108),Z5994,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3006,(R (R Z6759 u82 82) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z335 79),Z4803,Z7795,(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5416 u86 86) u120 120),Z1287,Z1287⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨Z3200,Z6943,Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4978 u12 12),Z512,Z512⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5584 u120 120),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u49 Z2510 49),(R Z6336 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,(R Z7124 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R Z720 u110 110),(R Z5084 u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5780 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2718 49),Z6568,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,Z7295,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7424,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z5127 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1734 u42 42),(R (R Z5811 u102 102) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3885,Z7659,Z194⟩,⟨Z1065,(R (R Z5341 u86 86) u96 96),Z1065,Z1065⟩,⟨(R (R Z1948 u40 40) u54 54),Z6050,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3068,Z6826,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z394 104),(R Z4908 u12 12),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1307,(R (R Z5478 u102 102) u120 120),Z1307,Z1307⟩,⟨(R Z2263 u42 42),(R (R Z6218 u82 82) u110 110),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5010 u12 12) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1480,(R Z5669 u120 120),Z1480,Z1480⟩,⟨(R u113 Z2540 113),Z6440,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7192 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7448 u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),(R Z5148 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1799,(R Z5863 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2920 49),(R Z6692 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z256,(R Z4263 u86 86),(R Z7693 u110 110),Z256⟩,⟨(R Z1154 u24 24),(R (R (R Z5370 u86 86) u96 96) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2074 104),(R Z6088 u110 110),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3106,(R Z6877 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4941 u12 12) u86 86) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1339 u82 82),Z5530,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2351,Z6258,Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7042 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5030 u12 12),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R Z5716 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2598 49),Z6482,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R Z7230 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7573 u108 108),(R u1 Z104 1)⟩,⟨Z917,Z5179,Z917,Z917⟩,⟨Z1833,Z5958,Z1833,Z1833⟩,⟨Z2987,Z6736,Z2987,Z2987⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4741 u12 12),Z7740,(R (R Z299 u86 86) u102 102)⟩,⟨Z1257,(R Z5392 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2116 106),Z6134,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),(R Z6916 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4964 u12 12),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1387,(R (R Z5556 u102 102) u120 120),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6306,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z7107,Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z5055 u12 12) u120 120),Z695,Z695⟩,⟨Z1532,(R (R Z5751 u96 96) u120 120),Z1532,Z1532⟩,⟨(R Z2671 u20 20),Z6534,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3582,(R Z7256 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3848,(R Z7629 u110 110),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1005 84),(R (R Z5318 u86 86) u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u106 Z3010 106),Z6782,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4817 u102 102),(R (R Z7843 u108 108) u110 110),(R u79 Z344 79)⟩,⟨Z1291,Z5427,Z1291,Z1291⟩,⟨Z2204,(R Z6176 u82 82),Z2204,Z2204⟩,⟨(R u118 Z3208 118),(R Z6966 u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4986 u12 12),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1428 84),(R (R Z5605 u96 96) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2516 49),Z6402,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3395,Z7134,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z5091 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5784,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6580,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3633,(R Z7302 u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7340,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z5103,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R Z5791 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3863,Z7640,(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),(R (R Z5329 u86 86) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z6790,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4849 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,(R (R Z5455 u96 96) u102 102),Z1296,Z1296⟩,⟨Z2230,(R Z6192 u82 82),Z2230,Z2230⟩,⟨(R Z3226 u110 110),Z6976,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4991 u12 12) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1436,Z5645,Z1436,Z1436⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R Z7163 u108 108) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7430 u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),(R Z5135 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1753 106),Z5826,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2849 127),Z6662,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4071 u12 12),(R Z7673 u108 108),(R u65 Z225 65)⟩,⟨Z1075,(R (R Z5354 u86 86) u102 102),Z1075,Z1075⟩,⟨(R Z2001 u40 40),Z6062,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3082,Z6836,Z3082,Z3082⟩⟩,⟨⟨Z406,(R Z4913 u12 12),Z406,Z406⟩,⟨Z1318,Z5504,Z1318,Z1318⟩,⟨Z2303,(R Z6232 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R Z7011 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z5016 u12 12),Z618,Z618⟩,⟨Z1494,(R Z5678 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2549 49),Z6450,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R Z7215 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7462,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5155,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,Z5875,Z1814,Z1814⟩,⟨(R u113 Z2943 113),Z6716,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z268,Z4415,(R Z7708 u110 110),Z268⟩,⟨(R u88 Z1161 88),(R Z5377 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z6102 u82 82),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R Z3118 u108 108),(R Z6896 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,(R (R Z4948 u12 12) u86 86),Z459,Z459⟩,⟨Z1364,(R (R Z5539 u96 96) u120 120),Z1364,Z1364⟩,⟨Z2362,(R Z6274 u108 108),Z2362,Z2362⟩,⟨(R u63 Z3274 63),Z7057,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,(R Z5043 u12 12),Z676,Z676⟩,⟨Z1512,(R (R Z5723 u96 96) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2624 113),Z6496,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7238 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7584 u110 110),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z5185,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1847,Z5970,Z1847,Z1847⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R Z7760 u108 108),(R u15 Z309 15)⟩,⟨Z1265,(R Z5408 u86 86),Z1265,Z1265⟩,⟨(R u106 Z2182 106),(R Z6150 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3163 127),(R Z6927 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4970 u12 12) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1393,Z5573,Z1393,Z1393⟩,⟨Z2466,Z6317,Z2466,Z2466⟩,⟨Z3352,(R Z7114 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z5076 u86 86),Z705,Z705⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5759 u102 102),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u84 Z2688 84),Z6548,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3598,(R (R Z7268 u82 82) u110 110),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7357 u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z5109,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z6606,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z3874,(R Z7647 u108 108),(R u84 Z181 84)⟩,⟨Z1038,(R Z5334 u86 86),Z1038,Z1038⟩,⟨(R Z1920 u102 102),Z6030,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3050 127),(R Z6813 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4865 u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1300,(R Z5464 u102 102),Z1300,Z1300⟩,⟨(R Z2237 u108 108),(R Z6200 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3238 63),Z6981,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z593,(R (R Z5002 u12 12) u96 96),Z593,Z593⟩,⟨Z1452,(R (R Z5654 u96 96) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6420,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7173 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7436,(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R Z5140 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1774,Z5833,Z1774,Z1774⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6674 u108 108) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4085 u12 12) u102 102),(R Z7681 u108 108),(R u65 Z233 65)⟩,⟨Z1093,(R Z5361 u86 86),Z1093,Z1093⟩,⟨(R u104 Z2007 104),Z6070,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3088,Z6845,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4918 u12 12) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1326,Z5511,Z1326,Z1326⟩,⟨Z2319,Z6244,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z7028 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5020 u12 12),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5702 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6460,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R (R Z7222 u82 82) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,Z7467,(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1820,Z5915,Z1820,Z1820⟩,⟨(R u113 Z2953 113),Z6721,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R Z4578 u120 120),(R Z7724 u108 108),Z275⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z5381 u86 86),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R Z2104 u42 42),Z6112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3122 u108 108),(R Z6906 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4952 u12 12),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1370,Z5543,Z1370,Z1370⟩,⟨(R Z2373 u42 42),Z6282,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7074,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z686,(R Z5047 u12 12),Z686,Z686⟩,⟨Z1516,(R Z5738 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z6512,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R Z7245 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7600 u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z951 84),Z5189,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1856 104),Z5988,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3002,(R Z6753 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),(R Z4789 u86 86),(R (R Z7787 u108 108) u110 110),(R u15 Z320 15)⟩,⟨Z1283,(R Z5413 u86 86),Z1283,Z1283⟩,⟨(R (R u106 Z2186 106) u108 108),Z6158,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3177,Z6938,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z504 106),(R Z4975 u12 12),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨(R Z2479 u40 40),Z6328,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨Z714,(R Z5080 u86 86),Z714,Z714⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,⟨(R u49 Z2712 49),Z6558,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,(R (R Z7286 u82 82) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,Z7411,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z5113,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5808 u102 102) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z6614 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z186 84),Z3881,(R Z7655 u108 108),(R u84 Z186 84)⟩,⟨Z1049,(R Z5338 u86 86),Z1049,Z1049⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u127 Z3061 127),Z6819,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4874 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,⟨Z2248,(R Z6212 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3249 127),(R Z6988 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,(R (R Z5007 u12 12) u96 96),Z603,Z603⟩,⟨Z1471,(R Z5661 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R Z6432 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7185 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7443,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R (R Z5145 u96 96) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1789,Z5856,Z1789,Z1789⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6686 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R Z4126 u86 86),Z7688,Z244⟩,⟨Z1141,(R (R Z5365 u86 86) u96 96),Z1141,Z1141⟩,⟨(R u104 Z2061 104),(R Z6082 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3096,Z6855,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4938 u12 12) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),Z5522,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2345 u110 110),Z6252,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),Z7035,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5026 u12 12) u102 102) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,(R Z5713 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2575 113),(R Z6476 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7227 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7487,(R u1 Z91 1)⟩,⟨(R Z887 u20 20),(R Z5164 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,Z5950,Z1827,Z1827⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4737 u12 12),Z7731,(R (R Z296 u86 86) u102 102)⟩,⟨Z1241,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1241,Z1241⟩,⟨(R u106 Z2112 106),Z6128,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3128 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z488,(R (R Z4957 u12 12) u102 102),Z488,Z488⟩,⟨Z1377,(R Z5551 u102 102),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6298,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨Z691,(R Z5052 u12 12),Z691,Z691⟩,⟨Z1520,(R Z5748 u96 96),Z1520,Z1520⟩,⟨Z2659,(R Z6520 u110 110),Z2659,Z2659⟩,⟨Z3575,(R (R Z7252 u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3842,(R (R Z7623 u108 108) u110 110),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5315 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u106 Z3007 106),(R Z6761 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4813,(R (R Z7808 u108 108) u110 110),(R u79 Z340 79)⟩,⟨Z1288,(R Z5420 u96 96),Z1288,Z1288⟩,⟨Z2191,(R Z6170 u82 82),Z2191,Z2191⟩,⟨(R Z3201 u54 54),Z6959,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4980 u12 12) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5586,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u49 Z2511 49),Z6338,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z7125,Z3378,Z3378⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5085 u86 86) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5781,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6570,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7296,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7425,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),Z5128,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1735,(R Z5812 u102 102),Z1735,Z1735⟩,⟨(R u63 Z2815 63),(R Z6654 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7662 u108 108),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R (R Z5349 u86 86) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6052,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3071,Z6828,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4909 u12 12),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1308,Z5483,Z1308,Z1308⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6220 u82 82) u110 110),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3253 127),(R Z6996 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5011 u12 12) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1481,Z5671,Z1481,Z1481⟩,⟨Z2541,Z6445,Z2541,Z2541⟩,⟨Z3467,(R Z7194 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7450,(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z5151,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1800,Z5864,Z1800,Z1800⟩,⟨(R u49 Z2921 49),(R Z6700 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,(R Z4267 u86 86),Z7694,Z261⟩,⟨Z1155,(R (R Z5371 u86 86) u96 96),Z1155,Z1155⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6090,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3108,Z6882,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4942 u12 12) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1340 u82 82),Z5531,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2352,Z6260,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7043 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5032 u12 12),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R Z5719 u96 96) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2610 49),Z6484,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3533,(R (R Z7233 u82 82) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7577,(R u65 Z115 65)⟩,⟨Z934,Z5181,Z934,Z934⟩,⟨Z1834,(R Z5962 u82 82),Z1834,Z1834⟩,⟨(R Z2988 u42 42),Z6737,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,(R Z4745 u12 12),(R Z7743 u108 108),Z300⟩,⟨Z1259,(R Z5393 u86 86),Z1259,Z1259⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z6917,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z496,(R Z4966 u12 12),Z496,Z496⟩,⟨Z1388,(R Z5557 u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6310,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7108,Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z5056 u12 12),Z696,Z696⟩,⟨Z1533,(R Z5755 u102 102),Z1533,Z1533⟩,⟨Z2681,Z6536,Z2681,Z2681⟩,⟨Z3585,(R (R Z7260 u82 82) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3849,Z7631,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1006 84),(R Z5323 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1886,(R Z6010 u108 108),Z1886,Z1886⟩,⟨(R u106 Z3011 106),Z6783,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4824,(R (R Z7845 u108 108) u110 110),(R u79 Z346 79)⟩,⟨Z1292,Z5429,Z1292,Z1292⟩,⟨Z2212,(R Z6182 u82 82),Z2212,Z2212⟩,⟨(R u118 Z3212 118),Z6970,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4987 u12 12),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1429 84),(R Z5614 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2517 49),Z6404,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),Z5092,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1627 u24 24),Z5785,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6582 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3635,Z7304,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7343,(R u1 Z5 1)⟩,⟨(R u15 Z741 15),(R Z5104 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z6592,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z176,Z3864,Z7642,Z176⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5330 u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1912,Z6020,Z1912,Z1912⟩,⟨(R u63 Z3037 63),Z6806,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4850 u96 96) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R Z5460 u96 96),Z1297,Z1297⟩,⟨Z2231,(R Z6194 u82 82),Z2231,Z2231⟩,⟨(R u63 Z3232 63),(R Z6977 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4992 u12 12),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1440 84),Z5648,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2525 113),Z6414,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7166 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7431,(R u65 Z31 65)⟩,⟨Z758,Z5136,Z758,Z758⟩,⟨(R Z1761 u102 102),Z5828,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2850 127),Z6664,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4075 u12 12),Z7677,(R u65 Z226 65)⟩,⟨Z1081,(R Z5355 u86 86),Z1081,Z1081⟩,⟨(R Z2002 u40 40),Z6064,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3085,Z6839,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),(R Z4915 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1320,Z5505,Z1320,Z1320⟩,⟨Z2304,Z6234,Z2304,Z2304⟩,⟨(R u127 Z3258 127),Z7013,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5017 u12 12),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨(R u49 Z2550 49),Z6454,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7216 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7463 u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5156,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5887 u82 82),Z1815,Z1815⟩,⟨(R u113 Z2946 113),Z6718,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z269,Z4416,Z7709,Z269⟩,⟨(R u88 Z1162 88),(R Z5378 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z6104 u82 82),Z2083,Z2083⟩,⟨Z3119,Z6900,Z3119,Z3119⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4949 u12 12) u86 86) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1366,(R Z5540 u96 96),Z1366,Z1366⟩,⟨Z2363,(R Z6276 u108 108),Z2363,Z2363⟩,⟨(R u127 Z3291 127),Z7067,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z679,(R (R Z5044 u12 12) u120 120),Z679,Z679⟩,⟨Z1513,(R (R Z5724 u96 96) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z6498,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7240 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7587,(R u65 Z127 65)⟩,⟨(R Z941 u20 20),Z5186,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨(R u106 Z2994 106),(R Z6749 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4758,(R Z7762 u108 108),(R u15 Z315 15)⟩,⟨Z1274,(R (R Z5409 u86 86) u120 120),Z1274,Z1274⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6152 u108 108),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3164 127),Z6929,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4971 u12 12),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨Z2467,Z6318,Z2467,Z2467⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩,⟨⟨Z708,(R (R Z5077 u86 86) u96 96),Z708,Z708⟩,⟨(R (R Z1550 u86 86) u96 96),Z5762,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u84 Z2693 84),(R Z6552 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3602,(R Z7271 u82 82),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R Z7358 u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z5110,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5804 u102 102) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z6608,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R Z7648 u110 110),(R u84 Z183 84)⟩,⟨Z1044,(R Z5335 u86 86),Z1044,Z1044⟩,⟨(R Z1922 u102 102),Z6032,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3051 127),Z6815,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4866,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1301,Z5467,Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R Z6202 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),Z6982,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z594,(R (R (R Z5003 u12 12) u96 96) u102 102),Z594,Z594⟩,⟨Z1456,(R Z5655 u96 96),Z1456,Z1456⟩,⟨(R u113 Z2529 113),Z6426,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R Z7177 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7439 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z5142 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,Z5853,Z1783,Z1783⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6676 u108 108) u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4097 u12 12),(R Z7682 u110 110),(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5362 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u104 Z2009 104),Z6072,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3091,Z6847,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z420 1),(R Z4919 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,(R Z5518 u120 120),Z1327,Z1327⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R Z7030 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5023 u12 12) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z5703,Z1500,Z1500⟩,⟨(R u113 Z2570 113),Z6470,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,(R (R Z7223 u82 82) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7479 u108 108) u110 110),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,Z5930,Z1821,Z1821⟩,⟨(R u113 Z2955 113),Z6722,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,Z4704,(R Z7726 u108 108),Z284⟩,⟨Z1235,(R (R Z5382 u86 86) u102 102),Z1235,Z1235⟩,⟨(R Z2107 u42 42),Z6118,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3123 u108 108),(R Z6907 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4953 u12 12),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1371,Z5545,Z1371,Z1371⟩,⟨(R Z2374 u42 42),Z6284,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨Z688,(R Z5049 u12 12),Z688,Z688⟩,⟨Z1517,(R Z5739 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2636 113),(R Z6514 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7247 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7602,Z139⟩,⟨(R u84 Z952 84),(R Z5190 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1857 104),Z5990,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u106 Z3003 106),(R Z6754 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4790 u86 86) u102 102),(R Z7788 u108 108),(R u79 Z328 79)⟩,⟨Z1285,(R Z5414 u86 86),Z1285,Z1285⟩,⟨(R (R u106 Z2187 106) u110 110),Z6160,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3196,(R Z6941 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4976 u12 12) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,(R Z5581 u120 120),Z1407,Z1407⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6330 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨Z718,(R Z5082 u86 86),Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5777,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2713 49),Z6560,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R (R Z7289 u82 82) u110 110),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7422,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z5114,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5809 u102 102),Z1712,Z1712⟩,⟨(R u63 Z2808 63),(R Z6616 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3882,(R Z7656 u110 110),(R u84 Z187 84)⟩,⟨Z1063,(R Z5339 u86 86),Z1063,Z1063⟩,⟨Z1933,Z6040,Z1933,Z1933⟩,⟨(R u127 Z3062 127),Z6820,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4905 u12 12) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1305,(R Z5473 u102 102),Z1305,Z1305⟩,⟨Z2250,(R (R Z6214 u82 82) u108 108),Z2250,Z2250⟩,⟨(R u127 Z3250 127),Z6989,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,(R (R Z5008 u12 12) u96 96),Z605,Z605⟩,⟨Z1478,(R Z5662 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R Z6436 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7187 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7444,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z5146 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,(R Z5857 u120 120),Z1796,Z1796⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6688 u108 108),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z247,(R Z4154 u102 102),Z7689,Z247⟩,⟨Z1142,(R (R Z5368 u86 86) u96 96),Z1142,Z1142⟩,⟨(R u104 Z2063 104),(R Z6084 u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3099,(R (R Z6874 u108 108) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4939 u12 12) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1336 u82 82),Z5528,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2347,Z6254,Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7040 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5027 u12 12) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R (R Z5714 u96 96) u120 120),Z1504,Z1504⟩,⟨Z2594,(R Z6478 u110 110),Z2594,Z2594⟩,⟨Z3525,(R Z7228 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,Z7567,(R u1 Z92 1)⟩,⟨(R Z888 u20 20),Z5170,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨Z2978,(R Z6731 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4738 u12 12),(R Z7736 u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1247,(R (R Z5388 u86 86) u102 102),Z1247,Z1247⟩,⟨(R u106 Z2113 106),Z6130,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3137 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4960 u12 12),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1381,(R Z5554 u102 102),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6300,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7102 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z692,(R Z5053 u12 12),Z692,Z692⟩,⟨Z1522,(R Z5749 u96 96),Z1522,Z1522⟩,⟨Z2664,Z6522,Z2664,Z2664⟩,⟨Z3578,(R (R Z7253 u82 82) u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3843,(R Z7624 u108 108),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5316 u86 86) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1873,Z5998,Z1873,Z1873⟩,⟨(R u106 Z3008 106),(R Z6763 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4815 u96 96),(R Z7809 u108 108),(R u79 Z341 79)⟩,⟨Z1289,Z5421,Z1289,Z1289⟩,⟨Z2197,(R Z6172 u82 82),Z2197,Z2197⟩,⟨(R Z3202 u54 54),Z6960,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4981 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1422 84),(R Z5598 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2514 49),Z6340,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z7127,Z3380,Z3380⟩⟩,⟨⟨(R Z722 u110 110),(R Z5086 u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5782,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6572,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3620,Z7297,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7426,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z5129 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u42 42),(R Z5813 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2826 63),(R Z6656 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4059 u12 12) u86 86),(R Z7663 u110 110),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z5350 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z3075,Z6829,Z3075,Z3075⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4910 u12 12) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1311,Z5484,Z1311,Z1311⟩,⟨Z2295,(R Z6222 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5012 u12 12) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1482,(R Z5674 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z6446,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R (R Z7197 u82 82) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7452,(R u1 Z45 1)⟩,⟨(R u79 Z793 79),Z5152,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,Z5865,Z1809,Z1809⟩,⟨(R u49 Z2927 49),Z6706,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,(R (R Z4302 u86 86) u120 120),Z7696,Z262⟩,⟨(R u88 Z1156 88),(R (R Z5372 u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6092,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3110,(R Z6884 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4943 u12 12) u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5532 u96 96),Z1341,Z1341⟩,⟨Z2356,Z6264,Z2356,Z2356⟩,⟨(R u63 Z3271 63),(R Z7044 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5034 u12 12),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R (R Z5720 u96 96) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6490,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R (R Z7234 u82 82) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,Z7578,(R u65 Z116 65)⟩,⟨Z935,Z5182,Z935,Z935⟩,⟨Z1838,(R Z5964 u82 82),Z1838,Z1838⟩,⟨(R Z2989 u42 42),Z6738,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4747 u12 12),Z7745,(R u15 Z302 15)⟩,⟨Z1260,(R Z5404 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2170 106),Z6140,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),Z6920,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z497,(R Z4967 u12 12),Z497,Z497⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6312,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z7109,Z3326,Z3326⟩⟩,⟨⟨Z697,(R Z5073 u86 86),Z697,Z697⟩,⟨Z1536,(R Z5756 u102 102),Z1536,Z1536⟩,⟨(R u84 Z2682 84),Z6538,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3589,(R Z7262 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3854,Z7633,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5326 u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1894,(R Z6012 u108 108),Z1894,Z1894⟩,⟨Z3013,Z6784,Z3013,Z3013⟩⟩,⟨⟨Z353,(R Z4827 u96 96),(R Z7847 u108 108),Z353⟩,⟨Z1293,Z5433,Z1293,Z1293⟩,⟨Z2214,(R Z6184 u82 82),Z2214,Z2214⟩,⟨(R u118 Z3214 118),Z6971,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4988 u12 12) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z5615,Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z6406,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,Z7142,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R Z5093 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R Z5786 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6584 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7331,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7348 u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z5105,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5794 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6598,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u84 Z177 84),Z3866,Z7643,(R u84 Z177 84)⟩,⟨Z1023,(R (R Z5331 u86 86) u102 102),Z1023,Z1023⟩,⟨(R Z1918 u102 102),Z6026,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3045 127),Z6808,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4857 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z5462 u96 96),Z1298,Z1298⟩,⟨Z2235,(R Z6196 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3234 63),(R Z6978 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4993 u12 12) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1443 u96 96),(R Z5650 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2526 113),Z6416,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7169 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,Z7433,(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R Z5138 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5829 u120 120),Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z6670,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4077 u12 12) u96 96),(R (R Z7678 u108 108) u110 110),(R u65 Z227 65)⟩,⟨Z1082,(R Z5359 u86 86),Z1082,Z1082⟩,⟨(R u104 Z2004 104),Z6066,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3086,Z6840,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),(R Z4916 u12 12),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1321,Z5509,Z1321,Z1321⟩,⟨Z2317,Z6236,Z2317,Z2317⟩,⟨(R u127 Z3259 127),Z7015,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5018 u12 12) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R Z5699 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2551 49),Z6456,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7217 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7464 u110 110),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z5890,Z1817,Z1817⟩,⟨(R u113 Z2947 113),Z6719,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z270,Z4566,Z7711,Z270⟩,⟨Z1181,(R (R Z5379 u86 86) u120 120),Z1181,Z1181⟩,⟨Z2095,Z6106,Z2095,Z2095⟩,⟨(R Z3120 u108 108),(R Z6901 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4950 u12 12) u86 86),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1367,(R Z5541 u96 96),Z1367,Z1367⟩,⟨Z2364,(R Z6278 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3293 127),Z7070,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,(R Z5045 u12 12),Z682,Z682⟩,⟨Z1514,(R Z5726 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2633 113),Z6500,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,(R (R Z7243 u82 82) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7592 u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z948 84),(R Z5187 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1850 104),Z5982,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u106 Z2997 106),(R Z6751 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4759 u102 102),(R Z7763 u110 110),(R u15 Z317 15)⟩,⟨Z1280,(R Z5411 u86 86),Z1280,Z1280⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6154 u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3165 127),Z6934,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,(R Z4973 u12 12),Z502,Z502⟩,⟨Z1395,Z5577,Z1395,Z1395⟩,⟨Z2477,Z6319,Z2477,Z2477⟩,⟨Z3355,Z7117,Z3355,Z3355⟩⟩,⟨⟨Z709,(R Z5078 u86 86),Z709,Z709⟩,⟨(R Z1551 u86 86),Z5766,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2694 u120 120),(R Z6554 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3613,(R (R (R Z7283 u82 82) u108 108) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z7359,(R u1 Z15 1)⟩,⟨(R u79 Z746 79),Z5111,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5805 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z6610 u108 108),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u84 Z184 84),Z3879,Z7649,(R u84 Z184 84)⟩,⟨Z1046,(R Z5336 u86 86),Z1046,Z1046⟩,⟨Z1923,(R Z6034 u82 82),Z1923,Z1923⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4871 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,Z5468,Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R Z6204 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3247 63),Z6984,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z599,(R (R Z5004 u12 12) u96 96),Z599,Z599⟩,⟨Z1464,(R Z5659 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z7178 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7440 u110 110),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z5143 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1786,(R Z5854 u120 120),Z1786,Z1786⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6678 u108 108),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4117 u12 12),(R Z7684 u110 110),(R u65 Z238 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5363 u86 86) u96 96),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u104 Z2010 104),Z6078,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3093,(R Z6851 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R Z4920 u12 12),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,Z5519,Z1330,Z1330⟩,⟨(R Z2342 u110 110),Z6248,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3264,(R Z7031 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5024 u12 12) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1501,(R (R Z5708 u96 96) u102 102),Z1501,Z1501⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6472,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3517,(R Z7224 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7480 u108 108),(R u1 Z89 1)⟩,⟨(R Z885 u20 20),(R (R Z5162 u102 102) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z5934 u108 108),Z1822,Z1822⟩,⟨(R u113 Z2956 113),(R Z6726 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4733 u12 12),(R Z7727 u110 110),(R Z294 u86 86)⟩,⟨Z1236,(R (R Z5385 u86 86) u102 102),Z1236,Z1236⟩,⟨(R Z2108 u42 42),Z6120,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3126 63),(R Z6908 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4955 u12 12) u96 96),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1375,Z5547,Z1375,Z1375⟩,⟨Z2401,Z6290,Z2401,Z2401⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z5050 u12 12),Z689,Z689⟩,⟨Z1518,(R Z5743 u96 96),Z1518,Z1518⟩,⟨Z2647,(R Z6516 u108 108),Z2647,Z2647⟩,⟨Z3566,(R Z7248 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z7604,Z141⟩,⟨Z969,(R Z5313 u86 86),Z969,Z969⟩,⟨(R u104 Z1863 104),Z5992,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3004,(R Z6755 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4796 u86 86) u120 120),(R Z7790 u108 108),(R u79 Z331 79)⟩,⟨Z1286,(R (R Z5415 u86 86) u120 120),Z1286,Z1286⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6166,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3199 u54 54),(R Z6942 u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z506,(R Z4977 u12 12),Z506,Z506⟩,⟨(R (R Z1415 u12 12) u20 20),Z5582,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u49 Z2509 49),(R Z6332 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7123 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u110 110),(R Z5083 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5779,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),Z6566,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,(R Z7291 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7423,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z5118 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1733 u42 42),(R Z5810 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 Z2811 63),Z6620,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z189,Z3883,Z7657,Z189⟩,⟨Z1064,(R Z5340 u86 86),Z1064,Z1064⟩,⟨Z1942,Z6042,Z1942,Z1942⟩,⟨(R u127 Z3063 127),(R Z6824 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4907 u12 12),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1306,(R Z5477 u102 102),Z1306,Z1306⟩,⟨Z2259,(R (R Z6216 u82 82) u108 108),Z2259,Z2259⟩,⟨(R u127 Z3251 127),Z6991,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z612,(R (R (R Z5009 u12 12) u96 96) u120 120),Z612,Z612⟩,⟨Z1479,(R Z5663 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6438,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R Z7190 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,Z7445,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z5147 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1798,Z5858,Z1798,Z1798⟩,⟨Z2912,(R Z6690 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z249,(R Z4259 u86 86),(R Z7692 u108 108),Z249⟩,⟨(R Z1153 u24 24),(R (R Z5369 u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2065 104),(R Z6086 u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3101,(R Z6875 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4940 u12 12) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),(R Z5529 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2350,Z6256,Z2350,Z2350⟩,⟨(R u63 Z3268 63),(R Z7041 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5028 u12 12) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1505,(R Z5715 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2597 49),(R Z6480 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R Z7229 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z7568,(R u1 Z102 1)⟩,⟨Z889,Z5178,Z889,Z889⟩,⟨Z1832,Z5956,Z1832,Z1832⟩,⟨(R Z2986 u42 42),Z6735,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4740 u12 12) u96 96),Z7738,(R (R Z298 u86 86) u102 102)⟩,⟨Z1256,(R (R Z5389 u86 86) u102 102),Z1256,Z1256⟩,⟨(R u106 Z2115 106),Z6132,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z6914 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4962 u12 12),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,(R Z5555 u102 102),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6302,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z7106,Z3322,Z3322⟩⟩,⟨⟨Z694,(R (R Z5054 u12 12) u120 120),Z694,Z694⟩,⟨Z1523,(R (R Z5750 u96 96) u120 120),Z1523,Z1523⟩,⟨(R Z2670 u20 20),Z6524,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3579,(R Z7254 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z7626 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5317 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1875,Z6000,Z1875,Z1875⟩,⟨Z3009,Z6781,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z343 79),Z4816,(R Z7812 u110 110),(R u79 Z343 79)⟩,⟨Z1290,Z5426,Z1290,Z1290⟩,⟨Z2198,(R Z6174 u82 82),Z2198,Z2198⟩,⟨(R Z3203 u54 54),Z6961,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4982 u12 12) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R Z5604 u96 96),Z1423,Z1423⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨(R Z723 u110 110),(R Z5087 u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5783 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6578,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3632,Z7299,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7428,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z5130,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),(R (R Z5814 u102 102) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2846 127),(R Z6658 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4061 u12 12),Z7664,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R Z5352 u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1989,Z6056,Z1989,Z1989⟩,⟨Z3079,Z6830,Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4911 u12 12),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1315,(R Z5500 u120 120),Z1315,Z1315⟩,⟨Z2300,(R Z6224 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7000,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5013 u12 12),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1490,(R Z5676 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6447,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R (R Z7198 u82 82) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,Z7453,(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z5153,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1812,(R Z5869 u120 120),Z1812,Z1812⟩,⟨(R u49 Z2932 49),Z6708,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z263,Z4413,Z7702,Z263⟩,⟨(R u88 Z1158 88),(R (R Z5373 u86 86) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6098,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3112,Z6889,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4946 u12 12) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5533 u96 96) u102 102),Z1343,Z1343⟩,⟨Z2357,Z6270,Z2357,Z2357⟩,⟨(R u63 Z3272 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R Z5035 u12 12),Z669,Z669⟩,⟨Z1509,(R (R Z5721 u96 96) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6492,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7235 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7580,(R u65 Z117 65)⟩,⟨(R Z938 u20 20),Z5183,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u40 40),Z5966,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2990 u42 42),Z6739,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4749 u12 12),Z7747,(R u15 Z305 15)⟩,⟨Z1262,(R (R Z5405 u86 86) u120 120),Z1262,Z1262⟩,⟨(R u106 Z2171 106),Z6146,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),Z6921,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4968 u12 12) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1390,Z5565,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6314,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7110,Z3327,Z3327⟩⟩,⟨⟨Z702,(R Z5074 u86 86),Z702,Z702⟩,⟨Z1545,(R Z5757 u102 102),Z1545,Z1545⟩,⟨(R u84 Z2683 84),Z6540,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3591,(R Z7264 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z172,Z3860,(R Z7638 u108 108),Z172⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5327 u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1896,(R Z6014 u110 110),Z1896,Z1896⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨Z354,Z4836,Z354,Z354⟩,⟨Z1294,Z5444,Z1294,Z1294⟩,⟨Z2215,(R Z6186 u82 82),Z2215,Z2215⟩,⟨(R u118 Z3218 118),Z6972,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4989 u12 12),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1434 84),Z5639,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2520 49),Z6408,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z729 15),Z5094,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1629,(R Z5787 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2739 113),(R Z6586 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7332,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31749 ok31749)
