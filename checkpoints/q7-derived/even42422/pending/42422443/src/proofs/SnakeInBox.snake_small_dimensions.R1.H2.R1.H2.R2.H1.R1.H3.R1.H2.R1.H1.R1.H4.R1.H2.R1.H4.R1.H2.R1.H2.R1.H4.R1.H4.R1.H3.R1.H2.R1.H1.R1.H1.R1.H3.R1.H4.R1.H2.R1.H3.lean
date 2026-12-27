import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s26269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706837548) (lf 57349) (lf 57349)) (node (lf 12684992677) (lf 8043555127638289121320) (lf 12684992677) (lf 12684992677)) (node (lf 133605361361107) (lf 1008911876090331200) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 7453376408669798318116) (lf 7986667575) (lf 7986667575))) (node (node (lf 94568470102148) (lf 954870335600754742) (lf 94568470102148) (lf 94568470102148)) (node (lf 65424633258023) (lf 9150539916047970631720) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960977551514) (lf 8265123246295321624660) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326217) (lf 6936804527508742930474) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 954876383787122766) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 9150593961442522431532) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 936856480001851400) (lf 1990819) (lf 1990819)) (node (lf 3375437) (lf 7748569360841078079544) (lf 3375437) (lf 3375437))) (node (node (lf 100617059360903) (lf 864776894657495068) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 113254932774964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 945837291514511380) (lf 68727060930605) (lf 68727060930605)) (node (lf 3383707) (lf 8707773038774536716358) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 95668450787374) (lf 1335435) (lf 1335435)) (node (lf 3154485289) (lf 9297942731852075089960) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076869) (lf 113263120072780) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615731) (lf 8117504231320823922724) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9297942734051098345516) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 891802890870751240) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260709) (lf 909820589123387434) (lf 3260709) (lf 3260709))) (node (node (lf 14832345243) (lf 1080981569252753494) (lf 14832345243) (lf 14832345243)) (node (lf 864795044787617948) (lf 8855301942174068244526) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638241477) (lf 990906273405468680) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 909830484728037436) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 1008926169741606964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399415980) (lf 6567806592340562624548) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 109964250284060) (lf 9003056054142271029322) (lf 109964250284060) (lf 109964250284060)))) (node (node (node (lf 13221798021) (lf 1008913530592428078) (lf 13221798021) (lf 13221798021)) (node (lf 102816619585683) (lf 900822191330246696) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 1117009269243183188) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980484285) (lf 8707908128071660404772) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537312389) (lf 1008913531800387648) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780456) (lf 900822191598682156) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232520860) (lf 1044926379994693640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3424565) (lf 8707709977384637136946) (lf 3424565) (lf 3424565))) (node (node (lf 4362346525) (lf 6346436651858344083484) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 6789140490831622602772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211625) (lf 1098981670956761148) (lf 3211625) (lf 3211625))) (node (node (lf 1044936279962468516) (lf 1008916278163537948) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 8855401025763917086774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145169) (lf 7305712384087305895972) (lf 16175145169) (lf 16175145169)) (node (lf 878296496611885096) (lf 1098999263142838360) (lf 878296496611885096) (lf 878296496611885096)))) (node (node (node (lf 145138219294726) (lf 119857706909748) (lf 145138219294726) (lf 145138219294726)) (node (lf 33538930286629) (lf 981894681204572200) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 1008922871206674508) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040001) (lf 9002857875967457067046) (lf 2040001) (lf 2040001))) (node (node (lf 12349259924) (lf 123158725681248) (lf 12349259924) (lf 12349259924)) (node (lf 102816283967642) (lf 1008916279237279788) (lf 102816283967642) (lf 102816283967642)) (node (lf 876647) (lf 990889780730806280) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 1098976173398622258) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 900814493943431196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 109964048203828) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150634525732254580904) (lf 6936804515414115024916) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3252619) (lf 9002947964452679057476) (lf 3252619) (lf 3252619))) (node (node (lf 8633913990596238000266) (lf 8855419025868775440412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448521) (lf 1008908577555447866) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 7674692301558441803812) (lf 66528305913909) (lf 66528305913909)) (lf 963862690173468712)))) (node (node (node (node (lf 155659) (lf 927836092177694764) (lf 155659) (lf 155659)) (node (lf 1062952877763674276) (lf 9297933724652820332584) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929206032956583854226) (lf 8265069192104676802624) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305946681) (lf 8117459195324550135844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1433743) (lf 1080971125167358006) (lf 1433743) (lf 1433743)) (node (lf 93696104730988573316399126) (lf 9298122875837170237480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817037) (lf 9298276025712291807322) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 7231970447087142141994) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 95662612316206) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 1044942872669356040) (lf 7315726437) (lf 7315726437)) (node (lf 3408207) (lf 7453367414664683094076) (lf 3408207) (lf 3408207))) (node (node (lf 8486322024707362447522) (lf 963856087936040988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 123151745384500) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630956) (lf 1098959680724205588) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 756694358065217564) (lf 1062958370959065158) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 7158066364012550996100) (lf 878307492130979886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583686697) (lf 92364077432872) (lf 7583686697) (lf 7583686697)) (node (lf 48933972254741) (lf 123158724870220) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255266907) (lf 945846087607533604) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013723795) (lf 109964250579008) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 109962705928236) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556701) (lf 990882084149297160) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211559) (lf 8707854088174666743850) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873428) (lf 1008926176385433690) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1135011022429847708) (lf 927851486078681134) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906676901) (lf 120952453791752) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 9002920938456868274236) (lf 3318163) (lf 3318163))) (node (node (lf 31338833158153) (lf 7600923335263932383260) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162635) (lf 1117015860944044084) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 7305676355290286866468) (lf 7584210991) (lf 7584210991)) (node (lf 954870333855924252) (lf 1044949469739286608) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 4765048839) (lf 1116999921649516590) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 900825489865179176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364884) (lf 1135024767264325718) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664395965) (lf 8707628905994274553894) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 9150422824656682041388) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 882798990016725000) (lf 778331) (lf 778331)) (node (lf 3424567) (lf 882803389405626418) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 6862945485923151052828) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9298239972726016966702) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 738671708655091732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178861) (lf 8707908141265799938108) (lf 3178861) (lf 3178861))) (node (node (lf 32438747504683) (lf 954848888547278876) (lf 32438747504683) (lf 32438747504683)) (node (lf 936862535504150670) (lf 7600923351756606799930) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679219) (lf 8117369123332002562084) (lf 7852679219) (lf 7852679219)) (node (lf 107213658423336) (lf 9003056064037875679324) (lf 107213658423336) (lf 107213658423336)))) (node (node (node (lf 1269899) (lf 131954482479156) (lf 1269899) (lf 1269899)) (node (lf 64325255864357) (lf 1135017068535447592) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977364) (lf 1008923970718318668) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1135043461647171776) (lf 8560172046994641551398) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 1507476) (lf 138551888470140) (lf 1507476) (lf 1507476)) (node (lf 35738222026781) (lf 963864884029259820) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 1044936275599491080) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 9003056040948131495986) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284316102818) (lf 8855211860285916020764) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 56630151012359) (lf 981890277923356724) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315742795) (lf 8117414150532183326740) (lf 7315742795) (lf 7315742795)) (node (lf 3449251) (lf 9002956971651933814852) (lf 3449251) (lf 3449251))) (node (node (lf 4094009387) (lf 9298167905236374257692) (lf 4094009387) (lf 4094009387)) (node (lf 16174948553) (lf 109964048302144) (lf 16174948553) (lf 16174948553)) (node (lf 112434676543674628493180980) (lf 8560136017098110894116) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1008913530189774888)))) (node (node (node (node (lf 1204357) (lf 1008900885470511148) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 900815594260381736) (lf 3154436111) (lf 3154436111)) (node (lf 48933972369477) (lf 8855401031261475225664) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 7748542328248197529636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13892706439) (lf 109964250529850) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 9298167911833444024360) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 738671705165299720) (lf 68725718605909) (lf 68725718605909)) (node (lf 3391773) (lf 846770194340085802) (lf 3391773) (lf 3391773))) (node (node (lf 10478020867438799962132) (lf 981901280086278228) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 1098987168514752520) (lf 7852630117) (lf 7852630117)) (node (lf 3342673) (lf 8560172059089269456956) (lf 3342673) (lf 3342673))) (node (node (lf 1384489) (lf 1116978477548339228) (lf 1384489) (lf 1384489)) (node (lf 127557309112518) (lf 1008919572671742004) (lf 127557309112518) (lf 127557309112518)) (node (lf 132507057873069) (lf 6272640672762163413028) (lf 132507057873069) (lf 132507057873069)) (node (lf 878297595318222876) (lf 8117504252211544850506) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 2483200005) (lf 107214061273134) (lf 2483200005) (lf 2483200005)) (node (lf 7583834157) (lf 1080956277062271016) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785989) (lf 1008919579651211342) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020088513050675347516) (lf 9002956954059747770404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 11511056563710617616424) (lf 981879282806980652) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 123709890977949) (lf 765703198936973320) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309867) (lf 8707691962986127622194) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 516151) (lf 1135017068938100782) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1044956066809085960) (lf 7449944167) (lf 7449944167)) (node (lf 3473761) (lf 8707800054874742849596) (lf 3473761) (lf 3473761))) (node (node (lf 7046766601) (lf 8855301932278463594524) (lf 7046766601) (lf 7046766601)) (node (lf 51132727140421) (lf 1135043453861691444) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211053) (lf 765702102512386084) (lf 7584211053) (lf 7584211053)) (node (lf 1008913529384468508) (lf 990907372917162066) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 11208417415) (lf 107215269134388) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 8265006128515753967656) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 1117015866312949856) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007727) (lf 7453313359374526644262) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 13423370316) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 7896071249239915102252) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 1062942977795899400) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 8117459203021131530290) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 7895963154052764991516) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 864793387331960884) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 6936741465019331723284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3285391) (lf 8117459212916736180292) (lf 3285391) (lf 3285391))) (node (node (lf 102816082665643) (lf 1116978477548535836) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 9150449853951027707962) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 6936804524210208047140) (lf 16443662547) (lf 16443662547)) (lf 864783498371137576))) (node (node (node (lf 11476885643) (lf 136352529055796) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 1008898681950797864) (lf 64325524299797) (lf 64325524299797)) (node (lf 104575551798932480008470554) (lf 1117012562409111628) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3252619) (lf 8117513239619590307878) (lf 3252619) (lf 3252619))) (node (node (lf 3959660571) (lf 119857706909772) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 7896161321232462676012) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 945859281344233480) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 846777890921480248) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1135012667535654964) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 7748515297854340235284) (lf 15906726059) (lf 15906726059)) (node (lf 3187075) (lf 1098986069003272260) (lf 3187075) (lf 3187075))) (node (node (lf 59927477723179) (lf 6715389554328785485864) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 981894682815184960) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 7453367401470543560740) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1116999921246863400)))) (node (node (node (node (lf 1204359) (lf 1080971124496269356) (lf 1204359) (lf 1204359)) (node (lf 96218677297294) (lf 8043564134837543878696) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045651) (lf 8855446067257749012544) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 8707773020082839044132) (lf 16712114361) (lf 16712114361))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 783720896652492844) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725718605853) (lf 765702099425329160) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359007) (lf 9002857878166480322602) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020038606868) (lf 1117009268907638868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557073053) (lf 864786791067549742) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564517) (lf 1044946171204288520) (lf 7852564517) (lf 7852564517)) (node (lf 3293523) (lf 8117459208518689669180) (lf 3293523) (lf 3293523))) (node (node (lf 57727112241189) (lf 900822190524940316) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 1008922871206674484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590573) (lf 747687704002871332) (lf 139104127590573) (lf 139104127590573)) (node (lf 837759151358033948) (lf 990902974870650954) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 1351813) (lf 963865988708352046) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 900819992306958376) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 963886881912307796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549869) (lf 1098968476817227812) (lf 16980549869) (lf 16980549869))) (node (node (lf 10182981059645083369476) (lf 981890282822516800) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 1135001672419278892) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 882796790993436680) (lf 139103322218709) (lf 139103322218709)) (node (lf 3309873) (lf 7674692309255023198258) (lf 3309873) (lf 3309873))) (node (node (lf 1269911) (lf 1135030264486920288) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 8265069182209072152622) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1099005860212703240) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 9002956967253887303740) (lf 3162467) (lf 3162467))) (node (node (lf 128105521160357) (lf 927851484870721564) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 1080973873946427446) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 9002776810074652622884) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 1116999920441557020) (lf 8707908153360427843666) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 1188972292462395396) (lf 116559171977268) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325524299827) (lf 109962437689384) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211594469526) (lf 1135043458961997944) (lf 118211594469526) (lf 118211594469526)) (node (lf 2072801) (lf 7674692302657953431590) (lf 2072801) (lf 2072801))) (node (node (lf 12282159239) (lf 117661167280214) (lf 12282159239) (lf 12282159239)) (node (lf 846779546229620890) (lf 9298023798844391161900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600452128) (lf 891810587452260360) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 9002947954557074407474) (lf 3522875) (lf 3522875))) (node (node (lf 29140078370853) (lf 9297915703657241051164) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 1008908577555300404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835670185) (lf 7305712375291212873748) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506545) (lf 8560199085085080240196) (lf 3506545) (lf 3506545))) (node (node (lf 102816082649227) (lf 9298113862040845713436) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192781) (lf 1080973874214862906) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 9002839860469435924516) (lf 2007157) (lf 2007157)) (lf 92369916100648))) (node (node (node (lf 1417355) (lf 878307492667850806) (lf 1417355) (lf 1417355)) (node (lf 93091568025198314593337364) (lf 8265069178910537269288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410684874907) (lf 1135030259721961548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 8560280133385698639910) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 131952334995532) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977645) (lf 8855401020266358947884) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 1062952873400696840) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 7748515317645549535288) (lf 3293511) (lf 3293511))) (node (node (lf 96218610196615) (lf 8855220867485170778140) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 123158724870196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 7453376399873705295892) (lf 68727060930667) (lf 68727060930667)) (node (lf 3416479) (lf 9003056050843736145988) (lf 3416479) (lf 3416479))) (node (node (lf 59927477723173) (lf 774711499985092648) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 1135017070146060352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 8117450188125295378468) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 109964250415148) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 8264916056523206393896) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410819158163) (lf 1080969471202000960) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 963877534855512118) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 8265105207707556298792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410617757850) (lf 9150666042126304673878) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178773) (lf 7674674290458467172394) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 9150666019036560490540) (lf 68723839311901) (lf 68723839311901)) (node (lf 1597603) (lf 945863679390810120) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 945857082723811384) (lf 3391821) (lf 3391821))) (node (node (lf 127005338427527) (lf 109961632186396) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614661) (lf 116553870311476) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 8117513229723985657876) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506559) (lf 9002920943954426413126) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597579) (lf 819750800632234030) (lf 1597579) (lf 1597579)) (node (lf 4362461229) (lf 819747494782468136) (lf 4362461229) (lf 4362461229)) (node (lf 64327672078421) (lf 116561655005260) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615723) (lf 8560226089090658467876) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 1116999922454822970) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 819749693805723692) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555702301) (lf 909817289648668680) (lf 53332555702301) (lf 53332555702301)) (node (lf 3309861) (lf 8117477213021594533930) (lf 3309861) (lf 3309861))) (node (node (lf 12684861589) (lf 1080981571400237142) (lf 12684861589) (lf 12684861589)) (node (lf 1135012671898730668) (lf 9150449847353957941294) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638241445) (lf 1062963868517138440) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 8117477222917199183932) (lf 3391835) (lf 3391835))) (node (node (lf 3825541157) (lf 9297996768450533867548) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173196812426) (lf 1080983764853276724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 6789167521225479897124) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 89620667269148) (lf 9003074068540780544074) (lf 89620667269148) (lf 89620667269148)))) (node (node (node (lf 1105927) (lf 1080959579020197934) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 837761894768394280) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 1135023667752697940) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980353213) (lf 9003056033251550101540) (lf 16980353213) (lf 16980353213))) (node (node (lf 14295474325) (lf 1080969474624847936) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1062940778772611080) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3506485) (lf 9002857882564526833714) (lf 3506485) (lf 3506485))) (node (node (lf 6509830173) (lf 6420223628153316507676) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 6936714443421567451156) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3228009) (lf 8560280145480326545468) (lf 3228009) (lf 3228009))) (node (node (lf 127555698237606) (lf 1080973872201596956) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929432590) (lf 9150666024534118629430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506990739664) (lf 7674647265562168016932) (lf 132506990739664) (lf 132506990739664)) (node (lf 783718705078321192) (lf 1062977062656868440) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 145138219294724) (lf 123156241842228) (lf 145138219294724) (lf 145138219294724)) (node (lf 33538930286613) (lf 1008916278968844328) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1117009263874179148) (lf 66526426882133) (lf 66526426882133)) (node (lf 1974497) (lf 7674728331454972461094) (lf 1974497) (lf 1974497))) (node (node (lf 1228948) (lf 131954818703472) (lf 1228948) (lf 1228948)) (node (lf 1548349) (lf 1080973873275338796) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1044932977064558600) (lf 942183) (lf 942183)) (node (lf 3506497) (lf 8560280139982768406578) (lf 3506497) (lf 3506497))) (node (node (lf 88255274414894044026257412) (lf 7822194192156302082076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 105558217064500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150666052579047833768) (lf 9002839851673342902292) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375481) (lf 945863679793578052) (lf 3375481) (lf 3375481))) (node (node (lf 8633913991695749628042) (lf 9150566931048665137180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206735) (lf 1116994970222952506) (lf 15101206735) (lf 15101206735)) (node (lf 68727329169461) (lf 7748479277853414228004) (lf 68727329169461) (lf 68727329169461)) (lf 963877533915988008)))) (node (node (node (node (lf 286739) (lf 954870334929666092) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 783718697629237288) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 8855365002464456196160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 8560181053094384680996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1695887) (lf 1116999922186387510) (lf 1695887) (lf 1695887)) (node (lf 101717107957927) (lf 8855419032465845207080) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9150666047623862812768) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293461) (lf 7305757423382114566186) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 1080959575597154350) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1062957271447273480) (lf 7852597349) (lf 7852597349)) (node (lf 3457359) (lf 7674728343549600366652) (lf 3457359) (lf 3457359))) (node (node (lf 8486285992611741450374) (lf 981870486713958428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792580) (lf 131948912148532) (lf 114362699792580) (lf 114362699792580)) (node (lf 110016382146554406048989228) (lf 8707854076080038838292) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 878294296783290396) (lf 8707854103567829532742) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 1409359877) (lf 109962841055278) (lf 1409359877) (lf 1409359877)) (node (lf 7583834159) (lf 954855485616848936) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610133) (lf 131954818023500) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255135803) (lf 8117513238520078680100) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 105564055633984) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 94563100688428) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 1044925280483049480) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227943) (lf 8707908131370195288106) (lf 3227943) (lf 3227943))) (node (node (lf 270363) (lf 1080983768276009050) (lf 270363) (lf 270363)) (node (lf 1135012671898615964) (lf 1008916279371497518) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443547845) (lf 127550328864776) (lf 16443547845) (lf 16443547845)) (node (lf 3375457) (lf 7748569363040101335100) (lf 3375457) (lf 3375457))) (node (node (lf 57727112224777) (lf 7896071240443822080028) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688581) (lf 1135030259721961524) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 7453250307880231714852) (lf 7449731119) (lf 7449731119)) (node (lf 963877533110681628) (lf 1062963868517204048) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 79187223900077411688054791) (lf 1135002774548742190) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1089973376418857106) (lf 864783492532666408) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 1008926176720978010) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104127525053) (lf 6789203551122010554406) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 900825490133614636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 909820588183601160) (lf 778327) (lf 778327)) (node (lf 3473719) (lf 8117450195821876772914) (lf 3473719) (lf 3473719))) (node (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 109963377033268) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8560027921910960783380) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195245) (lf 9003056046445689634876) (lf 3195245) (lf 3195245))) (node (node (lf 90068884532267570048622626) (lf 963856087936237596) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114363102478478) (lf 7822284280641524072506) (lf 114363102478478) (lf 114363102478478)) (node (lf 8255332435) (lf 8560090981101837107236) (lf 8255332435) (lf 8255332435)) (node (lf 878301994170105896) (lf 9003074078436385194076) (lf 878301994170105896) (lf 878301994170105896)))) (node (node (node (lf 1400971) (lf 136347495333923) (lf 1400971) (lf 1400971)) (node (lf 64325255864341) (lf 927833887450169384) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1080981565829988428) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8707745999584586399782) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 113260637044812) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 1008900880974053420) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 882808885621522440) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 9003074055346641010738) (lf 3227973) (lf 3227973))) (node (node (lf 8412490009117514285188) (lf 9150359765465805717532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 1008911876090232884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 8560136008302017871892) (lf 7315742763) (lf 7315742763)) (node (lf 3473785) (lf 990899676335767620) (lf 3473785) (lf 3473785))) (node (node (lf 7315234859) (lf 9298275991627431346204) (lf 7315234859) (lf 7315234859)) (node (lf 16175079633) (lf 927851487286640704) (lf 16175079633) (lf 16175079633)) (node (lf 139104664576213) (lf 8707709969688055742500) (lf 139104664576213) (lf 139104664576213)) (lf 1080956280485314600)))) (node (node (node (node (lf 1335429) (lf 1008900880973979692) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 783718699239850024) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 8265123235300205346880) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872496543862660726840) (lf 909817290588504100) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13892968591) (lf 102265520750650) (lf 13892968591) (lf 13892968591)) (node (lf 828762948696850582) (lf 9150666016837537234984) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398294557) (lf 801722100888010760) (lf 51133398294557) (lf 51133398294557)) (node (lf 3440925) (lf 8117414162626811232298) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875818004) (lf 1008922877850550356) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399599773) (lf 900822191732899886) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693637) (lf 936859778536783880) (lf 7315693637) (lf 7315693637)) (node (lf 3162451) (lf 8707746011679214305340) (lf 3162451) (lf 3162451))) (node (node (lf 2751782949) (lf 1134992876326256668) (lf 2751782949) (lf 2751782949)) (node (lf 127557309112516) (lf 1080977167783411764) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127639725) (lf 6789149506826970382372) (lf 139104127639725) (lf 139104127639725)) (node (lf 89620667072540) (lf 945866978328461386) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 4630683653) (lf 927837191689322542) (lf 4630683653) (lf 4630683653)) (node (lf 7583834153) (lf 1116985074618105896) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206611) (lf 1080977173689270350) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020088513050675216444) (lf 990882084149723172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 1008900880973856812) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766869) (lf 801731996492808200) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326251) (lf 9002839868166017318962) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 1080987066810892384) (lf 221199) (lf 221199)) (node (lf 516143) (lf 1008901980485681198) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1062970465587003400) (lf 7047274567) (lf 7047274567)) (node (lf 3490145) (lf 9002947960054632546364) (lf 3490145) (lf 3490145))) (node (node (lf 101716168335525) (lf 9150449837458353291292) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 900825490804703286) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194665) (lf 8117333094534983532580) (lf 7584194665) (lf 7584194665)) (node (lf 1080953531236483100) (lf 1062964968028831826) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 13355901063) (lf 13423370292) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 8855301938875533361192) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 1135030264822464608) (lf 65426915254355) (lf 65426915254355)) (node (lf 14093861976347205419070) (lf 7748461264554416341030) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 1761431) (lf 113263121031246) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 8265006130714777223212) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600517712) (lf 1098971775351734280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8560181060790966075442) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 8264898035527627112476) (lf 1400995) (lf 1400995)) (node (lf 11953940565911115702338) (lf 109963645501492) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803273) (lf 8707628896098669903892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408241) (lf 9002902928456405270596) (lf 3408241) (lf 3408241))) (node (node (lf 96218878664843) (lf 1134992876326453276) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412365) (lf 9298023806540972556346) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 7674674287159932289060) (lf 16443662515) (lf 16443662515)) (lf 878307491728326696))) (node (node (node (lf 13624369291) (lf 138549404860468) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 1080956277062467624) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 1135026961187029068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 990883183661350950) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 119859854393420) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 8265096202707324796972) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 103359999082504) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 8560136028093227171896) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 7084333436405832597532) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 13422395444) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 882786896731209748) (lf 15772246187) (lf 15772246187)) (node (lf 3219847) (lf 8560280149878373056580) (lf 3219847) (lf 3219847))) (node (node (lf 4094009381) (lf 6862963506918730334248) (lf 4094009381) (lf 4094009381)) (node (lf 47834460741651) (lf 1008916280579457088) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982863588) (lf 7674728330355460833316) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1134999476013858856)))) (node (node (node (node (lf 1335431) (lf 1116987276527599660) (lf 1335431) (lf 1335431)) (node (lf 11745444006) (lf 8264925063722461151272) (lf 11745444006) (lf 11745444006)) (node (lf 64327135158341) (lf 9150593972437638709312) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 9002920925262728740900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 1008908582051905594) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 801730896981164040) (lf 53332555767885) (lf 53332555767885)) (node (lf 3490079) (lf 882798991359115306) (lf 3490079) (lf 3490079))) (node (node (lf 10478164998020239958036) (lf 1135023667417153620) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139101174472877) (lf 7600923345159537033262) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 1062960569982205960) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 8707755018878469062716) (lf 3408215) (lf 3408215))) (node (node (lf 3825541159) (lf 837755297698627612) (lf 3825541159) (lf 3825541159)) (node (lf 99740291233317385788735498) (lf 1008923970718318644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 8117315080136474017828) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 878304192388087836) (lf 1062960569982320714) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 1613957) (lf 963877534318641198) (lf 1613957) (lf 1613957)) (node (lf 32439284441139) (lf 8264961092519480180776) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 981901280421822548) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549853) (lf 8560280132286187012132) (lf 16980549853) (lf 16980549853))) (node (node (lf 83418980840616371454885892) (lf 981891934036115520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526441) (lf 7084369473998944649260) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 909818389160312840) (lf 123709890928797) (lf 123709890928797)) (node (lf 3162419) (lf 846774592386596914) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1269903) (lf 1269903)) (node (lf 12953559225) (lf 8855364992568851546158) (lf 12953559225) (lf 12953559225)) (node (lf 15638257831) (lf 1099008059235991560) (lf 15638257831) (lf 15638257831)) (node (lf 3195235) (lf 990895278289256508) (lf 3195235) (lf 3195235))) (node (node (lf 101166412513444) (lf 954873082634993692) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523139655) (lf 1117002670965456950) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177961) (lf 6789203550022498926628) (lf 16175177961) (lf 16175177961)) (node (lf 1134996726765027356) (lf 9003056058540317540434) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 145136138895364) (lf 116561319460916) (lf 145136138895364) (lf 145136138895364)) (node (lf 29140480991253) (lf 927851485676027944) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430126230) (lf 1008919572671742028) (lf 14430126230) (lf 14430126230)) (node (lf 2072769) (lf 846767995316830246) (lf 2072769) (lf 2072769))) (node (node (lf 14429642887) (lf 117661167542358) (lf 14429642887) (lf 14429642887)) (node (lf 103366643826858) (lf 109962706124844) (lf 103366643826858) (lf 103366643826858)) (node (lf 12986944728738332016672) (lf 909824986230177800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 945853784188928050) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 774704901304713244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 1080966172666970164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579048063176) (lf 801722103438393364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539315) (lf 8707773037675025088580) (lf 3539315) (lf 3539315))) (node (node (lf 129205167055019) (lf 8043744272225569259548) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099148) (lf 1117002671233892410) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 66528306159669) (lf 7231970443788607258660) (lf 66528306159669) (lf 66528306159669)) (lf 107213658619944))) (node (node (node (lf 1286277) (lf 109964250497078) (lf 1286277) (lf 1286277)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 120960977617098) (lf 1117024657037197388) (lf 120960977617098) (lf 120960977617098)) (node (lf 3227913) (lf 8707854085975643488294) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 131954482479180) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 9150548925446248644652) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1098981670956531720) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 882806687940509752) (lf 3342663) (lf 3342663))) (node (node (lf 127005338443943) (lf 9297942725255005323292) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 131954818023476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712141) (lf 8117459186528457113620) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506557) (lf 9003074065242245660740) (lf 3506557) (lf 3506557))) (node (node (lf 11611234469) (lf 7600833269868454576168) (lf 11611234469) (lf 11611234469)) (node (lf 102158438020455122562727954) (lf 927847081589702720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 8560172045895129923620) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 837764099630121004))))) (node (node (node (node (node (lf 548869) (lf 94568939356204) (lf 548869) (lf 548869)) (node (lf 15906218149) (lf 8855211866882985787432) (lf 15906218149) (lf 15906218149)) (node (lf 133605092909203) (lf 1116998268757835840) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 7748524313849688014884) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171595) (lf 1008913531129298998) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 8855401018067335692328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 9150593986731289870426) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8707691958588081111082) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 864786790262145070) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 107758045659144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440973) (lf 8117513249515194957880) (lf 3440973) (lf 3440973))) (node (node (lf 127005875298439) (lf 85767007666204) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 117653516156980) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429645) (lf 9002956945263654748180) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539327) (lf 8117504250012521594950) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 837765199141748782) (lf 1335443) (lf 1335443)) (node (lf 7583686701) (lf 864783491727261736) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076821) (lf 117661166649420) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 8707800041680603316260) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 837764092583641132) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 945846087204503560) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326245) (lf 8707800044979138199594) (lf 3326245) (lf 3326245))) (node (node (lf 14832345237) (lf 1117010368419266646) (lf 14832345237) (lf 14832345237)) (node (lf 1135012671898730652) (lf 9298023799943902789678) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 990907372917112840) (lf 16443613413) (lf 16443613413)) (node (lf 3473755) (lf 8560199080687033729084) (lf 3473755) (lf 3473755))) (node (node (lf 2751766537) (lf 900825489059872796) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921925) (lf 1117012562409111604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399366828) (lf 6936741473815424745508) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 107212853313564) (lf 8117513262709334491216) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 2617319431) (lf 1080971124630487086) (lf 2617319431) (lf 2617319431)) (node (lf 837769598262853778) (lf 8264979106917989695528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 1008923977697722454) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664527069) (lf 9003074047650059616292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295408773) (lf 1080969471201927232) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 8264979109117012951084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232471708) (lf 1098969576328445960) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359031) (lf 7305793456577180106802) (lf 3359031) (lf 3359031))) (node (node (lf 6510092321) (lf 756690502795198492) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 7231862348601457147924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309929) (lf 8707854098070271393852) (lf 3309929) (lf 3309929))) (node (node (lf 127555698237604) (lf 1117002669220626460) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912858300615) (lf 900825491073138746) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 7748434241857140441124) (lf 1990771) (lf 1990771)) (node (lf 878297596123529256) (lf 1099005860212703320) (lf 878297596123529256) (lf 878297596123529256)))) (node (node (node (lf 5033517067) (lf 123158389325876) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 1080973873006903336) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769431) (lf 1135023662652096588) (lf 66526963769431) (lf 66526963769431)) (node (lf 1974465) (lf 7748515307749944885286) (lf 1974465) (lf 1974465))) (node (node (lf 12349259924) (lf 136352864952440) (lf 12349259924) (lf 12349259924)) (node (lf 35738222026805) (lf 1117002670294368300) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 1062947375842476040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 8707854092572713254962) (lf 3522881) (lf 3522881))) (node (node (lf 125905692598437) (lf 7895981168451274506268) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 927847081589604404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052578913616040) (lf 7231970434992514236436) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408249) (lf 8117513256112264724548) (lf 3408249) (lf 3408249))) (node (node (lf 1417261) (lf 9298140883638609985564) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1135009369000869946) (lf 16174948559) (lf 16174948559)) (node (lf 112434676557187077582389332) (lf 846766895805202468) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 981877088682983464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864889196724268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 6862972514117985091624) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9150512907644345892928) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 8707755005684329529380) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 8855446054063609479208) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9298276029010826690656) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326229) (lf 7453331375972059414570) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 1116988373152989230) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258181) (lf 1098986069003108360) (lf 7047258181) (lf 7047258181)) (node (lf 3490127) (lf 882808886963765308) (lf 3490127) (lf 3490127))) (node (node (lf 8486322021408760414342) (lf 1008892084880834588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 136347495530548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824868412175078228012) (lf 9003001981259928535060) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 774708756574732316) (lf 9003002008747719229510) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 2483101701) (lf 109964250431534) (lf 2483101701) (lf 2483101701)) (node (lf 4362444841) (lf 963862685005807656) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045637) (lf 136352864600140) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 8560235096289913225252) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 107215269232704) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 954857684640104492) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890978005) (lf 1062939679260966920) (lf 123709890978005) (lf 123709890978005)) (node (lf 3309863) (lf 9003056036550084984874) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 1080983770423492698) (lf 270359) (lf 270359)) (node (lf 532543) (lf 1080973873409556526) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 129749620555784) (lf 16443547813) (lf 16443547813)) (node (lf 3408225) (lf 8117504244514963456060) (lf 3408225) (lf 3408225))) (node (node (lf 3825541129) (lf 8043645193033766928412) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710789) (lf 1117024657037197364) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 7674611236765148987428) (lf 1974385) (lf 1974385)) (node (lf 981891931620196380) (lf 1098992666073038928) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 11208351879) (lf 102265520603188) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653250196) (lf 1117012567778066522) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1139544861982818492) (lf 6936777503711955402790) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237139) (lf 1135012670153392192) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 864785691555921964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 990885382684229640) (lf 778319) (lf 778319)) (node (lf 3522871) (lf 8560172053591711318066) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 900812294920142876) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1008906378532012084) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 8707601874500905631764) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244397) (lf 9003074060844199149628) (lf 3244397) (lf 3244397))) (node (node (lf 90068884478223274941366282) (lf 981870486714155036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114363102445710) (lf 8265006138411358617658) (lf 114363102445710) (lf 114363102445710)) (node (lf 7718199347) (lf 8707664933691781955620) (lf 7718199347) (lf 7718199347)) (node (lf 837761900606865448) (lf 9003074085033454960744) (lf 837761900606865448) (lf 837761900606865448)))) (node (node (node (lf 1663115) (lf 136350381572148) (lf 1663115) (lf 1663115)) (node (lf 33538661720085) (lf 963862685006004264) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1135024762163740748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 8707755006783841157158) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 116561319460940) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504365) (lf 1116987273641558060) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 909830483788398600) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 7231970454783723536440) (lf 3260741) (lf 3260741))) (node (node (lf 1026913085091496068) (lf 9297933718055750565916) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736546106338197510) (lf 1080969471201902644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 8707709960891962720276) (lf 7181262891) (lf 7181262891)) (node (lf 3506553) (lf 1044942872669519940) (lf 3506553) (lf 3506553))) (node (node (lf 33538124898341) (lf 6420241649148895789096) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898670280) (lf 954873085050912832) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104933028053) (lf 9002857874867945439268) (lf 139104933028053) (lf 139104933028053)) (lf 1080971124227833896)))) (node (node (node (node (lf 1597573) (lf 1008913530458210348) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 7600842277067709333544) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 8855419045659984740416) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496542763149099064) (lf 8117477209723059650596) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1712271) (lf 927843788759089210) (lf 1712271) (lf 1712271)) (node (lf 101167352135830) (lf 9298239969427482083368) (lf 101167352135830) (lf 101167352135830)) (node (lf 68725718605901) (lf 1098959680723648520) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490077) (lf 8560136020396645777450) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 1080980469741125716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 8855274920576303972398) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693605) (lf 945866977925742600) (lf 7315693605) (lf 7315693605)) (node (lf 3195219) (lf 9002893916859104002108) (lf 3195219) (lf 3195219))) (node (node (lf 31338833174565) (lf 900819991501651996) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 1117005965339246644) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091621) (lf 6936723459416915230756) (lf 139104396091621) (lf 139104396091621)) (node (lf 107212853116956) (lf 8117513259410799607882) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 4630814725) (lf 927848737299611694) (lf 4630814725) (lf 4630814725)) (node (lf 1369155862459154472) (lf 1134999473396023336) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510330785941) (lf 1117005970708299854) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020088513050138345532) (lf 1044925280483475492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 46732801187861) (lf 963875884313002048) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 1080958476085526572) (lf 12953526455) (lf 12953526455)) (node (lf 121510733455517) (lf 828753594659684360) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211569) (lf 7231970451485188653106) (lf 3211569) (lf 3211569))) (node (node (lf 778267) (lf 1080987068958376032) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 1080959575597350958) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1098999263142838280) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 8560235109484052758588) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 9298023790048298139676) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802504266) (lf 9150449851752004452406) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194641) (lf 8560054952304818077732) (lf 7584194641) (lf 7584194641)) (node (lf 1080971123422527516) (lf 1098993765584666706) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 13356032135) (lf 10939367476) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 9150449844055423057960) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 1117024662405972080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072825) (lf 8117396146029278461990) (lf 2072825) (lf 2072825))) (node (node (lf 12282159251) (lf 116561655652436) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8855301941074556616748) (lf 103916399583387) (lf 103916399583387)) (node (lf 106389051217826615441096736) (lf 846774590507466760) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440955) (lf 9002902918560800620594) (lf 3440955) (lf 3440955))) (node (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 11953868503918561476612) (lf 102259682132020) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136905372803241) (lf 6936777493816350752788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457393) (lf 909834882774548548) (lf 3457393) (lf 3457393))) (node (node (lf 102815948431499) (lf 8043735265026314502172) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 109963645648954) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 8560118002699601379364) (lf 16309182643) (lf 16309182643)) (lf 109962438402088))) (node (node (node (lf 13624500363) (lf 138551552344116) (lf 13624500363) (lf 13624500363)) (node (lf 93089501971846011145191444) (lf 1116985074618302504) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608357357895706) (lf 1080987063388209228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457287) (lf 1044926379995103270) (lf 3457287) (lf 3457287))) (node (node (lf 3959644179) (lf 123156241842252) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 9150539918246993887276) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 990895278289027080) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 8707709980683172020280) (lf 3211591) (lf 3211591))) (node (node (lf 88859811084653856798556166) (lf 900815593455075356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520135) (lf 116561655005236) (lf 127007083520135) (lf 127007083520135)) (node (lf 129758144315562) (lf 8117450179329202356244) (lf 129758144315562) (lf 129758144315562)) (node (lf 3375485) (lf 9003002007648207601732) (lf 3375485) (lf 3375485))) (node (node (lf 7315234853) (lf 7084324435803647606824) (lf 7315234853) (lf 7315234853)) (node (lf 63227757748243) (lf 1080973874617516096) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863572) (lf 7748515306650433257508) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 1116999921515298860) (lf 1597575) (lf 1597575)) (node (lf 11745443982) (lf 8855220874082240544808) (lf 11745443982) (lf 11745443982)) (node (lf 46734814781461) (lf 9298167925027583557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 7748569349845961801764) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 900815594528817196) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057749) (lf 828752495148040200) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178789) (lf 8560172049193664806954) (lf 3178789) (lf 3178789))) (node (node (lf 10537361557) (lf 981902379597906006) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472861) (lf 7896071250339426730030) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906709733) (lf 1098989367538040840) (lf 15906709733) (lf 15906709733)) (node (lf 3490135) (lf 9002902924058358759484) (lf 3490135) (lf 3490135))) (node (node (lf 2751782921) (lf 8264979100320919928860) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 1080981565829988404) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167084) (lf 8560036937906308562980) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 864780749122306076) (lf 1098989367538155594) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 11074183301) (lf 981880387217866798) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 9150404808059149271080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 1008922878186094676) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549821) (lf 8707854084876131860516) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312403) (lf 1008911880586788928) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 900819992575393836) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 91265370996744) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375413) (lf 8117414167024857743410) (lf 3375413) (lf 3375413))) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1237135) (lf 1237135)) (node (lf 12953551032) (lf 9150512897748741242926) (lf 12953551032) (lf 12953551032)) (node (lf 15503777959) (lf 6272631656766815633428) (lf 15503777959) (lf 15503777959)) (node (lf 3342691) (lf 1044938474623008828) (lf 3342691) (lf 3342691))) (node (node (lf 1044936279962468516) (lf 963880281889751068) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 43435743043599) (lf 963870381587398710) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 6936777502612443775012) (lf 132507057856721) (lf 132507057856721)) (node (lf 1135014318951071772) (lf 9003074072938827055186) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 1188972292462395396) (lf 117658683621428) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64324987412517) (lf 954873083440300072) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430027926) (lf 1117005965339246668) (lf 14430027926) (lf 14430027926)) (node (lf 2040049) (lf 8560136018197622521894) (lf 2040049) (lf 2040049))) (node (node (lf 14429905047) (lf 119860190797914) (lf 14429905047) (lf 14429905047)) (node (lf 103366643826842) (lf 954873083708735532) (lf 103366643826842) (lf 103366643826842)) (node (lf 15101296848) (lf 945853783786012680) (lf 15101296848) (lf 15101296848)) (node (lf 3375425) (lf 8117513246216660074546) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044227608610) (lf 6862963500321660567580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 1116994970222805044) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150666052579048063144) (lf 8560090972305744085012) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178869) (lf 936856480538820676) (lf 3178869) (lf 3178869))) (node (node (lf 6862972516324592599178) (lf 8855401011470265925660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573321) (lf 1135017069743407162) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 7305757420083579682852) (lf 68727597867093) (lf 68727597867093)) (lf 927848736896958504))) (node (node (node (lf 1417349) (lf 107214598144054) (lf 1417349) (lf 1417349)) (node (lf 31339772796967) (lf 7896161319033439420456) (lf 31339772796967) (lf 31339772796967)) (node (lf 990912328639266970) (lf 1135043453861691468) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 6789203553321033809962) (lf 3260681) (lf 3260681))) (node (node (lf 10537361547) (lf 136352529055820) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 8265123224305089069100) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 891820483057057800) (lf 1925283) (lf 1925283)) (node (lf 3162443) (lf 8117450199120411656248) (lf 3162443) (lf 3162443))) (node (node (lf 100616656707719) (lf 819740897712701468) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 136352864600116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722662989) (lf 9002902902068126203924) (lf 62129722662989) (lf 62129722662989)) (node (lf 3539325) (lf 909835982286176326) (lf 3539325) (lf 3539325))) (node (node (lf 12684992683) (lf 7822194198753371848744) (lf 12684992683) (lf 12684992683)) (node (lf 120410953392339) (lf 963875879145537600) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 8707745998485074772004) (lf 8121147479) (lf 8121147479)) (lf 864785697394393132))))) (node (node (node (node (node (lf 155655) (lf 107213927055404) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 9150359772062875484200) (lf 15906349229) (lf 15906349229)) (node (lf 8929188018558074372242) (lf 1135012667535753280) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 891802892078989348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171591) (lf 1080963977066709046) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407757334) (lf 9150548923247225389096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 9298167939321234718810) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227925) (lf 9002839863767970807850) (lf 3227925) (lf 3227925))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 109962840145966) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 990899676335603720) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 8707854095871248138296) (lf 3359055) (lf 3359055))) (node (node (lf 6715398561535624495238) (lf 927827290380206108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 119852807847988) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 990873288056700948) (lf 68726792233005) (lf 68726792233005)) (node (lf 107215269134371) (lf 990900775847395398) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 1597587) (lf 864786796906020910) (lf 1597587) (lf 1597587)) (node (lf 4362461225) (lf 109962437492776) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 119860189937740) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615675) (lf 9002947946860493013028) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 109964049014848) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 864785690750517292) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995575837) (lf 90165859352584) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162407) (lf 1062942977796276266) (lf 3162407) (lf 3162407))) (node (node (lf 14832607389) (lf 1135024766928781398) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401632412) (lf 109962840342574) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676933) (lf 1098993765584617480) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 8707773033276978577468) (lf 3490139) (lf 3490139))) (node (node (lf 7046766629) (lf 864776895462899740) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140427) (lf 1080987063388209204) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211023) (lf 7231889378995314442276) (lf 7584211023) (lf 7584211023)) (node (lf 927848736091652124) (lf 990906273405534288) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 4764803079) (lf 1116988376039227438) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376620322978) (lf 8855274917277769089064) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 1117010368754810966) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664527037) (lf 6936741474914936373286) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 954848892909928580) (lf 1080971125838446656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 8855274919476792344620) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 846770192460890120) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 7674728338052042227762) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 6715371533333206204444) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9150666020136072118318) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 7305649324896429572116) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342697) (lf 9003002003250161090620) (lf 3342697) (lf 3342697))) (node (node (lf 1400875) (lf 1135017067730141212) (lf 1400875) (lf 1400875)) (node (lf 114363102478534) (lf 864793388137316410) (lf 114363102478534) (lf 114363102478534)) (node (lf 7852679251) (lf 801730899531415588) (lf 7852679251) (lf 7852679251)) (node (lf 92369915904040) (lf 1099008059235991640) (lf 92369915904040) (lf 92369915904040)))) (node (node (node (lf 1171595) (lf 131952334995508) (lf 1171595) (lf 1171595)) (node (lf 31339638464533) (lf 1117002670025932840) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 981902372551442508) (lf 66526963769429) (lf 66526963769429)) (node (lf 1843393) (lf 882796792335859750) (lf 1843393) (lf 1843393))) (node (node (lf 1507478) (lf 136352865214584) (lf 1507478) (lf 1507478)) (node (lf 35738222026797) (lf 1135017068803883052) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 1098976173398310920) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 9003001997752602951730) (lf 3547567) (lf 3547567))) (node (node (lf 774711505958748292) (lf 8264916049926136627228) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026937276495052932) (lf 954868679756480564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 846758099712180244) (lf 1925227) (lf 1925227)) (node (lf 3424633) (lf 8707809066472044118084) (lf 3424633) (lf 3424633))) (node (node (lf 3020251173) (lf 9150593952646429409308) (lf 3020251173) (lf 3020251173)) (node (lf 15101206729) (lf 9298167921729048674362) (lf 15101206729) (lf 15101206729)) (node (lf 112434528969722038816768052) (lf 8117414159328276348964) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1008898686447255592)))) (node (node (node (node (lf 1106053) (lf 981879287706239020) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 7084333443002902364200) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076883) (lf 9298086860234290741312) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543863466164280) (lf 9002902910864219226148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 878307492936286266) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 9150593959243499175976) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294605) (lf 107758045659199) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375389) (lf 7674692304856976687146) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 1135002771930906670) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 108857557303304) (lf 7047258149) (lf 7047258149)) (node (lf 3211601) (lf 8117450201319434911804) (lf 3211601) (lf 3211601))) (node (node (lf 8486322024707295297670) (lf 1080949679992504348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839325892) (lf 138546787221556) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091627) (lf 9003056024455457079316) (lf 139104396091627) (lf 139104396091627)) (node (lf 783715955829489692) (lf 9003056051943247773766) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 4630585349) (lf 95668450983982) (lf 4630585349) (lf 4630585349)) (node (lf 7583670313) (lf 1008898681950601256) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 138551887888460) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 8707809048879858073636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 963864884029063212) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 1098968476816801800) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162411) (lf 6936804531906789441586) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 516155) (lf 1117002670428586030) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 134148203937800) (lf 15369543845) (lf 15369543845)) (node (lf 3440993) (lf 8560226102284798001212) (lf 3440993) (lf 3440993))) (node (node (lf 7046897705) (lf 8265006121918684200988) (lf 7046897705) (lf 7046897705)) (node (lf 59929625469003) (lf 1135039055815114804) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 7748398213060121411620) (lf 62129856946281) (lf 62129856946281)) (node (lf 1008892084880957468) (lf 8707854109065387671632) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 13355835527) (lf 105564055535668) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 7896071247040891846696) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1080987069293920352) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 7231952430489609371686) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 1135014321366990912) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 7822284272944942678060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1044928579017981960) (lf 1843297) (lf 1843297)) (node (lf 3309881) (lf 9002893911361545863218) (lf 3309881) (lf 3309881))) (node (node (lf 1351843) (lf 756690504405811228) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1116992771199516724) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 9002749779680795328532) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309933) (lf 891820484265033796) (lf 3309933) (lf 3309933))) (node (node (lf 90068884532266470469812234) (lf 1008892084881031196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813011087502) (lf 8855301948771138011194) (lf 113813011087502) (lf 113813011087502)) (node (lf 111830139851395719213236274) (lf 9002812838871671652388) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 878304193193394216))) (node (node (node (lf 13624270987) (lf 136347495456820) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 981877083783921704) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072694859) (lf 1008926169741606988) (lf 67626072694859) (lf 67626072694859)) (node (lf 3219847) (lf 936839987864404006) (lf 3219847) (lf 3219847))) (node (node (lf 1946378251) (lf 117660831105100) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504349) (lf 9150512896649229615148) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 936852081955274760) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 7453331383668640809016) (lf 3293509) (lf 3293509))) (node (node (lf 1026915284114751620) (lf 783712100559470620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504384708614) (lf 1116998268757737524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 9002857866071852417044) (lf 15906726091) (lf 15906726091)) (node (lf 3539321) (lf 1062957271447437380) (lf 3539321) (lf 3539321))) (node (node (lf 59926403964965) (lf 774711498374479912) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 963880284305670208) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 7305793448880598712356) (lf 139104664461525) (lf 139104664461525)) (lf 1116985077504344104)))) (node (node (node (node (lf 1138823) (lf 1080958479508570156) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 7895990182247599030312) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 9298140903429819285568) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114409) (lf 8560199067492894195748) (lf 16712114409) (lf 16712114409))) (node (node (lf 1704078) (lf 954870335869190202) (lf 1704078) (lf 1704078)) (node (lf 101167352037526) (lf 9298275998224501112872) (lf 101167352037526) (lf 101167352037526)) (node (lf 51133398229021) (lf 747687700647411720) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522845) (lf 8707709972986590625834) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020239958042) (lf 1080980471888609364) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 900825490267832366) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 111056580591624) (lf 7852564549) (lf 7852564549)) (node (lf 3277139) (lf 891816086218522684) (lf 3277139) (lf 3277139))) (node (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435877294091) (lf 963886874261880884) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104396091565) (lf 7674593222366639472676) (lf 139104396091565) (lf 139104396091565)) (node (lf 878301993364799516) (lf 9002956974950468698186) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 1220741) (lf 954870335063883822) (lf 1220741) (lf 1220741)) (node (lf 1369155863667130408) (lf 7084369471799921393704) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 134704470319301) (lf 1135020369217814606) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088509751603462204) (lf 1062939679261392932) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10182981046450943836164) (lf 963877535526600768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 1116987273641361452) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 846767993437601800) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244337) (lf 7453331380370105925682) (lf 3244337) (lf 3244337))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 1116988373153185838) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 1062977062656868360) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 8707809062073997606972) (lf 3539297) (lf 3539297))) (node (node (lf 128105521160359) (lf 109961632383004) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504260) (lf 1008916279908368438) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584161873) (lf 8707628904894762926116) (lf 7584161873) (lf 7584161873)) (node (lf 1116982328255512604) (lf 9003002015344788996178) (lf 1116982328255512604) (lf 1116982328255512604)))) (node (node (node (lf 891803995751956615) (lf 13086851124) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33538661834773) (lf 9298023796645367906344) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430126278) (lf 1135039060915486832) (lf 14430126278) (lf 14430126278)) (node (lf 2072817) (lf 7231970444888118886438) (lf 2072817) (lf 2072817))) (node (node (lf 14429642899) (lf 116561655914580) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 9150449846254446313516) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 882803388063301640) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 936846584934170674) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 9150341751067296202780) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 954865381221548084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789159081) (lf 7231925398996240449556) (lf 132506789159081) (lf 132506789159081)) (node (lf 3482023) (lf 8117477227315245695044) (lf 3482023) (lf 3482023))) (node (node (lf 129205167038635) (lf 8265096193911231774748) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 1008916280176803898) (lf 62128917192783) (lf 62128917192783)) (node (lf 134156727763122) (lf 8707691955289546227748) (lf 134156727763122) (lf 134156727763122)) (lf 109964250382376))) (node (node (node (lf 1286283) (lf 864791194952532022) (lf 1286283) (lf 1286283)) (node (lf 93091568025198314593337380) (lf 1134999473396219944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439179) (lf 1117015860944044108) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 1062940778773020710) (lf 3178761) (lf 3178761))) (node (node (lf 3959644171) (lf 123158389325900) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 8265105209906579554348) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 1044938474622779400) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 9002857885863061717048) (lf 3260743) (lf 3260743))) (node (node (lf 100617059377319) (lf 8264925057125391384604) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 117661166649396) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 9002893894868871446548) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 8707908145663846449220) (lf 3391869) (lf 3391869))) (node (node (lf 7315365933) (lf 900814494748737576) (lf 7315365933) (lf 7315365933)) (node (lf 102157552558725185994768402) (lf 1117002671636545600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 882795692824231972) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 94568939159596)))) (node (node (node (node (lf 1204363) (lf 1135001675037114412) (lf 1204363) (lf 1204363)) (node (lf 11745411214) (lf 9150368779262130241576) (lf 11745411214) (lf 11745411214)) (node (lf 64327135158293) (lf 9150666030031676768320) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905574121656) (lf 936838888352776228) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813353) (lf 8855220876281263800364) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 846766893925957640) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195173) (lf 8707746001783609655338) (lf 3195173) (lf 3195173))) (node (node (lf 12684861595) (lf 1008923977362178134) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 8265006131814288850990) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443580645) (lf 114355115524104) (lf 16443580645) (lf 16443580645)) (node (lf 3211609) (lf 7674755365147364638780) (lf 3211609) (lf 3211609))) (node (node (lf 7046766631) (lf 8855274910680699322396) (lf 7046766631) (lf 7046766631)) (node (lf 981897982089117834) (lf 1135024762163740724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080994218402152620) (lf 8707610890496253411364) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 878307490923020316) (lf 8707854105766852788298) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13221666949) (lf 1008901984982138926) (lf 13221666949) (lf 13221666949)) (node (lf 92487031319405306755432466) (lf 7084387486198430908456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 1080980472224153684) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980484317) (lf 9003001990056021557284) (lf 16980484317) (lf 16980484317))) (node (node (lf 14295408787) (lf 1008911876090257472) (lf 14295408787) (lf 14295408787)) (node (lf 16711622825) (lf 9150404810258172526636) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 990883183660941320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3391797) (lf 8560136024794692288562) (lf 3391797) (lf 3391797))) (node (node (lf 10335993998) (lf 1135043458626453624) (lf 10335993998) (lf 10335993998)) (node (lf 1597507) (lf 7896161322331974303790) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 6567779561946705330196) (lf 1908841) (lf 1908841)) (node (lf 3178857) (lf 1062952873400926268) (lf 3178857) (lf 3178857))) (node (node (lf 127554691580068) (lf 981894680399265820) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465414) (lf 1008906378532192310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177937) (lf 7231925407792333471780) (lf 16175177937) (lf 16175177937)) (node (lf 774711505823563816) (lf 1044956066809086040) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 1188972292462395396) (lf 117660831105076) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64324987412501) (lf 963880282695057448) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211594469526) (lf 981901273039798348) (lf 118211594469526) (lf 118211594469526)) (node (lf 2040033) (lf 8707709970787567370278) (lf 2040033) (lf 2040033))) (node (node (lf 12416376981) (lf 123158725419104) (lf 12416376981) (lf 12416376981)) (node (lf 103366643761306) (lf 963880282963492908) (lf 103366643761306) (lf 103366643761306)) (node (lf 843877) (lf 97862440861704) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 990889780731117618) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 7084324429206577840156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 1135009369000722484) (lf 117111478853765) (lf 117111478853765)) (node (lf 8855486620552901755048) (lf 9002812830075578630164) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277173) (lf 8707800059272789360708) (lf 3277173) (lf 3277173))) (node (node (lf 8633859947400709554314) (lf 8265123215508996046876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595529) (lf 963872580610654266) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727597867061) (lf 7453331372673524531236) (lf 68727597867061) (lf 68727597867061)) (lf 954870334661230632))) (node (node (node (lf 1417373) (lf 927848737836482614) (lf 1417373) (lf 1417373)) (node (lf 30239992635415) (lf 8265096200508301541416) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960977617050) (lf 9150666037728258162766) (lf 120960977617050) (lf 120960977617050)) (node (lf 3293449) (lf 6936777505910978658346) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 138551552344140) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 8855446056262632734764) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 909834881834975240) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 7674737348549831868472) (lf 3195211) (lf 3195211))) (node (node (lf 127004935774343) (lf 837755296490618908) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 138551887888436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930637) (lf 7748542319452104507412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359103) (lf 8117477228414757322822) (lf 3359103) (lf 3359103))) (node (node (lf 15906218155) (lf 7895981175048344272936) (lf 15906218155) (lf 15906218155)) (node (lf 133605092925651) (lf 981890277923455040) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 9002893903664964468772) (lf 8121147447) (lf 8121147447)) (lf 878307491996762156))))))
set_option maxRecDepth 524288 in
private def p26269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d639c84e48cd71cf427241378d3604da025c67500950036335800c8d23050c26384d90e5a1de434880f1022a1ddc31386330e561e04368825f0599429601f843f06cd0b3619782cc859f0cbc1674473899211ca22ac4cb08a90efe26683be878713341e143fb868e0fea269c4c709a5135626384d49fa710a47e9508f8692423a851c14509ad41a61a4906882df053c0b75043829e410a826c56d209940a61a69028a0570d348155019869a4062806c32f201905a60a781689a470d3469150078686401a7eec3491fb9428625b8a3c82cf053c0b341dd82a607720efc15303bd0d961a4836486c70d241b1436786920d9a1b0c34906c10e7e1a6839e8bf705542fd418d82a206320c4c1510311063e0a8818e83c3054c0f0424582aa0912124c1550491102e1a7840a830f05440c3437f86960dfa126c1550499091e0aa82468497055412541e382a6078a1c0c34b07010df61a5837c86f30d2c1bc437b86960dea1d0c34d07410e8e1a683a288130d3c204508b8696422a837c2b91ae541b6294906ea0b3054c82c45038a0641b2822c14f2089402e0aa900a9fc700ec7f1474382a21d0a7efc03f1fbd427e28f85f2a13b025c84dc04d0315426610e81868227050c0895097946e063429d838ea12b147c2ae909389e617ca848c0d301c51c7639a871c8d931da436446fd8dfa08f20b6c1870312003c273816ca11f149c1b3508d80aa0e3a845c0550a7a0e02844c08f011a00a21acc34106b1421e00a84ed02d5360627a801d031535ce068829489af131c26b441f883e104c21584271ae1107e6c0841f083635ca6c0cd81085e3d8a203c34f080d4216044821ea107050417480f102294206042813ea0ff050c39b81150d2f1b9c34b507d81f218ac1f8847289b7131c26d507b88ce118c54150798a76158283bc0d1052541d639787678ed21d9a839c4c70286127c26b50718a76157281fc52f207d3ce66bb8f71082a3da2346c341006602e43468358880f17542034ac9869e0d2422549a1959226cc4d082e712d52f466b78f39083a3c52203c0b1080d2b265e88ad705d22b22837c039040a05aa836c4f5003a0632835c13901c11ace36d86b2a0d301041b34e299c52105c2078df69c5338a42108df4a0cf074416d423d829a08f25e8c2f305fe2f42832cc0513a20ba45f15063869e101a830c533008e151c82fc05f0e8b1d1433fc7290cfd41760688296a0b7054429d8188a0b315cc03a81e0a0af177c319435586820d5282accc3033e34da829c0d308b5414609c80e2a09f174c16d504d829601940e7504b829e08040b750498a260d6a377c7290ddd411e09c80e6a08b14bc020816c8d171ca434550438072059a820c155019e02a40c684f3049105be01c816e8c8f149432385f28d1b1bc436d868ca07f01040b54a378a7a28da81ec0b5022940ee21580b8839b01940e646bb8ee21aea81cc14f007a05b281bd0370a3214547bd50379bfa14446ff428586620a1281ac02f06ae016c374c6790dd140ce291816aa06300bc1ab502f8696013c0498380a05b00e40b5502b80da0e7a814c10101fa0e7a813c5a5005203ec09f4113898e136408990258e5a408e3bc8690a043034c073501f8112025a0b5c14f02d5062e0a8818a9a4701b41d04a3782a228da689cd011a460eb4689501d8a3e186c2ae501b81e611d280cc06d0745405e200847ea02b14742b7859ea0271b8c399c7350e65404601b80a10051403e06882b501cd403631580f90599402e2ea80b1049140262878160a00f14dc024836ea00b065c801c15f200301747ffc69f0cf31dcc33c4ffd8b661622344c1ab02bd15a62b4858a8ce71bb43398689016d1d363b0874c9ff719cc3af85e89ff3037422d4699828604dc26b86990f021caa05dc0bb1fef1a847fac7510d113f9635086730d1202e27eec03b06c91d2636287810ec505a6291816880070ea40014671869a19c23a1c53b036e0a3c028818c8d6b037c09f46718ae601d41d0466f8b6614240fb862f046a1ad435b866f0ce21d2c3a1858909c21512050c0a3014204fa37ec6bb0ee21d72002c1551fb9000e00280031fc91be639486f88d5f1d2435746f38ee21bf2336c66d0de53fce0a7816c9fbf0d247ef4ff18ee21aba7f7c6f50dfd3fb6069813e8e2f19cc38b4feb800a00047f4c53306d91d0633787409fc714847f146f58cde1bd27f3c52f1e053f962b483988e931dc43a446a98ee61aa27f1c34907120d927efc52b08860d9a353c7710d4d3c0e0a7816e8b4b035c06d80288b43169427485a081ab036406a8028976b033c0668028947b040423f4a3780aa06322fdc0a5049117d62fd84eb0be90ab615682ab053a0aa451e42ad855a2ed414f8a54855b0a841568a3697970bb45e54ef99e06103c2108ef89e073bec20b8f029fbb02942e9824884a70344073415f828e057a128c15109e6090c0c7424f849e3f741298ded04a23b0a127cfdf04ca093c1308dce9fc303fc16e425384a609a46de4831906222b2479c34f069a0d2478a8f291e723d1c1d5846d11e53f767ee8fdf9fbe09641378dba9fbf376412a8eb29fbb3744757825d1ded3f6e2da85b71e9130c61ec83d5186120c6418822b11f53f660268051027d3f5e085847e81cb03440724fd5806e031a7e9c4110842360a7e8c34108520d527e7c1450671) (q (ReplayFast.packedGroup 6 0x2dba076c991176203bc076830305ee2dbc5ae8665067a43645d690e5161903b64c88bb1171a43dc5d680ed03af198c5d440ed93222ec45c690f7175a2e945b780ef078612ac79681e521be21c443684cf07321314260872d081a11ac81181170236437407580ed16ba412451982df03f607fc0eb8de11e62170c01885850a9e152c0b185050d3a1714200871307f63caa87bcba5214f2dbc1e1822b214d2e9686f84ab078603bc333866517522eb41cc857f0e5a3cc481181ff022e03ac0788ba4a1bf050c0a090dea1eb1c8c39650f3822e43be34a86e2a19341041ac4ba585be2d721e1cba521e62dbc5d68231156e01fc4c8814121e62dbc5d6822b161a08c455b83c3171a43244c88b6f175a08ac5868231156e43dc87a82e90c4e12ac31a869721dd43de5d6857f21eb19645d850f38cce0f0e5d683c316de08c455b90f3175a0f0c5b7822b161a08c455b8ba9028a2e3425183990e5a408c877d0dd219340ec5ae43c397522eb4077833d2192050c4c882bb146608bc1e150c981de0cf45d690c921de2ada813c07b204d43265d68ba9171a4324879c07f1321432632d8bb109420e6439586d121e62c34044903b043a2d740e3c1c701e24322879c0ef067a439611490e481f703ec07e8028a1e3034c22e50ef845e4392864c2f7219143b61488248a1d71c8c38450e981fe0b7a2d5c3950b560f02873c03d1e05439615d8a32a1c71d0434f50e18dc61ccc26d50df96de199c5d450dd81e20ba408b50db894a0e6286cc1d105be04ec81a50d781e2432631382ce8c43402c16e40ef8c422dbc86480ef21ab2adc869d01f04462c32077c07f01dd43265d290c8a1a31cf436f50cf976a0382866c0c1017a00a2865c0c301d143265d680ef0c422dbc11883c28c4303bc31082bb2153048c07442898e821d2a077c0ef051219645d4486f80760d8a144c0ef212e21bc0778289212f195c5d642899322050c1448ab701de0b8c1188b6f06222d740788b8d0946425a820c6a50de10a26077865705112df6315839508e90a261448ba90cb203ba144cbad051221be1ec8b8c851303bc18a8b5d063626448548b6f01e20504171909681df2ec44c8904117520a2455b832b01de19945d640ef81de21ae11290a681df0b8c2528581028621bc43583d107321cb439890230e061cf43a886350c6e19442dc850b171a0edc077803302350a263108289175a2e945be8557218f081c2e150c380fa01e40144ba587d22df25a7c13d01c10a264c88bb120822ea45c684a50286188417183d90afe0e64397872d0d921cf431a864f0c4a189c5d28b5d02160c345b7822b161a074404482e1043208e40b88177169e430c14450418cc6410285ec087012d41065d6866716de0cac192822b208142d62bf84ab01e618941ca8635216a11d283ec6350d2f1a5c3be4b9587a20f545ca462380f6188a310d07d0cae42f45b78a33045a2adc82486210649431607c8474a187032409f4623976a038a310c22d078701fc55b439b827a038a1b4cb8d07a2430a077c143094a0e64396873d0e06408c39587070b0e42fc1db811702360ed431b86510c461894310813301da03bc21785e70eba1bcc33a800d07360da41e150c387a62e565ca90c18116025a85fc4a10b0e40168028398a17b199483e50bb8a76062a85cc101090142de09985a7078142c629e837ea0fb2eb45198b8d216e41f45d68ba907b22ec4334857f094242e41cc81432162264285cc2e30e5a1cf431a862716ba08bc1868ab6a16f2eb4519866704662dba85ac6db0ef542ce0a18398a1630c641178ab6a15f409408b50ad81120872855d013073142a62518b8ca14f407c586509980da020284bc117204a0e6283ec233045e2dbc18d8ab6a093089c820cb0d2077022481ac1d1043940c6078811686c314841b046ed8e2e1bb280dc62508e5402606180e2a00b18d47f4c73d0e593f46359866a9f9f148c7f94f398a3a157239cc1370e711e1628e90708e6b189439a478387d2170a3c0c0b10baa092a3bfc00f0032031a3bcc73d0c6d1dde3bd8695022d1a6626386988ee7054484c477182a2425a1a0c34120691da601690048ec3107c79c475f805640ea264c4c920f91d6e06890408eaf0d048244755868240c20e6c56d03991cd6264901a8e530d0c7f444d9828e40220adc14702b5072e0a581ca839f052c0e7439b868a0e6a1ccc4c709b10dbe1a1836e850f0cc41434175829205d2165c34507310a26198828885070cc4141423f865e0b2a0b0c14702c105760a3815c82c7051c0b1414d829a08fa393c32d1f9d0ce6196833886af0d041ab46e780663f421a9c34106a50d6e1a0835a87f30d1c1fc436b86860daa1b6c34306d90fde1a383f688e313242384475899211d21e0c4cd07811b9637386e48db31b9c36c46cd8dce1b3209bc735026d1a5639a86948e1b1cd438646db8e6a1c9a352c6db0d491a0636d86808e331ca438c404b8eae012a3a8c7570ea91c2e3ab870a8d831da4360473d8ef21dda391c7790e451c0e3bc87028da71de436946bf8ef21afa34dc7810d351c863c087208e0f1e0438346d18f021b42362c7810d891cee3a8875e8d6f1d8435b471f8ee61c7a387c7730e1d19d63b88674801b1dc400647138ee21c4a329c7850ca51ce63c186528d371dfc32945cf8eb6173a272c73b09c9) (ReplayFast.packedGroup 6 0x6be67481a3035e32aa8e5c42906b1472628b8358874711dc1d151c78a0213fc2d2802906e611728e2c0a1018d470e2908fdca38317fc14251bf8376148c0e1406780d6019c10e4bb18afe18dc5d84f5380a60dea774c04f027d3b560d68ce89b1f363c6ad82551a91363e13682571b8d35f6043813e9ab3356412e825b1af935666ac82731da935766c78ee904e635726c7c25d04b6363a762cf5304ba3b128dec08b027d46ee2328c1aa37346e41d983ad1e4546e678783af1e11337e6538cdf04aa33ca8dbc2e505d226324c4c2e505d226228dac23b04f146ce82181b9224e170a8d8c06b03c146be03d8077219d46b60a18114a357050c08b50dd8282437253fc48d18cd1a3604d825b0d1929f653e846514fd46a62e8840aa34f174c8b246fd8ba617ca05dc03101760582215c09b0b921bf42154a7987aa29e27f5c50f034e3fac8718160a08b06cc82251a5835605828d1c6790d0902e601880b8a343049425f519f82ba00b480050f9805a43e28cec02d2285466e0ba86a70ced432601a90c8a333052c0f4820d0399465e0918fd4a32b1a0437d4feb8a1e069c7f551378296142489b519382460caa8c8c24905c1322620d91448af3122464445438af2150a11ac20d04691da60228768a0d314bc8344049877601228c7c535008a06840ba46898a1e1a228c6c57103c1462e4e8848d18ed423e01f908ea31311b40a651878ba61aae052824a86db146c3554049809214dc1b65185a0ea184a8c1c2b701cd453e273914ea3032e244c2848d170d45fe27c840a8a5b14b40b7517d8a4e3f72868c1450c4a122c17e910d21a218ca8bdc00f09ce0d928bcc27302c145de08582de837b05440a781bca163015485843df87be0f32869d0750c2126e686989b8852f0adc14b4c93809205d2369c6d305993246649825d04be3242649cc9304e6326a8bac53906f945ce2b783a0a2e317942bf8542a2df077c278818aa2db15cc1d1516b8202120a38cc533008e0db2358c7190d6145a6145818ca2cf14cc2a35165851609228b1c0d308b11ade27484e7078a0df400b83a08d5700d40b141d583aa041c16c423582ea08d435b86aaa2c300dc063801f803e0202376c6ed06b53f9635186ef006a37521fdc09b1fc9053604f85cd07f50026004814ca2bf1b943b7423d8d7608f28aec56b0b15456e2998fea9fdf01743a2c7450a893fae2db854480070eec0018fef1fd545662998544a2af1744831515582c241041ab5153824602028a8c6e906b1451601791449fa315b47e8904ca29f13c42d1416b801e05aa8a6c4f10b35452e2b78d22960f2c1c5b041a9806206a487c5149805a011c87c514789f217ca8a2d13b06b143268648160a287011c02f514180d6078a89fd13b06ad44f60239000a24b01b4892513b8de21a0402f51398cfe017a89bc56b0ce90b2e2b682ca8857142c12f842aa26b1c5c37b50618a1618148305133899a020c09b4ff78136096c7fb442b8b9210aa898c53d00aa063a897c56f203144b610480808bcf11dc80c442b8c0a10ac2f3512b8ade166a894c22712e1449e294820502dd2d7e1748b5ea24b15cc0f151238ba2448628f85f6a23f04947ea511d8c8a17d288dc98112fe0bac4c94ff781723fdc26c51198a66011c1b751178a720dfa88ac5cd013e0fe2583cb0704562dea350c73b0d41444e03581dca22314b47f9510f87ca0f32886c2fd0671442e19786270d3544268848b6105d62d4a884c2f105fa2f12883c98316fe0bdc5a95105a082057a881c15302a2086a22fc40508bd4406313863490e300a48448870a1ff00c40ad50fd8a563f7287dc7330db60e64095847496df122c312814321b60c245b750f980be3ffc0b050f7810a021c01450ed81e2189c16650e5862a0b7a7c8c489072a0f4c7c850d78616072486b50df9bd6069467c46a58d4a19aa86cc4a51321375628d83588c6f3fa431b499185ee2642674cce9036206946ea4ce999d2069c64e50d58b4a1172808c06b02a64042869c3d71385429e85784d6859f050c167471d8bfa306c3b687330e3a136c0968454a00b160431b4c8b8c4a401260dc5fd0c2102ae05780ab027d279625084a3091227924ecc4a10946126c4ec4c0d801e005c0404b4381fe04fa128c25121d915962b28c8a956f032c55b4b3780d615c40ef4aef87a2430432d83d1203e01fc32c8b3715de306c580822316852bbe1e98b3d181a088c5774b37966e30141118aec98ff01ac0ef4a33862e43a22b2cc7b07a631fa167c0f10c5612341678a33022d158e2b184e70ac9425e0478181043d41f605f80c5005141261fe845a9e5714942f94bb182860f6486d4bad8c4a18d25d4ca330229279e5d489e7095631da5d4c4a5094227425d2c70b0e612e560528244971b037422e4b6f9fd218ca5aec34f069a11f2586c093043d2ade30082848c430acc3104a338d2a1b5a4c8c0f10c4e41f408b4691894a1a42438c1d3043921b636d86d690d705dc10d462182ee087c09e82968b0b042c3108fd686d30c3486c41d781260872076c585175a075c1b480ec8b0b03b45ca8b8c8a9f00ec84743c38276025a076c3c301da153c5b7807f21a9153e1e186650a9e2eb44358ab68a9f01fc076c0ed212e03b432d90a681df2ed407340ed93220f0c0778bb1171a03b455b830b0b0e3cc42d0866521a6))) (q (q (ReplayFast.packedGroup 6 0x49fe04b9263827a039a5d2c3e924c5135e5d284d6a4fb111c22685d10be549ee1a78349088949e62ea8444a487175422551d397e6490c5f450d7918222b41e988b0a063474c6f081e91b591b5e25290d70dae1a5481852779a7a07ac6a65275a13a0a62939d253124549c624c8bfe8d2703c42f080b5236a1a4c0884e85a4e207dc0f48e84a4e33a040f58ef4a4df07ac6d24d5383ea079c6a951ab8946044a143c14307321cbc39686c920460a1c09891aaa4db12cc086523da47a231c11687eca47b08bc11887d2a30703448c14ed59daa06c491e526b82820bec19c526982a2053c0dd5267806e0d9a65ec1a5197925764ae895b05d22a924aec2fb05ca2572932c13d012d498e2ab85c287ff0ffc22d469789521a5a930c0cf01cd1dae2ef857f0ed6183a81ec0f105de40f230ad0750c29497e885862705ee1dd43194ba9a1da0bdc0788ba8a4bb00b4800868895332a9c1158a98a4b70054011808092bf0c244af52598b663dba92bc3e7203d49562328ad0a4a70d3c1a584568bab05541a785d50a09205640888150a0949460908080a49f0a948f551f3a3e62b8a926c0d10572039a925c2ab13dd480612f8dc69dab41fc91e4e75a402069c0c98e74835f3b540d7520b856e063a752cea5241542ae0a284a12156434e154910c9543177c55050af8bc2126c8694765828a0bec85746bf847617fc13b86bf0eca183a924c4a109a52c962c384549543134c397872d0ece1cf4308864f20ad295e5508b250446088452b4b25964a08b45104aa1954228241138ad89887316462185e116fd483e63e85e1171d30de61783d3186d43ae5be90eb0b553a960fa8ea49d4f3a9c90752478c4a03cc34bc6330d2e0452922c5e301d93a9675281e71c49490692282212481491658f822d1435490e1e98beaa1f70e543128bad975a43ec3bd524184462942591d241045a08845915241943e088c52a523fa47e08b41108b16a47f28441118a489d4f079c0fa8ea6a47b329c0d38d2a9983069c0c98cc0a1a7434c26950b99596089c54e507f834a38d26cec1b1033a06946ce44b7896e42e231bc0dd053111562ef86368197032c22a4fe9860a3fa231bc4a521b60c2431b4fe98bbe3fa26aed07f0731352e6ae8d4b247a390a906c0472232465402e411b8236483291ec25f04e6372a356c6ad192548ee655825d19c548e62528303202548de28e8392a063050c1799030a15f128c6acd0ab0e4d352e6ae8d4a9a8f35646a34ad58286128c1828a9fa15e136a502c23116c127b65028a0f13da2b541138a9ea46b00d41ad5233808e48c682f9158a45f0b5c09f522da3c2136a915cd2b0b6634b23bcc7790dbd48a628f85211a191d5e1d687568813042c0818408a27b00b489e868882c300d40b052278ece1832648c0351921489601680351991324e29b8c92a00b05041818338992b1c8c36f4a05941e27b45024c91a20a0d5a3bbc0f30eee2eb208dc1571922325412d8ce682330464095811a9fd3129486d8fe92009488e25290db204a046a817d08b205e0862590ca7b16422a3264bc0510319066e0d6819b192d383e60182231669351e7078d4704be370290fc781053131ee90f8231044a2c5a635c5810b0630ba529cc7b08ca31aa507ca53046208941178a0ea4434854532822116594856112822f1421484690892149817300c60c83d31815487e596822317e9487608582e0a437315c2c38c2aa3d347a470c8dfd075638f2590c3d314e5294e5908a530446287290cc0550315485e64b819f195548565fa822d14c9484e3748062851f01441475211845e08c45244d99994e06746cc520f9c6e07ac6d84a9b811a2a6a906cc91195d482e71281eb1b59482619c915f0c25481e09d821ea40b30641118b408d271b043494fab96da088c5854b21845a08845904fa99f5216cc7d552038bbe1842900ce35033e36628ffc08b07c2025a8f8d1f1157e0a7456b519ba28614dc8cd51fd875a1d5237cc2bb057a158a356c6ad0df2401a147c28f0319388e8fe85b51c4547f672085b71c4947ee1d68ca2a1c3051487051f980d2047c0404e238b66388a8fbcdef075a38028fac047228947ce4fb8233159547c615082ab1575477e1d68d18953701ac10c49ed953608ac11989ec953727d41148a9a8ed7477c3b55013a146404c39350e1a1c21c9a8f7c047227d47b624a83951f3d46168c284da852f05dc14b51eb8bfe184a8f4d1e91bf20ebc6f851e9875a0ecc70a513f805e44fa8f3cae315ce15fc56d51e5a0ea136a8f1c0890431478639891df8ea216e260fd1df183e088c5a351df8462089459151dd824a45828c7c2df21d2041c0405139805e01148c791390d59476e5028a730b0e2a520b3c03d02cd4766022913aa3af08a45714e8f9d1e07dc0f48ea49d1f3cc40f58e8e9fa30d147e84871a20621c238ec4650e39322e2458c8a9fef00c47fb41a984ce06a2128c05104a11a461788690a3ab109c8e451a58a1e4692215c25f085544ce19991328b57020c2d54b7d81f22df20b6c14f02d90d5e28d83568d1300b4344429781a20a5a876c2f721d9436e0a190da839b052c0e64b3783fe2cda887c08b221d0d5e01a8356a3a707cc0f38e8ea3a3474411182270f7d47463e882210ff9473e0aa815306460cac07f82e0a39b14343aa509980764262674c52f2095) (ReplayFast.packedGroup 6 0x318c5ba85df18814c46988891b127e178443a531198c624642ef885aa61f005c0469245831a087a631c5dd24892e0e6328b830bbe318a986c52706c94c2e29d818ca58f1d0c07151a9836e41e2860c51d0ab52f2e2c992c680c70ae482e406187ca4302000c063000201825b3d0b1043d03f606080bd211204fc07e90cc96af11348d48446892312441f88fb695872d9c5ab8aad05ca2b0a5abc2f905ce2d5a5b3cacf17962d9a984caa915960bf45735307a60e2d841808b7ea60f0be41838bf89003200440180288db3139c278859c8d8f07c46f4412d82aa033406886d8825704b409586c6a59b1b8436e86c90da24b34142521f81ba2e347fc8c3d243d4be60688298a5df1474278861d0ab948c602385b30a1206c491852e7872a169c2bf84950c4a16e43ac86db0e1a11d409983c097ff250c4aa822b12952f9e5f38bfea5cb26bc60e84991825306660c92e4a433314c5f983031381472e01591ca84a302a412851d58a364be28d2c57725cd311e01791d4988b00b48d24c3d8a7a486222fc0d708bd2eee18b8fe0947330f46228c5108c2311a157ca3917760a9c1578bb297772eec1518bf6a5db08cc1158a12a317462c6384c45987a119c6224c3d987a31042328c38920b0f641ea8904a42f299453183d914b1455679e819f1cb53f963b0841f085210446c24b2d8a3a167a58bd2ed162e2cb41138bf4962f08a41198b169903089c59a4b21892e128c640447980e611e40864a798a3600d48aa4a6b964229ac1ec8a789cf3485c7f281ab032e39e260ccc19044e08cc5a04a399492299c1528a38a5cb4bbc52851e1a3c20e628a4c50f229129ae53883d714d52b1656292e4a60b29244fb82ff12994c0e0a28143129530866108c2a859701941655301882a10947db5217997e32a40cc8d309fcb38ec0d08d9a9b3b083489c4cc19b3a330490b436d9fca0db297fc5171c854bf60d2815a9fff08a4119882695770abc1538aba82c700b402d8fff02c54bee0159060a5f3144c2868e40a5ef143c28a851b1eed4bd6044909ca273068489c4cdd8b8e172466e52eb832e4baa00fc011003d397672e8cf7193e066465b4e5d9cba37a40d08d949cbb065c0d58e5ca5e7088c50a52f189462a7e0a18a9e983330641148b1ea5df2a341158a1a8fa71f4c42288c7045220a2422c233044e21123e9c7ed0f8a08ac3e94c4588c631128dec0690101013e93283c3012e46f402752ed942229241158a64986330c46144a5f94ce298c2328a5e98670f4c61951ef8a2647ba975c04521f14ba628485131ed9484e28a85091c693f1e28a90f89f671d5401792129ecf3ecc7b78f7b08263d9a7d9cfb30822109c7de4fb39f8e106c7d94e6d808e011473652e78a2640da972d2e5135d2b1e56389a515960bcc5e252bf82864afa972cbcd05e62b4a62fc48d18bd2b1e56382ff05d22b02563c96105ce26624f0c3d913c1135e26b85aa933f14543b44969958e25a4173899ea5c7004c0108080986330c462752e19b06106c6ba52dd97e64b745fa52df8f6612344954c918a363242610c3d718410a0e2ff8282a5bb0f5c5f54f238d2a0442562cac5133a0b9c4b34ac785fe0ba45634ac585fe0ba45624f099e460ec41d38f089e473c8c1d28f0ea5b70d2c1a4838ea5b30d2c1a4838aa5af074418a8208a5ab13ac12552b3820a4aca965c2fd259649aa969c5250df94b46372926aa3cb11948f291ba8db3092427f8bb48d8f1b1c8e04653865e17fc150823b0ca61b3436c92cfa3824b3609882cca59712ac3bc46d3a2be480a0e3c6d1038d1b1e36986c6a50b15fc8804eef85de0bc44da4eed9dda3bd41d68eeea4e349c46034b3f81e64a5241dcb3f10764a12964c14509b54b1e2cc8504a30b17f42329184a4bf177c92f437786ee015a962c0a708894b0e1788998a543238495088d2a5830c0c3bb52bf81e22a7a95ec2ef17892c4e1748b129e6714942cd45798af23cca5ffc9af179a0bdc60e4be5891a2ffa4cdcbe513a60bac4cd4be5a4720ba45f24f3393ce32322bcc9e718fa279c2bc4ed99db209547134eb99bc23ae412e8f32a5770bac4cc5293a5262fa295ccf310b663cba645c57f19154ace9598482a56f174c12443c981160f22948d29116da2f3c17789b0a56b146c3b452b38902100c26252b1810e015a800c02d2005056e016900102b54abe20684c49f533ea42db85b51f852786251848913c12f062fe85ff17814ab67b8825d1d91036604380d900ad4a3e870928e92eb25d44d250d5a4a64352955c8511196177c46749a385ca0bec17e89a297cf46dc5f3899d06122d62921c5d324854aa647388e108ca236a953c2ab17754a3e9478c4e92eb270c1158974a52730ac1158b26a4db02949494c0b862a49b2604c46517dd2fee6058bfb18120f546004bfb87ae0f645fd52a58286488a951cb2f04563152950c3d311a14a4e94990f6a53f0bec4e3529d89561264637529b875a4a66289913ea52f050417d926b21de044294ac14105f643cc93550af8bfe42ba949c4ff049125c617d82e512e14a46948898f05d22d6a948c2fb05ca267a4bdc2fb05fa25ea947c22b16554a3645487a105f6214a840c06921014a2e05682d30489013e027837ca5130fa491f525180d24942943c23b156d4a165da9008a15f119c857528383ea3a5a940c11d0101)) (q (ReplayFast.packedGroup 6 0x47b63ff802309f60d341a791ed1bd63c9c0f3927b1d2d47b61a6834f03e60bd470c91ed111d49ee0f091eda64249ec45d5169a47a1ffa5d6c2e30c421ffc75488b1004613ec1a6834f215a078499083171176233c3129169262a22b446090d70b0e12541ca8baca2d3188446787ff1d5222c427684fb118e16742c081271fc30d348f688ac8c4313fc013802309f601fc31082491fc1188603f802309f618848b4830f265f078485651698112008c03f821f003a13ec27a833d22d23f8685681e1061e3f82640cc8118c94c7615a8d72a5ff217c3488898a5ef0d341a7889126422372976c939091a24c27d8c34d069e11ea34bc6970932129449446978f62122c3d645e386963ec205ac0b50bc61a5a45bc459116d12c6258877ca5cf156496d510185ee440293dc027003a008c00a9209872a1b52874c5ed24f53ec62fe90f1116d3aa61a5834d0c692d761a4834f11e73ec47b5841b1f8120de1a4834f1f623dac20e8d868efb04045ae424f8f52093c07f813b004613ec3be88b300fe202c0f08223043a20da3bec77d1226093c080891101fe13b401184fb0cca01fc48b88ed1016167c0f0858309123d140f48ea88efb198c03f8917101608c433388b28c6b024c1e7424f90b613fc276824f0bf2246c5ae89110c6a0bf445988ed0cca125418c89170cc215fc9888fca8c6b13fc276824f0bf22d7431a89130cbe4c44479463589fe13b412785f912362d744888349069a122c7a393110c6a3d148dc88ec8c6b122c3128577224e18d46f3877d04d21b9439386611165093e27f84ed09f619542fb864d049e43a40ff86570b3d093e27684ff0caa17dc3268919004e0d2c1a78897049604a4893824f01be196422c8913121e17f42328cdf2412220411d8ee11d76371e1378dc6a4130a6c15a82b711661f7c1728145241206ac6f252cf85720392901d20314e1492e9258a06a59b0c0c4624b5f918a268c5af52b99ada37ac1398f4c9b9f34fc1378c649a7f373c6a782591a7d373e12b82711b9d48be2158d42a41f48e44a65203929e48e453b51d587ca170a8e0c657229d45c615a90769887050c2468d5c93ab1224251849b13a90fd662183f4a29b453451251538fd61f0c11587d0a29b28c41158a0aa28f42144f6513d8cb6446e33285a0a233139c8a64d5b8a363b0a6a4cd891a9209746ad4291852248ba882c6390c7e113287ac5712159438e2749146a19318dc0588ff8a06719542fc4fcda5ee47546fe85091bf53b0e01a910506b12f4e1848bd29abf3f6c95c4a8788ce1184543445b83f6077a202d2b309810dc6600846517f901be045806e81af0d2c1b880d708b6101428242c58b86195c2d141cf8b2e0822004c2c50012073a6aac51b21910f2e04583e50795322e0a1848d07311c561ea92e68deb15c40ff91b08d0b034464b43f58d0a37fa1a3c047068e19b400683f52231150e15b913087f30f146a243f789e613ac2ad400b88a214cc1a186050826171c1fb800b000e0dbc37b866d0dea1cec39f84e50a8617921fbc5c70a661444228860507f21c5438987410eba45c21b5c04708a20dac1fb436187120d82640c25d04de09cc6aa4c6598ca096c1368ec298cb35bc12a8d5e932305dc10f46af85760cf20e3c4ab1322318c2bb868f038e08222c6c1f10b1a1abc8264c6381e20bdc08b477789321dda5c1c1ab2279231688d89a31dde265a45fc51d0b7a166a327c19d228918ae253903c825f13ac2cd40f9872a18ac07c8b7d0c9e1c94097870b07810e8e22683a30895204e082840308f91ebe1ec8c8a8ec712241ca864f873243d423a42cd8c9e0b32391c50d2289012e178804a8e3f2e0c631920e8dab22b445580288d9b13f427785a28d971b2c5258b190452300a365d2ed190229ca344c4f709de156a343d25308b604fc05390f68d0b055c6218ecf04b635da341c5130a1a145c7e645cf8a1a4bfa2d7c4f109d215722c5c4f509da1572298c4f709de1572234c4fd09de166a18cc4fb09da166a13bc4f109d2156a02cc02d00b108fe4e48c65094a31820ccc03d206504d6020931c8267114488c4131806e454a095c3d9073103de293912a81eb143c0d5868921c6459a025c2a1047617fc31385df259a1c8c09586bd0ec61dd419c91b504ee480c30786330c6202cc0188147084a142424292cf0daa43b4166823f026604c409a80eb01ea03dc2b581ef2382194c36586cd0b5e14c499781ab033202dc34186870d0a1d3438f858b094211a418c8675001a173c228804a863323143d788bf10260c6409448c58cce198c462532f8062057c351868b016d4b3e2ef862704760a8439186bd236a02cc36491c10192038a095c2a1047604aa391c6c50da24b3a38dc7230e35429e0a190a6a65314e41bc410982124ca2996c3d1071501be03783a0a1ff147c2ad43fba1fe00c41fd532b82160b728afd15f0c1d4ca60828028a64f43bc19c532581160f2a991c13b09054c860858482879b022c1e6436ba26a0daa387c4f10b3d1bfe38786fea63f15ac0e5531d8a5e0d92388c05d0d021c42801c02d01020794801531b80823f9a98cc1690a46439c0dc80e8a62f18bc28885889ab305146ac531587d6407a8b6c07522d94c4e1f28089043e351602a8d449aaf3f640c74c43988609cc12e8d569a8b14f41be4c439a8a097c6df4c419886) (ReplayFast.packedGroup 6 0x12f405980f90f5a0cdc08c450386960d241c7853f065e135496c83d10b7216a42d381cb106a02d4842924f02ee21fa26dc34b06920d3468b8f551efa011c1dec51722890cbe1a58349071e13542ab85590a7e4b641e8834d069e23ec49d850303960f9c4848935065e24b4244839509a6345c7aa8f931efa1cbc0238767077a1832197c34b06920e3c26a855725b214fc2ac83e7126a24ec28188fb07a20d341a7932111420cbc3da84b70efa24f425a9249122e1cbc2ee9226865f0d2c1a4838f09aa155c96c853f0ab20f9c49a81cb121224ec28188fb07a20d341a7814309b61cbc396876720461cf4309860d065e345c7aa8f931efa011c1dec51719110cbe14d80f109460cbc1a4834b0bc63d3c1de86990192039a2f1c3ad2202437449e85a38cb603e2281c5fd24e5135696c8023002a13543e083e90fda020491e82250c421f1226ac4ed002a3fcc1a58349071e4b6426a85030b16198407c85a30f960a743e445a386960d241c7924d0b15140e96c834b06920e3c26a85530fe2199407c82ab0f9113561f4853f0b1619843f680f907a2072c1f387dd0fd2169c870814505c648b42bb82090fa6074403f87cf05d21e2a266c25d06d912c61a4834f083e3dc4229cd89083a3ed21dac4ff004e0adc0bb886b20ee07441254369891243aa07cc027003a008c00a88a9039603e436a41cb86960d341f083c881f30da446080f9119e0d341a790d708a622ec99090a11f6212cc447879f090a22cc0a181cb076a13520e5c0f9119e072c09c8fb1096622cc1b488c106960d3c23088b688a70da486b88b1118203e446780b51052008c27d84890b5643ac383888f0e56322c3cf8a3300fe077a1b4c0f90cb2233a0e5c34d069e120a07cc1cb01f21e7c456858700fe1ffa198c45308e5072e19881cb07a2168c86b41cb866223044568369118e03e43cf81cb0efa22ec266834d0b463e4445841cb8662230445684a1016a20a425885030b4622c42d5839503961c222d1c34b069a0f1a258c4b10a070da446384cd87d222a2258c8bb01f21e7c1a6834f2642049c03f8023016a13ec0f1862d09da1ffc2d18e8e86d302d441480f90f3e01fc11287fe8663198c07c879f066212ec456862d118e0c642bf88b30c5a13fc2768349069e17e47b34331915a18b41988663118e0c642bf80f90f3e12c445d8495069a3e7c1ca83e311610cc607c879f096222ec45684950c5a0d2c1a68663118e0c641e3857f1f1622c47d783bb1f3d03e607c83311182050c45684ab016a20a41a6834f1162435c1cc872b0e5a1c1c81185ab11764c84631888e86630d2c1a683c907c222a207cc34b069a0d3c07c82f7111e4c8419888bb115a12ac05a8829072a1cd4392870b0b560f541b440f9915a03e41b4c663118d03e61a5834d01f20cc645883e3079103e605a88290b5212ac1a6834f099a42d445d9321111e4a143ba910b0bc6197c46540b586620da442880f906620da4467879f1d5222c427f84ed06960d3418485030d2e230405a83d7118e197481d92ab0be60cac79483bb1e3902d619880f906d21e7c1a7834d0a064c8445d80f3119e189434b88c10612050c05a88b3093235745b780b30bb22b2234bd315066203e41b4834f069a140c99088bb0f3e233c1848ea91162009c00e8023002a231c85a86d48a070cc407c83690f3e233c18483250d2e03e41988369119e3aa44588663115a0c64463857f07aa140c7984697866203e41b4888f119e1e7c75488c121ae1a421b4c4ff004e496c1b4824b0112007427a931d248a1abc335c1fd215918a615a931d05a20cf22e5c69725da1ef207cc65b004613ec1a6834f10f203e445d93210b96231c856859703c1172e07c88bb1f6222b41a6834f096622cc2429321111e0cc43cf86591182050c09583b58e5a408c315885081f321e431f80f883971c0c1da40f986621e7c0798659118212340a188790aee3aa44588787041613b427d833f06920d2c1a6834f115222b486b83951f223d5c7ca8f7f07d2231c2cf85a703ca478407c87630a1a14cc44785cb0c5207443358ea30d66072a43cc65910f112be2578fb090f30cc401180150102009c00e8023002a1b5446088a91d5222c41e983310f3e128c380888f069a0d3c43c8657118e169c07c88bb0786120a43ccea911620f4c198879f09461c04447814307d2231c2d3812b0e5a408c07c88bb1f6212cc459903d10a11c0604484ff004e13b400a81d1062a4b5c10c82db1fe616060bb8248866301fc198450387ce22a2198cea90c4222c404484ed004613ec1a6834f0ffe0cc42c088cf0a0642b44c8931503c222b42d190871182435c990858723da128445d82e321f516060448331004613ec84290ad03c20a445dd45038c420cc43ff8089132248f2198c62109da13ec19890850a0616042d18ba51151160601184fb215a078427f802704922eea198cbad0c421ffc75488b109da13ec4638331115a167c2c1834d096e22ec3ff88ad072a3c9c1a684ed03e605bc70c43318c42231c5d6887909da13ec467859d22d2188475488b10ffe16040c885a7066213341a4834b069a0d3c90482f5111e4c8445d86251fc21214456839507aa1c547c08f5b076a1c0468d869b005e18049065209804613ec1a68f27265e3aa431088b1004e00740118015069a0d3c99092091175)))) (q (q (ReplayFast.packedGroup 6 0xe540e587a689f7198407c82fd0f2913961a4834b07ce0e2a23ac5f3159111c61a6834f08e211447088d7f04de11047cb447186960d347008d7904de11047c143bf88ea11c43288451077d135e33380f889ab0e5439a44d38c4a18ca258c34b069e37142288dc0895f00d428d83ab0dda46220b0c51b02c1126e07f82d888df030c223445ba59a2d7a1dec66101f10ed617d85a28107020c4688023004e007400a8083077a20041a4834d076a3d5427d845b11a60e5497b82c303c23a6c85681c910590ef6041807f0f420ef497b80f108de198c33288e101f2128c17490a688df0ed41a4834b1e9e0d347aa808308b6234c1dd8f5d077a237447183ed095e23a418c857f1edd116e1a5834d0783022c1e743bd80fe020c1a78349076a3d8c1a68f55069611ac1ca846d11a63dac754910f079220b447183e30456168c26043b588b60ef404183c1016a20b407c83b5004600541a5865b11d219944718319045215fc71b8f891a5a146c023807f2005116e04183c1016a20b407c8027003a008c00a8801044a199447143c18106234422d83b50106009c00e802309f600541a683c1100208c411188e3105a0f2c85688d303c20b0c97b83951c2607cc79043c1810601fc3d083c105d24bdc24d88908783116c1e08191076a008c00a834b08dd126e041807f0f42125c0a0845b0782020c27f8027093620b404481d120ce160410c449b81060d3411588e30cc60f2c47088d32542135a237cde51e2e33cc28d80472005116e04182e308b64bdc44883bd08de1e8492d814101e6125c18a811711d21a3c3bb8721075a1cd222dc08311a2020c22d87a108df0d241a78123024e111c46b84b1106d116e04188d101e20b8c041845b105a08ac471866311c2128c853445b821e0b0c19a866b06410f061da80830fae07341168d81100642b481d807f11221e8417481fd1bca069467943b5876a13b400a8f030106214c03f928d0f42196c18488e8877b020c46843b5877a020c1a68f21224e0ed479f43bd89da412a1dac3ad11a10cfe7f8904c865f112c324844684070adc12441498a2647f2041c083032213b400a8149016a36047f981cd9b32064c65e4149a5b20d2c1a4838f01060fa41e884fb046608b440c83e700fe24d447d87b50946052445f81cd0eca21a20e6c1ad066e34a43258cf282934b641a4808307d208cc1168819108a01fc3da88fb07ce24d41e8834d029206b46828d17075a34b20a4d2c90e6e1b94870900505d224f438088a08107052407c80b525b20d2c1a4838f09aa155c19783b508de14fc1e881cd07ce13fc27684fb069213d41a6834f1082072c2d48225120e16e440a80830eb21d4c32d870d0e7a0c6449c83c10b563dbc1d5892900fe4c843d89101113907360a480f9016a4b641a58349071e135419783b508de156401184fb0b0615f41de8f4f1a0a011c8008df7036a116c73386671d3608344204149a5b20d2c1a4838f09aa155c19783b508de052418c82030afe0f9c49c4149865e4b641a58349071e13541da846f046208ac2ac833f069a0d3c0e682030af615f41de8f4f1eaa3d8c68283af008e3dac8008df7036a06e47338efb029214dc64983370d523c3427286490b8e3dc21dec4ff09da0d2c1a6834f075a345c7c98f7d008e4514206841b0bee3e72101c32f06960d241c784d5046208ac6968f891ede011c017805d0cee19e4353869f192639dc0da8e3702bf146c0af41cd865e0d2c1a4838f09aa155c118822b09da13ec1a6859f077a3d3c7aa8d05008e080c6fb802d00ba19dc7f881cd03fe3a6a101c1b904063bec19b8f0c877b13b41a58349071e13542ab84fb0b3e134c10292d906960ed4237834d1c26329c70383ab008e38cc322849b077a38e2269c32f25b20d2c1da846f046200d428d815f1d861a8c33f849b096234a48a18f8689630d341a783ab082e3e4a24dc40d0c8a12c4013911e88df0f9c47b43b5865e0d2c1a4838f09aa155c2ac853f25b20f4423788fd0936134c39787670b460cd49278231106221f41da880689a74b242d1449b88de0d2c1a4838f09aa156447e853f25b20f4447f849b2592134c86d80f9093a1e9447682bb2195126e47f849b0e5e1d9c30685df10ad126e2fe925311dd11be197834b06920e3c26a85590a7e4b641e8846f0936134c398875109b616e4281857f127d140e1a58349071e13542ac846f065e14fc96c83d10936134c39887510e5a408c1a6834f0a0616c449793210966428445189190f72050c31580ec8b63126c269872b0e0e16c442485ab0396242a2d8c49b09a61cc43a884db0b72160c40e85770e561c84754870112162df445144db8b52169c26d450386920d347cc8f6b1f620eb449785b9072a16a426dc90b1d52212224dc48509123ec4497446fa5b20f44237876d0e66492496484d301f21214244834d069e196c23d893088df135423785ff0bfa494c8c1888288df0d2c1a4838f0a7e4b641e8834f0c1a176423792492592134c07c84850936111432d891a88df0d2c1a4838f0a7e18342ec8613099e0d3c237840d09362d7420f84db234111be1a58349071e14fc309846f09b70a6c1a6834f208e120a237c34b06920e3c29f832f0c1a184c26d87310ea21cb4811872b0bb2131c1a785030afe0eb41d78c8f1ec63dac2d8869b08de24444988ac90cb6) (q (ReplayFast.packedGroup 6 0x17cc3d892a925b614fc32d80f902820bec155915f0671038624885aa816b008c18c801d004e005449b83bd1232031c23a40238632007409284ff09da0d241a784cf08c21194011891925521ee42228447016603b42f98fb1125e0ed4079834906964cb462140238632118400e812509fe009c2768349002a0d341a780230f421ea49738445088e0f247f9878b0bb202cc3ca87bd09f6038405a80f90f22360415e80630f2e092414f81731caa392c7288e531c9e12bc6c940e1869a0d3c0a290d305521b8486886c10f5a09e499082390f3641bc11d879680470c6423080230c26198407c82fb10ea0f2442d4023824a0d241a783bf091a008c0708445088e1764059841511d20efc092834f0692038422285d9088e02cc20a848d01e646b4811872d0046050c0e584bb1279072e1cc83d70396243220ac48d0286491a070c3bf091a008c0a1831908c2133c46b85370a06245c3d788ec80470f2418c846111ae4b9c00e84ff004e13b40118015018e216c7f9846f082a092409682b901c111be092834b069e11bc2288d8304b638aa237cd7b04b6382220ac12506960d3c76e84511da10f2609290e8877f0efc18c8461024a0d241a6834f088a11ec48843bf8632118409283bf1f6217b448843bf824a13fc2768349069a0d3c2fc8447016611ec0a188dd12620efc9114319803a04941a4834d069e1eac18c890f088a111c2ec80b310be0ef448f8143079217b449384a50612491c48e93211132461c5d4906f0476220a1e4c01d0f560c6448783bd123e050c1a781250692111c42f80b3088a13fc27685f325523ec448e80f3091a0efc1da8d5c877f0d241a5932c877b0d3c0928349088a13fc276865f0cb217ca18cc01d0f56049427f84ed069a0d3c20685b1123e199c07c865f0cb20504492847b124e17c448e8303095217749809246849f031c0928349069e06567e98d75082a3d9200ec01d077a0f24092865f032a236c97384f5123e1df448e890f090e49340c688830fc613b400a885f1fe60a7c12782bd01f239e42a982331245093e0928349069e3c142088efc832b049432f83c90efa043c0ca846f024a13b41a48015069e1184494886511c20fc497387e91fe6093c15c80631b0202d41548ef91e09093e3f48125003a13d41a7818d049e38ac73881971a49093e1a4834f084238a473281971a050656092865f0efa0d241a792cf032a11847e9892907e235c42128f64832b04941e4810f09fe009c00e84ed09ea0054127888111ae4b9c0c687df032a0c5c18f88970496216c7f9880b0476056425841958792235c28183c911da04943be89110cbe244c29b848b11ae4b9c3ef810f049e13b448b8319077e15fc73d82bd209638f40ca8f06877b0f241de85ab0ca211c423a849189ca244a23ac65109fe13b41a4834f08c63f9449b86590be111c61e48651024a1df427f84ed069e17dc2388463126e24bc32c893f26221242238c10f08df048c12743c9824a0d241a7846e877b13fc2768349069e192c487891f0cb2198c49385f10b010a5e2078d70824b0a5c25c9253024a19749544297a4a612e409292a908ea11c447183bd079208cc11587d7105a0afc32482970cd6135a1e4c34b069a0f441eb83c911a511c625c88e1024b12e49298475090a12ec23889350c1a136c49b84630bfa244c96c83d111ee4b6c29f858b2306049443288850f620a843b589390cb612cc07c8b3f1251136e97385a30fd111c625d84b924a611d424284ed002a118423284db122e24ec97388691fe61fb496c924d07a2222447d8661053e03e46ac8765215611c425e893c89b7494c23a846509b623f497387db0b47198431544db89b612ec2d192e70cc203e491e82330f1601fc3e045a3a4a611d42328651024a1ee226dc3d924a611d423284bb090a043c0a1925b07321cb439892d925b6408c3a880950a7e136c2dc857f0b46162c49f91830cb603b444580f9053a1d922d1c01d09ea4b9c9268661031a03e43e9821921ba08cc0e887ce89b7072c00e84f50b4e16a426d883525ce493492244d786960d3c77f84511e0112ee1a4834b07d20e2a25cc6630976494c23a865f09ca16ac25c840d0d2e121447188e90bc615fc2d184d68d2f197c272925308ea237425685ab91ce118c46b45a382824b0225dc4e511a111d623a80f90cb6249c2d584bb123e168c3d5834d069e072c48188ef09820f4c99092fe8b5712ec23a80f90cc24aa22d1c4bb08ea03e448f85a30cc204922d1c6610c9512ee26b8475890a217c25d891f0b46192c49281250d2e1eaa092c4ff09da049425e84748b4716ac46d44bb90be197c32c8925090a1a5c3d584bb0b451a5e155834d069e4a5407580f309062472335c853053a21ea328c46108ca2462325c90f08ce2492324c34b069a0f061e083ec8c5708cc07c4621857e03a2309c30307790cb61968333016a2102306c5a70b52241c75488408bc7235c25d87a08b63119c49288db077a16ae96d85530ab2248c11987e28b47243c49384ff09da0d241a789250be2119c48f86630b03248c18c88ef0af715fc7b345379272118448d450386920d2c2a9838e877f03e40a288d7122e04ac1ec872b0e0e1c8428181cb120242dc1df4503872a072c480447186920d3c3d8846108ca1ea43dc87a109f61ef425985ed0f5a112c059879508e2) (ReplayFast.packedGroup 6 0x8c26bc223111913260a9814f0382107c01181c903ea369224dc15502a60b6407f81c108d30794971441f88d207040f2817302aa054c180830b083e126c3ce44698382008c0b98223119907060b9815502a6135c0e0881f099211a418182d901fe1e32264c4c9038213ec15f850109de1fdc2f984db09d913ee93484c88383135c264814f02a207040dd44f58046053c0a8815309fd070628084ef038221cc03f87bb05f6136c27682bf0be513b6011815102a613b20e0c07f0381136e2728023029e05440a9850283830a6c0a784fb09ea05040e084db10c2093c42681c710a9136e272814f02a60824011815109b6140e12e84ff9b4a08346ca44dba00a1b7c39e85772596136c31844f589f60afc3c980230a0213bc0a881530be613d43db44fb85fa0c0c3c944db82aa054c31382db1125135e26481730ffa135c26d82bf09f5136e0a9814f0412136c27dc173109e2334011850109de05440a988c90be613d62ef84ed9cc2083474c44e5804605540a881531cfe083472644db89de13f40de85550b35135e0b987fd02e6233403f879d0612213a264c1730992135c466888d09b60bc442744db82e61f440a7815109b636540d28cb689b7008c0a78153041a064c6d244d78046089c26487f30f7e1f340a7807f0fb21e240a081c688d311a43fe44d3875e341a25cc023044e01fc3c444a9a3a2008a0b9c15502a60b6c21084d3004612e435787bf02e605540a887fb09521fdc11d8e4c8973199421084b10971134e25d86af0cca108401187eb0442205a264c15502a60b6a25dc225004512e60118887044a1fe2258c15502a245c2011d103004512a625487f7109a0bd443944a989520bc418387fa8953207c17688a4892305540a8907688eb053c0a88cc085030b2413f82810e7111ce17287f688e30b84190444988161122237d2df126511a617587fa88a7114c3c682e90ff5114e17382ff0f31107e3fe88cd05ea2232207c81711860b9c44f43138c4e12541ca90c480c71c6c26440238046018c3fa8313108608c441343138626107c01188270cc620fc207846f1ab1103e03192e30cc620fc417802109fa1284244884b107a01841d084b6862720bc331883f07a601844194111a4de37aa031c023104e053c03f878f0282018c088884b0606070441e882f049e071c41241118222018c20a41c1829e054c10485770eed018e417840f00fe1e3c011882700c6212c0e08825104203c4189929480c701fc316884b0f1e008c410832500c6093c41e440f80fe1e3c08884a30cc620fa166c3d91ab104567a38de704ba3af2088c11100fe1e3a088c111038220940788023104e050441082fb06260ce43718695022a045a0e0c15502a60c5416d4115859a20fc32c81118382008c413884b00fe1e3c0a08303104211a437186dd0d2a1b44031883d049e209419290ed022202cc12f840e80c7008c413814108d21b7c39e86e30db61a5437086c906260c0c0a880f3093218942299057022a11cc423825f07de018c8298823156e20e2088c023104e0c0c0a080f1022111be41083138046209c0a882ab053a211c03188228383210c0e0850109de17cc189865f107d114e24c84d28627008c413884b10420bf42ec814508a61e3c18988250c4e11a436f873d0c66128441744698046209c17e815502a20ce414d829d20ee208a189c15502a60c4c24d44538046209c425882105fa12945d8882e8383008c4138843083e01fc3c7814108a60c544128659107e20ac23488210bb2053c0a8846f108e0afc2ac81c088df008c413815502a20aac19c86e10d821d9c8dd88390c6e424441180b3236911a67ff87c288a7054c0a786390411107e011882702aa054c17182db104a0b944104415829e054c0e7402382aa054401191711045008e330841f082a008c412850102aa053c0a9884708a6208411d804b05423acc7578e7d1b76212c323831b1d6207bc3fa445385360aec41084530cca210a229c023104a211c025884b04761f0c20f841502aa16b42a085310d7e3afc0ac831b0fe9107e011882510420bc420f4421829e054c32d866508d2082220ac415083f196c42542cd894620ba142c2cd0509105633088470bbe2082011c15502a6008c16d440f82aa053c6328dec804705540a98023061a4b8a127c10b049d0fc627785010bf10f2615e85f4877f005403b90cc877b005404b808721850ed612082e0873331dc62e83d70ac90d3e28d92ea846b07ac11a434da0f629f21a5cc53138212646254349806619cc1ac4331883e1d847f28452865b337467385cd1a4d0c6621384131ec90aa62118421081e3da214fc2f716e109e65b18eef178d093e0aa815305c1072e28e859a824b05e495840b58c0202d207cc6f3059503862ff82a50c21032e8dc8f271e260eac7a240b587e2032a041c3d306d1009e0a282ab23c9008e187849a803b0bf41558726802b020c9298023016a197c00a865d12690056092834d069e11ec0118125016a197c00a83c91272183400e87b110ca0c241a78349088a176419683190996172c49480f30c4a18cc3bd87750db60cc434d40158046049405a865f122600743d88027002a3ec44948493049d02d60118319016a118c0708865077a216a070c319016a118c01180e1063202d42fe8023003a049427f84ed06920d3c22283bd0bb2))) (q (q (ReplayFast.packedGroup 6 0x41c09f46db8a2a0572156c2ad144603b41528a248ca3194454046d382820ba4993908281f701ec03b849b011204fc07d8179043d020e52d8a591422298c520808314c11b461dd80470e220f6a360c05503f600e40358153010202541f084db2115122e4f2848a8d7f13cc275855e8d772de42328b768d6703cc62146a988ce118c5cd469b973211945cb469989d6157234bcb7716f21a4e23280ec8ce71a0405a466b89e617da0cbc5b30469017e0168dd50dd200b4022819700bd194e291904a8ca32a1c54740b9a34602e2325c539070119262288647226a4452323c451200d18ce2328c488c6317247fd45e38bc6271a0b0c1610a36410491a462b828a11942fe82aa8c4b2f944d3448b891a274c24589cc891b12342528c72804f009c5664487890e127c62f4487939a121c4e4462389f213ac2cf46138c0a459a306c5270b3d17e67f180968be3119c83945e3a57626922eecb7d07a61c8439592488ba312846ac45cf987a2e322b2c5230ac900262e485110c5e15ac2f4875d1fe21aec00445cd8a5e439a2e5c439211d103e3328657081d126624c85a288b30ff422c45b98936038a2d8c0531dd110062f58401088901d603a857303bd097e6f6825f1b7916ae1ec87648b4f0b8409f82172135169603b807b0935168e079901b192a40122c5c1a70a1e00b42c0c04720be456a2b2c1b9207114de21d91228203040425a8129087228f2282c4f709de1582281c4f70a7614e402b802889ff17041e144fba356269227ac069250113b6691932089cb174421b9062816b00ac02f406380c602d2155c2ab0da6443200ac0151795042600a810889b7005481340fb802a03ea07ec01501f903be00a80ee89af005486744d5802a46ba264c01510e1131e00a90f68977005486644b9802a41f225bc015202112c600a90c2895f005431140d5802a035224dc0151769124600a85a4805300540144473802a1412234c3030ef24012142c6e10dba1b2436882848043053c0a88021198110ae47288df08ca23621a0c5130681108e69e842b1b710a0627582808633108c18c445b882e12ba229c49509a9108619a845a822f045c8a9441f85c6373a20ac3e92625103e8e78012876b040c1da415f806a057a1b4c51b0b9d0cce15a80e4859f0054105802321110b1e41c883a85270a84349428189e6490a13fc15524d908560d5925c842312845d841cf82963f420e4c4a7164107060d5914882e70b94777413783ae40ba095c501004a418c19888d480431404277861b0be5004e0958021002601fc09b8816804300840a9802302e607240a78da5002601fc27784fd0b3e4a0a0b9c02302aa054c16d8173113e0704115888c82e705540a982db0026008c03f866509ae1fea010c15502a605cc16d80210cb208540e782e70422018413e41cf838205cc0108659039e22f4455806107a622ba13ec89b112a0f4c4494215842a20140b980210cb2085440883d907a6205c0308808826f05cc011822b0cb61ff2010c21502aa054c0b982db00421fec32d827c804312ec10a815502a605cc16d81370042196c2074021802605540a9817305b6008c01084fd0cc6018433283a1096e135c01182e7115622f44578369117104de10a801302aa054c0b982db0046008427e87fb102e198c030881110120e8440284b706d204da13ec4730ff9085603f80128427241447a83d711d5084644f889307b2226a107c86710c60f6442a41cf918622ac1ec88bc826f083c407412b8cae05ca009c1730cb2004a08bc2930045004e09b8421002605540a982db022e1e7413e888c822f004c0aa815305b6045c3cc82e50f25045e0aa815305b6004c17482fb1099004e09b815302e6053c13f80130842073c43b80230456221a009c13702aa054c16d8013083e1084446401382aa05441098e4d00260b1c09b8211029e054c10a8209059e05cc2cb842105021e7416488c3022e40940954281884222aa10ac15502a2084c726823b026e008c115820f10cd084e009813704220b3c2728023042608542638333058e0a02167c145028610843ce4211826e008c21088bd041e084213fc27f056e1242164c79d094622aa13fc4b1026e09fc25881370046083c149c227004608a4461427f8046082c8a9820f882a05ca09bc013026e07a40f384f4826f008c009820f02aa054c0b982db029e05443fd8811098e196c3fe91d108a6139416481bb056e0afc3fc87f70ca6206a009c1730cb604dc01191d1026e05cc011820b029e054c104859700261f447ff88c2802705cc0a781530412165c09b849b04fe004c17484b884ff04dc011820b183104de23481730046053c0a98137102222f41048597042308ac4994137893605cc0a78153026e08242cb82110f3a230c45580f10286128c095872d2046045c13ec2ef109d0846011801305d208ac3d9401382e6008c2778153002608ac3d988f901e20b3c251892b1d26429c32284b31d3224541b384271d1104de234849b098e05540a982db00460ccc0a887fd0f1a114c0a280f11c8e39fc108827f026e1b8c19c829b04fa12443fc427f82aa0544064827f0ff20adc149449b88d205540a982db0ff605540a982db111a107e0aa815302e60b6c011814f0412165c115889e8383196c0b9c023038205cc0e4841f03ca054c36684c91d2d05ce24d81c102e6) (ReplayFast.packedGroup 6 0xe5c86f83470cca1abc1d8d21514c90d1e0f981f5072e3d241a38cf9047a00b428790df18f648fc2d683e5037e35149198f1a872f079489e81e703e62cdc74a823d22fa0d1c663850f034e489463d923f0b5a0f940df8d4524663a2a1a3c23d03ea079c0f981e5072e199432d8347166e31fc7988f4909e2069c2878cf9009e00b42c08f1a872f08f41cb8b370b8631ea1cbc23d035a48fc0df8543076108f611e86af035a08f41cb81e50a8a31fc27884e90c3a19942ae4545835a08f41cb81f503ce07cc0f28e970cca196c36c861d1e710e5e11e86af072e08f40fa81e703e6051c0d681e50a8a3a5c67c8f4921be01d463f806b005a143c793856709e213a427c81dd068a196c04a8661051e397c29a804525d6017433b86810be619d43a38f4d0bb6151a147c28f03162d0c606454583ca138e1f4865b0b410e5e11e81f503e606b41cb82b3037e44c41d88b3719f23cc47a4858b1e350ec60f381f320623a54663858b1d150e5e11e81f503e6079493283c30cca196c840813f010e0e5c59b916f19f23cc47a490df1cbe00b42878535008a417c2a2439783ea079c0f9834783ca168474b423d83ea079c0f981ad03ca08f41588191068e06dc2a885570ab20e241c38397166e31fc67c8f131e7e13e4736851b228a103421385f71e990e5e74b8cc71c8e3a247488623008a146c8a2840d084e17dc74c4347847a0ac40c883d103ea07cc0a381ad053607940df83e7076201d459b8c7f1e4e33e47a48567068a00b428783571e36011c29981c1241a017433b86810cda19d43a387190a8e45642ed8231044a2c7c58c871d072e0d1a1d8c3e7056206440f381f31d2a331c287802d06ae3a2c0238533241a017434087470a8e45641188225163e119474843578a860ac61f48a0e847b07d40f981ad03ca08f41d88191036e155c1ab8075166e3c9c67c8f311cbe00b4022805d0cee1a0433686f100923c6c1c282b11e250d5e0fa81e703e6079474b9031198e391c016804500ba19dc340866d0de20d5c7449015070a3a340248e8a86af0d5c1d290151d190ec611e81f503e60794507855316460ec403a8b371e4e0f2c67c8f3121be1e4433183bb24823c6c1e983851e26146c7d943b18a92154c0fa81e703e63a5c8188cc7005a069484e8e47008a017433b866d069e3a241c2910f1d16452c0248e8c869f0694016804500ba1a04378851b069e193c1ab840d0bc20ec474c911d1d2508f60fa81e703e606b40f285bb037e0f0c11e8e9719f23cc47a4806b0b16077478d82dd09b30a2c898423d837e06440f381f3035a2cdc8188e95198e143c016858b1d1644c413d828b1cfe1dac26c8feb21f21a74271800704791dae12e825b1d3235447ef83928ec70d441c945bb83ce07cc50785ad0b862cdc8188e95198e069c287802d0b163a2c61e8e47008a14d47f742b1874a0d5a0d6c1e5035a1dac2dd80750f1e1d8c6ef8c9f166e37ac3c582b103761e4c7f18ddb075a1e5c1e58d4523de37723cbc33d0f1e31ea3c9c2b1037607942dd8763035a01d46ef833d0f1e37849928d450f2637723cacbe904462c9a3b1c33d0f1e07942dd8075035a1dac3b181f5166e33e4793878b247e06ec3ca8fe31e26146c63d83cb1a8a3c6c023913f228a06a41d5840d1ada47747a2479583ca01d459b8f271e624c946a28f1b0f270eec594822317d51e469798a4c84d709ac6f6477d98fe01ac278877d03b916ee3c881ad1b4a07ac2dd8dea81f3377488780f92296377a07cc3a50a1a456c1dd80f90e7d1e460d681e703ea3a5c2ddc78b0f1e0cf42dd8c7a8f1f1e2c3c782b08f1707141584779965e088c5fb46cf874a29e2158c33d141e19740d6876b0ef106b619e81ad05621e2c0e2855918f50ac60d681e903e60ac40fb8db70d9e16ec28e81e50f1e1c3c2ad478f8a9a1dd60dd80e70272460c6ab46cf838a06b60d6833d0d9d06b60f981e905621d8c64c81ad0ee91e2e2aa81c48ef707942d042b1966e07dc3b181f30ef60ac419e87790d9f197450742b183ca01ac0ee8c7f09e21d8c0f981f70ef60cdc0dd8cad0f16003c01b818f1a9a09ec13182b10d9e1e3633f80008f1707943be808700a21e1e5a180808efb004c014818f0206090416e477b835a32b23bcc7750ec71d8c0f981e903ee368c59b8dd68eeb0cf4156877520b91dde05280288eeb0cf40f28a0f0eea427427384f10a760b123bac33d2512283a3b5c763034606b464f47639ba2079c0fa8e81166e3bd23b0ca9915691d768f88aa3154e0a940764759a1e21cf23a9c713231100c628c803122f11a8635086da8ea308b41108b1a8b8f387c7d6825d1dad16362e381ce8ad715ac2c647499a9209cc12d8ee08e7b2b9456f846515c11ce608180288e6b06b47d94731a2fa470c2e1472f81a204fa395c2b3067a1c960dd91bf20951c6e044813e84bf320412f8d42873b0e7499183ce8a8b14fc7ed85448e1b0794386931b1bd51c3678d870d1e911c4678d919d19f11c3601d852b03ca1c3467c8367005a483421b84511e6d1c360c881a7207e37aa346c51b0d191c2e6aa84291e7d1c267a692b9085e3552383c1b123b1183e8e2811d027d0a9e1538541156e1d2430747018e021c1c6c2842d1ae11c1e20b84191aed1c069708d8c8de7479c635921a8ddb11fc1cf46dd81ba487c8648029098e)) (q (ReplayFast.packedGroup 6 0x13e40248389070e02546fe8e371c1a052c01791e900ba19dc340866d0de2401c3238c47089e38bc72280ab0866418a024ccad1b3e01140098e2524ca0f0c16e800d1bfa00ec1c28e0d2562012401486fb014a1a0405a8d4c82eb0404001823d03ca37ac0f58da500ea377c0ba83891bb60eb40a54175847a04046f581eb1b4a079403a8ddf1bc20ea40a54101847a283c00181ad036e06440f28b37020207a464c8d91008a05d41c485a1069e36c480a814b005e36ac1d5805d1b661a0432286f1188e36e20bac23d141e000c59b810103d207941e1903102ea369c1c2854f202a0f1c2d0814b0cb236ac16f83a717f636cc11884bd12d105d659b81e5202a36ac1d2814b9c1e08c41128b18820308f40018b3703ca15640d681b70322327c6ca8da5008a08340808389070e0d3c6ee802f233504066f081011bb60e1480a8ddd078e193c6f285a10cb21ab459e846516710406022802f00ba19dc34086a70de205d426f8755074a40546ef400d805e0e9402e913f0d02145c3788e4506aa10348904003847a06b40f2800d000604040f481f71b6e32b47208c7f00d607740d884f10296199413d83b0829731ec32b93068203000c11e800d035a07946f48c9f1bd616cc0d881eb1b4a01d463f8ddf09d204043328fdd1bb60eb401791cd24621c1c5328ddd0b163652080c23d001a07946f581eb1b4a31fc27480751bbe37a464f80031fba376c1d6802f239a48c43838c7b1bba36548ea8d44800708f400681ad03ca000c0a581e903ee36dc6568e4118fe01ac0ee84f102fa199c332809507c2196c13d81e9047a07dc6db81e518fe13a427880751c3206c403581dd035a0a3c6cf8101044a44e450a8a131442286c6fe83950616128401d83671432250c25a8e3c820306c40fb8a7b14e62a541a38395061637f45458955007604041b3417d847a00340f2814b03d207dc6db8c7f09e201ac0ee8003035a0ac40df83e9012a09340be828b068a12dc6e68231044a353412b8b04868b02540fb81e91b6e05f41458fab096e373412b8d4c829708f400681ad03ca37a464f8deb0b6606c40f58da518fe01ac0ee84f10296199432d91db04f706fc159824d831e355c07f8c0c829708f400681e51bd607ac6d28c7f09d201d46ef8de90b66327c00182b1037e0fa42118e0f1bba0eb41d792311bb6379c01590a51a85000e11e800d035a07942e183c3000607a40fb8db7195a3904712807518fe01ac0ee81b1264a13c416e814b037e283c3338a6a82970a2c6ab4003878608f40068e230b8606b40f28de9193e37ac6f08003036207ac6d2807500d607746ef82dd075213640df8a728007003411e81e51bd2327c6f58de11bba07ac9188da50006176a07cc1e903ee36da006c1e5227a08f459b800d22fa0d3c07c81e91b6a326428681b1005e31ec91f85ad037e052c1f28d45246636a20a5c23d03d232640d890310b02052c6d440f9847a2cdc006917d069e37a464f8da50a1a06c40178d9d18f636542d680f907ca35149198ddc81f308f464f8b37001a45f41a78de91b4a36746ca81b1206203e40a5c53d009d01960248daa801b2cdc11e81ad03ca09ec04a84e307d20ac43118191037e00340f48db519320d5c6d480650076153c6d8840d231e052c6d7813308a21bdc90687170056445469e824d1b41052e2e584371a7a4bec6dc4065835a09ec0f284e3056206fc1ab838e801b09ec0f284e3056206fc0c883e122960fa43118095166e08f40d68de9193e36946ef814b068a01942118ddd001a376c01d854f1bca10348c783f31bc604cc22886f7241a1c5c01591151a8636f4126c0a1051609321f9c5cb086e350c97d8dec801b011c286802f241a451402e844f081a19dc006809907e6418c6f144238562150c0d6427b83ca44f459b823d035a079433a81e91b6a1b642db81bf0726149c32e82c50ade163c1e583912262422c13d828b1b623fe48718da10b96108a2dbc6d9166e08f433a81e91b6a32640d890310b6e0f0c0f2871d213a36441a38da70a4e0b142c782df14ae0bd41808a3e8e3b139c27882c48db32cdc818823d0cea07a46da85b7078607942d082df0ec6369c293859f0cb215bc9928bfb04460b9c58a4675847a06b40f28de90cea1b640df87631bb6149c32e82c50ade163c1e583912262422c13d828b1bca3fe48718dbd0b9648bc6f646d98cea08f46f48c9f03622cdc6d2903103ca1b646ed8527058a13c42b78663213a0f2c9208d950b7608341e98a128db306c459b8da51b3a03e461e8d948ceb2cdc818823d1bd216dc0f285a11c1e1d8c6ed85270b3e19642b7932517f6088c59d83d316810f7e59b823d141e0f7c8a585bb0c9e07a46d483bb1b55193e6ef83bb1bb9176e03a8dde8b771d443c8458b856644c21a7cddb03d2369a1a3c0450a6a06c4017850d1fdd08f60d681e503e6079c0fa823d068e0d3c74b807518fe3c9c27884e909f218748d485611cbe064467c80450b163f8c789851b21f2451489f840d075644847a291dd2571162e0f981f51e6233e4022802d03ce3a5c0f28c7f09e201d4793805d0cee19b4024804f1e350d3e1a3823d035a079428e834f0cca151632d86d9072f18742ad434f868e08f40f381f3035a2cdc8be8e89072e06dc6638e4718f616f42aa9031069e1de21cbc23d247d0d1e11e81f503e6) (ReplayFast.packedGroup 6 0xfa40d640b594aa11945274099801a03e40884007800e42140014007801a000c0f28089000e026405a8c9f1bd607ac6d2809702fa3f8c1c181a91bd237740159230816b000c044800d03ca07a40fb8db7195a025c0be8fe3070606a47208e0d1c6e00ac0d8920d089e11448308e2f1c8a02ac2724099a1ea1832003c003011200340f280b5000e327c6f58ddb03d6144c6d281ad07c205f43388ddf075a052439a86f11ba21a0404c92c71bd102660d88000800f02d40018089001a082c0f281e903ee36dc6568dfd005e02640d6817d0352001c1c38e371c1a011c02d86810de2311c8e58e450a0e185c83881b701d1001e0fb8dfd1f9a390400381b105fe08dc35c8e370dde472a003cdfd1f9a39040d880068133003405a81f71bfa32b401781e91b6e01ac001808900260794117827b021e01ec04b83e10ce208f40d4824d070e38dc7068175085247a48a181210cfa3f647fa8029013202da13dc22f001a02d40fb8dfd195a00bc0f48db700d6000c0f28081003e00dc0d4901f07c219c412683871c6e38340ba8429008e47a48a191450cee137c28b866d06de391422784511c5e10cc8ab424d845e37f47e68e370176472a05ac0030112087437a8067002602d40f9c08900f6013a05ac0b507c2000c0f290f50b3e14740338081006e0e3c848908a816b000c0f290f50169001e71b842923960d2437880070ce506a60068d4d03ee350a0bac6e701771ba400040b5a46e167a028c051046226941828b6080a3270c17f8bf4809314742b88048801b000c8428003011202d40fa81f303ce003474b80510bf23c4a028c0890a3633e486f901f049a09ec78d8047228a103405d8037096e014430740bb8a3635b40ba81a9017509ee29d8089082a015425b81750c2e43fa126c51b070e3cfc78d8047228a109c21484111e9a35b479b86170a6d02ee30b851f23523bd205ac003210a07d40f981e7001a3a5c00182171e92143c0d3806b0026079405a8f130076025c040810f049a3f7443790fd09d210348d880ff1fb212dc0148d6d2572026405d424d9e92143c1c18f3f1e361c4438686811e9a1d1c30940b5842e3d240d380b482fb00dc11e40b580d602d403d817d047b12dc27a8fd882fb35b40ba870b04ce096c77a8ec10516174c123824901522d0a05ac081003e00dc6b68175016a1c2a0bac7091ad902d6133825b1dea469c760400d835a16fc006405d9dee09cc6b040319e1202d2006c00d0ae2000c0f2808902fa087c018851d009301742ce403182fa45f400686f5000602242b881f303ca16842cf80650cb6139c292817502f2071425b804919d63c546b280310f1a1a8a024c1e50c4607cc32c8048835b407c001405d8a7601720bec0030112087c006857103ca2cb40068003011215c40f981e50dea05f40c8925702f207142d0859f096e188c28385250a4e01246758f151aca00c413986a321f21a2c003875f1e1901260c8804905ae04fc054916480930b745dd8c81021635542068409097e01245e8417d801a1bd400180890ae207cc0f2901f09c6167c03284e70a4a05d60ba8139192e0a4416e417580d607945a1813f01020b5c01b8c81144a08c451840b59e5a0eac78f4065834e069467b405d8caa156a027c49b168501262178700801b42b4001c0b50cca02d40248003047a06b40f2804f00ba07a40fb8db700ea31fc70c861d00ca13c42748561195a46a46cf8045032213e42e08cad001a3892032d1c31bf9017611e804f0092000c0d681e51bd607ac6d2807518fe377c27884e90c3a15848d481911b2a327c022929b2386376a027c0b50092000c11e81ad03ca16f459b917d20620d3c0ba81e907863264017923f032206dc2a58d91008a017433b866d05be2b1c03b8061009e45cc0328da882eb08f4024917d166e0d3c00180b50b7a06b46d28c9f005e48fc0c881b70a963654022820d00ba19dc3538c93009e377205ac049000606b40f28175016a14742a241758092000c11e81ad03ca05f40f481f702ea36da0bec23d0092000c0d681e51bd607ac6d2817598fe040627884e9072d02d663d8049800608f40d681e5016a19942ab855307d20f0c080817503d207dc6568db71c4a01d463f806b03ba38641e584f905ba16ec1dd8e0d09b2367c0ce804882eb02d433280030aae0fa40f281010cae295c1e1823d035a327c6f58de103d6161c6d2807500d607741e582dd0b76193c1c284d91bb636540228340820302d41f480030aae199411e8b37206204040ba83cb0b7605f40f48c991b2236ac0ce83bb1b520e141a783a51496088c509417d816a1994001855707d204040ba83cb0b762cdc818823d193e36946ca819d041a284c6ef83a51bb60e143274175a3fe452a080c0b507d22cdc81880030aae199485d8c3d009a0f7a05ac003047a06b40f280b50cb61874080817503d207dc6568db700ea31fc03581dd1c3213e42d78191036e367c02490e3008a0e247228dfd1c6e145c213914482eb08f408081ad000602d430e81e5193e37ac0f58da500ea31fc03581dd1bbe13e42d78191036e0acc6ca804502ea0e2494d8dda82eb327c1e18de105ba16d41d485fb2532350c6ed802b070a1b446ee4101816a196c3bd40b5800608f40d681e5141e06440db8559020205d40f481f7195a36dc6cf807518fe01ac0ee80451c32))))) (q (q (q (ReplayFast.packedGroup 6 0xc840a58c0d003e063c27884f322ca190c31e82e1020e042c8de91ff21e20e8401b803b081647a40da81f504e606b211bc641000508b60038a0f037e054400181e50656085e03b8123095d079e0f28007141e000c0358c7f03ba13c427482d5209606fc0e282b71aad03f604a813e80673eac118803281bb0f9c26e4007a15a037410580230006079400386290666034484b80fd046d043e04784b901c5001e06e865b021e001c0f280dd0cc2407c1e89043000601ac0fb86650676199c0d78a6514d2299c513894d1fd2298a087c00703ca022410f8a37000601ac0fb808100760e3a06ec10f0cae000c0f281e701ba034438d40dd83ca000c08780dd0cae079c03586570cc619742e183d1000e000c1718089210a0fa40fb81711fda0abc10b822d17de2fcc5d98bf7134a2fe42fe84a5050d085e52f8a4914d2483c53141d994924384531410f83ca0224001806b03ee42140ec810f0e5d07de1058023023e01ec0ba41d9800e28dc0f2806b010200ec1c79210831b28dc1c740dd800619040f2911b03ca000c06e800706460cac0ec914f0416008c0449085027e3f640c6807b01a907ae60e8c07181e3e4460b40fb9a921d249008e38800f001c33280070cae03ea024c4a10bb900f62459012800f42b40f2800703d600f4001830f009100f60fb81c303ee03a40f2800703d6085c001803d047b014411bc65b065107de15d81ea83e703c485341eb800e000c0f2808901f607ac190803900a107ae18b80498092412a07dc1e50416008c00180fb065507a6055906283cf0b5408f832680a3082c01181d905aa01420dacd5324ed001e003817785760712024c4e92361001e105802303ca019c003803b0091001e001820b0046079400380fb0cb20caa003c003215a06fc0bc81c501120644105802303ca025c07d817706560c8416882d51fda06d400390b107da0ee431e811b1a8e352c0edc001008e465439441b5871e47fc84541ad9f7a3dec7d18eeb08b63f2a027c20b0046085c0ec804e8353374c0f38e8282fb37640f38e8682ef082c01180df01fa04fc087c2d50641037616a8071231902de16a813e800f28145bd4003800e000c0f2904280670894582400d97660a845fb400780660794001816f09d205dc63f8523224e4c6c0c88007067a31ec2d691d50cae1e5469191bf260e00346a2810f016e037408e8f1a80670794001816f09d205dc63f8523224e4c6c0d9803282ef0794001816f00ce13a401c8013210a42b40bc91b10052040c0bac49b0e35044608881751e96182479e41758c0e182c7a04149844625e2090c4911ea50476017850d2465001e00181e5000e410a04cca47143a255454686d71529001e04c8007000607948df816e82233bdc77986051de102660f28003263606e4003816f224e13a404c908518fd03e60dc83928133001c019c0f90066037405b8099021f3a540f58f4881f307a40fb8e491d56334404c8e9e81bb33e40f58cc6816f3a240f58f12813344e411283468067391c0f58e5e802301ac16e81dc801b07ac74483ad1d19001e00181e50132000c0f2904303ca004c008800707c2000c01c809500664c6c006403380da0e8404084f1205200aa006c00707d2004400181b3067a052c04a803907c200340f280330196494409f80b701ba02ee845838e816f0044898838e80633c240188f0a801b000c0f2800d013306d40b4400d800607948218007012a00441f4800303660cf4019800d00ee026408e906a8133000c01c801300a3126c09f400d800600e40f28c0d01021df40348e85066e003411282df00a1003600689b080a32c4417989728067449c001402b827e03546ab401183ca000c003931b215a1b041c7400d85e60b7c5e740078006079498d83928007000c044821f0066079400181ad01120264008817d03520f943388415001a001c64f8deb1bba377c0158047246237a47f18ddb075a0d02003c03303ca000c0d68089013200440be81a9082a16b4003800d03ee32b4706802b0b8239040d892330a0e3f747e64011835a000c04480330132001c00680111fc602dc908819102f206dc25b81a900a2374464f8deb1bb600ac28980010e6a1a041d683b30de2377c6f383590ae6179c20e8de280a3001c0088051016f0cf40db86610ac50146019800d03ee004400180890132001c9088179036e12dc6eb81a9066e098c5b04011835a000c0448033013201ac003800d002607940088c9f1bd637a40d885b314ca05e425b81a9005648c46ee83f92162377c26d8081185600ec1d68dda802300cc04c8003035a02240358007001a07940fb8cad1c8206c402886670cb619841f6817d035202ec0bd8177016e004401d807b1f9a37f408881db01f20f3c7069019008e1614957914481f301ac044817d02220fe408780f882230784883824521c634fa07cc1db01f20b5c2ea86fd09063914260844d1881043e27484eb2362092407ccdcd05ba095c0858b73098247a205dca27060e29a2028c0030066026400381e5242202dc03d8050816f01ac009804981f60202019c003210a001c00181e5035a00cc2de8049215900ce01985bf035900ce003917d001a000c0f2808921ea42b40be80b70b3e350c64f8ddb1bd2149401981b11bda10bc05d91c8816f000c0f280670b42004c856865b0dea07cc0288007800e) (q (ReplayFast.packedGroup 6 0x31bc6308493139d0c9e4ea8486862f12ac4a94307984a30b42328c2883f3480c52541ef860e07e418381ef1d2907b60f68cac862300dc8e2405380a6034c1c041ed83da3342187c30f193207c464f430f83de07e466342cb87520b2a183c6c71b6908f611e80ee83db07b467c42cb87760f6c37f82ca85ab40240fa42d18e364272159cd971b86380c7138e1d082619220b5c4e702d50ac672f8cf903423d22157c6371a8a2e320e0cd2d1f8638dc0e08f88855b06248bd8186823f01dc03d811f0359077e1578a4914b229a42e88a62824301ac0a9809507d20f9420a812103be003c278837c824301ac88981210f0d0a3e17c8305060e26d2024cbeb17f22fcc5f48bc500922fc213dc48b069509ce4c184a316f1091e3a28000844314a40b741a9984a30bc5b98be9185a18ac61440b7827a1d0c10f400785a2091c27c91b0800702dc003833b000500ce0d2819d1b35001e05b81e5000e00cc001828f141e18742d79147215a46c429d874305aa0b442d34177a4ca038a06bd1c701ae117a05bc033000e000c0f282210cca19842d78177011242b410f806703c214ec34280b682ef001c01982210cca19842d781e50cb606a4333800318fe09cc1e8827b02ed09ce04b83c3010e2d3c85d803702464174194827f05c10886019800703ca0884139853b0d0a039a139c4a9240e2a6c0ba823d806e03a2110c03303ca12a4507822107d208be04b8087010a2d3c25d84b922c10886019923e842f131c04b4033842e00cc003800303ca00dc0918653057606ec29d8775011208f4856421784e600ca0a5c3f50542052628b851b234a39120a1c52321cd00ce00181e5055a00cc06f8037024607d2019c28f055a001c0db82bf210a00cc60f829b042e038c848926507a231ec1f3814b0442050c0a48077095d050e003853f02861d948c2822e855b001c00180e90ca606ec1568179011212dc85642ad8006001c32981bb0a761dd2150cd4707ea47d408d42918a76355a147c1e50006001c2e092650cae464c071428d81fa0a1e01b84f4846f0eac7cd422f9822089458e42178046089410b4221a40a08c41128b1e842f008c11188c283eb420404041a98046089411087ea82fb0da41fa40998b620e02015cbf916c2177c5fb4007813200ac2e181f5000601dc03d811f01fa001c0a7849a800f02643328007013207d4015807700f6000c08f85c301fa4a240df8151093500ae04c81f50006079403b807b023e00ac0be83e901fa085c32d86cd093505f604c8665013207d4030800303ca047c9328d7d012e00ac331807b000e2cdc89384a90b76490438e84c70316330432b8007000607941918a570cba0b841da8b2305824b4c15681a902fa0f4c2ef8a288057000c0fa811f00f6001c59b912700ee02640f281bf038a05447ec8029045e02540158641229d08be003800303ca1c746ab82b3046e0ed41914217800e48fa0fac1e5000602643328657065505de0fa822f044205dc5a08b4912f22d1c5928b0a82ef29cc1108b3481ff139c6ab4099813203fc003800303ca05dc0a780392086412c159872b09d2196c63f821704f7048c26a4217a3f20204194908103bb0944170417781fe0264003800302ee09ec10b807700f6047c06a80fd03ba488210bc0ff013205dc0038217244109ee0118475044a1faa10bc1dd07ce0f4407f809902ee1984003827b035e196c0fac21703e909ee07f82b50131077607f809900060774091833283bb499484081e5010200ec1c941778566071204cc09901fe001c00181dd19d205dc91041dd81fe026401d80070006079467491ff0cc247e40bb824d198207d413d830f0cb601dc091909103ba168414383e701fa126c75387e70fc211943f742878cce29ac752427b800607948fc866125c6007c26380971fda0f441f3821706220a1c5238a9314e62a344aa827b15090a1e1128a0d1426285c50f8943143609ee078846515a9095e8e2825704e70aec074422d8b620dfa04cc0ff013207948218003007247e4003904b09ce355c15d81c2813308b404c4257869a1942116c65b01fd079e0699091210212e47ea409983ce001c91081e700060e4c1e883e707c20254116809900ee01ec08f8123027e0e3c2d89091093613dc1c0424d9fb2061a04cc00700060b8c0f28c0d030e330404c8225141a250c50d8a211426189c0a190be845b0e4c1f383d103ca079c07f800700060c3c6068187198207d4330821783ca085c4aa8a93152a2a348ed8454842f089450f894314363fa451041f59416089451841e782ee03fa0dac0fd020f420408640ff800e31ec0038a0f00060794083814f007203fc0e191f9209633a427381b500ee355c06a81f4836b0794083800319d2001c01c91f9141e03fc0e181e706420b8412881f481ff03fc00181070072053c0038a0f03ca06cc8258ce909ce06d48fc821700ee0c5c8ff80d51afa03f414c838d0f023fe41c0421780060794083803923f206d467481e706420b8414681f581fa0e4a0a4c1f5029226c20fac231044a25ca0dac1070006412c2758039029e079c0f291f9036a01dc09185b8836b0c8400f919081ff07940018107065633a403b832301fe00e40a78393035b126c07e4107800e283c00181bf02a2085c0038a0f038a0adc0038a0f037e0714116823703ce000c0f291310066) (ReplayFast.packedGroup 6 0x6fc6a282c5071a042c024c8c5235601221cac00f080e04740b4837d00fe01e403e83cb05360e540db83a8872b003c04a83d100fa01e4009849b01c602cc0308ba500fe199426781bf027e351407590f10d2e0fac1ca83f987f20bec1848bf887f326f423289c487d7133c34b835786ae06a6267869703520cdc250863287970184009849b01c62e94267800f0b861cc40dc83a707d619c410442c5899e0f2a08ec00f00fa01e403f837d02d21994009840703220a6c2d68591040a07fc85683db22fa126c07180611a460b141f583d10b7a06fc898811d071a45dc1f8c42122122fe21f5c4cf042e02fc05885f5098a3f047cc8f6b1f4e0e9438f42c5801e01f403c8013040a07fc85683db0b7e0b121abc357066d0b1624d80e3042e029c05f90530589047626784c1091634a47b58f87023a3efa1edc3e90aae0e4489881be8797130424583b59f7e38cc7c38b831a510ec66ac85e306060ba45ee4049809243845f443af87a203f487080eb0216122c54f89b513662a844c04169880e003c1038ba5040201fc171829b0cba0aec0308325072a06dc1d483af01a605a427f80fc875f133c1c691d3186e404c25081a887532e94007806100fa01e426783a7012a0ea427f8fec8753133c994842b058a126c1fc85b8874f018404b926502d2021c0718a39085612e21cac061174a003c03e807900fe170c0df83d102a2351424d85b921e203f4059838d0216122c6ac8bf918124a944d94169a4ca05a422e438da1c22fe45b08be909422a845fb437d857e101a175c4cf186e474c1759239225102c6242848b102602c21abc113066a26644e3804b13290cde4e28c590d222f6a19ac11313050c4e6178bd50d2226da178c9d118fa1a445f141e380e2078a16ac07900fa16e2024c99b17d10076267801d009102c626789d901610b4622380ab16ad0b162678a38847f431c007412b87e204aa117c98316c20c0c5bf422180fe003a07acf431bce03d478c40b1847e127424f89d2809f069471d401d866a35642f182271625003e00791830006199400e865d0eb9003e00780030cca27d400e865d24950076001804f0162155c11083eb23062b84001804f0162155c00e865d04420fac1d383d10a7e19945658ae5157a4b2483a91ea844300740589269045d02c600780030162003c32e8003140e00743df804f0a7e198c8108097169e42f450189ff010a0efc23284b9128227bc1e389fc809f195c00182c5003a071411083eb07d20f44332804e844308842e142c5801e000c05885c305a216542c782c485a3003c00186631406003c0018a090cba281c00e866513ea1efc8108097217a27fc0428b4f08ca18ac25d83a882d342f48ba401d80060a6c00e83d107d20fac0b482bb0cae013a151cacb07960df20b4c003001e02c400ec01d02d206dc15b80970786170c04491c11aad05a600e81690a761d0c0d141698006003c0b489f684a70f0c7ec401d8cae00720b4d265066e170a00ec665003902c61f489f6803b0a6c001801d07a20fa41f5804f95c22b9c565930906ad007632e829b0006013c05882b70aae198c29f8ae115ca2af45738acb155217fc2ef915f003902c632e800f0006282416089f5140e000c00789ef0f7e421433190bd140618ac4ff9091006e1b72027c04f236606fa027c65d001e000c4f782c1001e000c50485c30aee42143318b3701620f0c501832b26060b7c027412195720ec455340b1801e000c03089fb0f7e421493285c3012e01ec59b914b0532131c4fc8239076a02c44f9916b05e22804189886d201903961ca895f15b1013e5048a03128243644f9400f8322013c09081690a76003c072828703171a147ec871b031505a60908191009e05a4332865d0006078412982a283c3064c64e819d1b2504860278191024214ec3a185c103470f0c168416ba5ea025a007c151009e19740c8930b20b6003c00b8019010e42b410b83e90102078483c41218006421433290b908120344027819102d2103c84083e9078642f4331865d0006038c0e6803709721a1c1bf404f83220f6c02781af0242059c0724121832204848568089205a019c01c83ae824306240b58186809f0a6c1ed865d000619940d190ad262a022404b812107a20fa43ac8657009d068e20480d107b6064461e82d50cca068a16ac3e90f060b541c643af83c20202027cacb06fa2b9c1d782eb00f6013c56043db8322000c8428cc107b60fa433290b88827034407144098322101e32e86650581068e00190b88327064c0d281a319690fe695884b880e701cc1cf43f380ee01ec0144033806632fc0c98ca887bf06c40d38ca687b741b42e143af866a0ebc1be41e189ce13a49878c97168607821e5c96105f62aa21e3c5e10c2a17c21ddcadd15c2119c57243b18606256a1d7cae7060625821cac2fd05f625b21bfc37f072a2c042318af6872b0e542308afa86ff2bd41bf8af287532a9c55c923912b50e9e810873c85472aec56b82a3157d0e5e5598693155d0e56233837f88ca2bc21becacb21c22b821abc5d115b50d562e78636869f014c071434d94d2298c252894c8697379c67a81ab1e850c0614789810602264a1a4c2f313010c5e2508316868f101c19842e785ce0bfc4bf434581aa00a409f80ad05310d0652683d314a10cde1c982d58a9e00ec16a4333864e))) (q (q (ReplayFast.packedGroup 6 0x102a136c5c9039d092e61e853d026d09062068346847f1c4c0a642358c020a9a004c2590011088600192fc83ef07dc4ae40e5851e03920fbc2f905cd001e0fe800683e701dc0fb41eb894612320e3c0130b4906a62598400834713e41404125819e0492005c50b001503be177829281ab09b41378d628107144c1a986eb0e9a45742b48ea080930dc4602403d8896113425a840a801f198c007401d84de09646e4400f8092035483786570092034406a80ef001e00f40ff90ad053230f4041801d07d20e4200ec0ef0092034401e800f03fe42b406a82070532020c00e835520da199403f8a5f0d2e02c41fc8220810716f40d1403d803a012433280d1001e01fc06a80ef007a170c8ea878301c6039c1e880fd055e02cc14d80eb14be1a5c1f5808307f202c40fd82db066e06a41d88c088163019464f81b11bd1020e1718325021608fc217403d8092034401e83e9012e152404481f2807b1704007801d00f20e9a00ec657001e020c009804901a2007407e80e3014612c4823829b01d60fa41e8866500fe03540778299030200f40fd82db07e202c201ec00f0106004c02480d1003a03f407180a30962035401e829903020f941f48d450cca01fc0778003038e0884001801d010600f41f283e90092034406a82991a8a071c00780fd01c6411c14d80b301d60f44332807f058a042c46291ab04f1071e6798f171e7a2e0c6f240b1846a0f2a041c657001e07f485682e30092034400e80fd01d60fa41e8866500fe0354077803d1ae60a6c192810b075e020c1aa80b11506254c5478a9114a217f415540b18982109c0f592e481072dcc5b58357145d00f62e0801d80921994068800f00f201fc06a80ef0106004c1de80190482165c0ff8295215a0a6461e90bb221e45cc16d92b3080a0e4403c9173053641b400983bd00fe071c058801d0079090602480d101aa03bc2e18299034714ec0d140838092034406a80ef001e081c0fe85c3215a0a6412990ba803b020c175801c834b34840d28e20846b036411a84a30942271a11aca9f1306271c55089c483e703540779275009107ae1ab8234807b122c01e824103e607ac6908e21034a0c5a120c1f307a60d0206ccb73062630a206ac65d060605540778049001e034433280d507a20f941f4842b049604d41ed903b048201fc03e80fd040212c47f980eb0216139c81586570982411c14d828b01b20de482880b31ff20fbc214827b071a29bc5258a77129e122c2d1427b898209ec110848b066a10c45f4427b84f60a72214c4c101960884219839484430884214443393ca0cd42178431844e25ea217c02b17e226945b78bf887b7034403e80fd015a4b547f9424b81aa01240688303001e0f6c06a83e907ca0124068815501de003c07e80ad0962092c27990470516421406c921f06f110ae2e080d487b703f416982d7041107ce80989a703e62f1a1a0d013135207cc5e44317862e0f6c8098341147e4afc4a543db92a6294452280f107b50c0e2df80d58092003c03c815500fa03541de80a501c508861108b6b061226ba110c303044110a64f48c1d05f62eaa213cd2903623efa14eccf503623d0a0efc48308621202077d18300910036006829d254d0126007804903be49a403e807901dd077e32b81de883b29c48708a4a83bf0124213800f00fa01e40ef841d07d214140774427884e077c007855300f201243ea823c884f077c00780490aa601e4332823d0046089c4534423869a298c6ac8a48883b012493f427984f22f9a11fc48b1ab1077e0ef8013001e01e4024823c83bf003c024866505c6081c11f82010f060f440d7865d03bd105600984c6881f2534534830314910e56513894d14c61d945244235a1c20e52022c0450a6a08d213cc99b04f1101e203840f16d60bbc5e6440fa36e0bec5ac4407935e46dc4ce435787b60d5a1ffca3b152228bc547804b14890f6e1109005028212ac87941c797e627040a081c687972cac531822717e5071e6298c2917ae071c4e042ab82820aaa1abc227168908864bb822712a5012632b804882e7314c61489c124322fcc80284ab21de0462024c407057608840248557001e01e403f85550cc6237c6298bb713822de46288bf302e605042ff8095074e0aaa110c4070cc6012414d800f07fe004c332822100f201f42dc849b01660d5c5d285c3079603f21abc407001e088415f86650cc6012414d8577040a07fc85683db18a62de462885df06ad10266c78d671bca096c75d43ff880e198c024829b001e0aec11f83e900fe01e403e8201012a06fc0a885b901661ad41e5c0eb07962de21f5c6970797270494b8bf2871b29c45488953071a29421cac22716650e3618180ca86fb28bc548830912a50d5e62989c118522fcc2558468853f00843f340498cae01220b9c00f00fa01e424d84ff027d05a614f8b5081eb03d45b2411d82e62f4a07acb6316e2114c5b4406181ea33d2024c1690cca004c203829b001e0df403f807900fa04745d2849b01c6018405983cb07a202541ca81b303f604fc30780eb09724ac41f5837906ae13cc1c685fb05b601221f5c09501420ffc82485fb07530b6c0da43578166133c34b837909e617ec16d8356872b101c0b4837d001e01fc03c807d023a0f2c04a83d10026126c07180b300c22e94332829b00060e5409f80eb09fe) (ReplayFast.packedGroup 6 0x22461d84971375022624784a7137d0136044804d0cb20722026c20701120b140268b1703fe42b20c7c18105810136009807d00f2126c03f81ff040a022416281e503220adc0df8659223204bc04e90ad031e010c00c804d22ca2c1c199825f06d2183c20683e504910ba629981ce85ab2fe462b822b16610b366ad92ac858b0f9c1c942a596fe2dcc255898285331814657427383ae45b431a408983fe0222129cc31058a0f6461941ad837e330490b408980fe0222050c4bb0b71022614d8205040e022405081bf198206b490b82a4835b081405081bf0726478c103801304a6414403c807d0359094e1e880b301be025409f80eb0487306414091ab0d950726097847683532dcc5bd8b6116f209cc16640a18112028488c820700260b5414d80b302e606a480f909d04a6482a0d4c0df01660f441f680fd03ae03ac94991ab12e9028610380130726423403c807d012a12c405085b8814b2d4c5b082e913050226102829b0532090c0e482990b32081c0098205011201e403e85b9162e0afc15b913103520ef41e180bf014a029c6ab905309e628e41938b068353081c009807d00f216e41f68095014247140d484b0864f17dc20742998b2616641038013040a0e4c1c78327037e01e403e8095093616e4307865509720b041ba82990c7218fc93c4327871e02242a18c3c8113075c0444249a28a327a121c1bf1982485c10bc39514b1072610381c900fa01e42c98013053616e412182171faa471405180a7012a01bc24184bf00624a4a10bc207002601f403c85b9040a02fc25c8217098e0f441f69293049206fc66083948493081c0098055162e06a60bf83cf002a06a48974243840e004c03e80790b7208141c98095238a0e3c0098655017e12e435a908d06ea06fc00a82c10352090c08641c983ae02248f14175864e09240e44089840e004c044807d00f205d404b85b901460fb484684b088f3150c0df42cf9ab63d445c18d0682fb05f4150421b83ae351410d42198bae005209eccfb1e961c8c78a410f859e0872024c40720ca0124232898917bd023610c813d011a043a23bc6191e550bbe88382ef2586271a177c30905de2f72234ca970612255a230c94f061229da210c43520a50c3e1878f34869705a4302834a82d337943028dec823b05a4462842102390a96152809d1cb905a6210816911890b96172899882070b6c8728103256d090e12182da88b7021c25c43e59ab60ccc6ad83e4885b4be4160441197822f0c3008c8286830d0475c434b835633ea199cddb1d6a097478a43198e3e37b46488f1480c7123c031430f9e4a3afc788845b1bd10aae1a58de71ab63c3a154c31905520aac216830e85570aa41558f7083930c9c0e48332863323cc18c8f7508223eda124c333091e129c4ef41158bf6092406680e2803b007408a40af815e11e222fccaf04b2326a225c703076d0bde5c7898505ee2d52211d2ef03951066225900b04bd0d061a08ed8803b007471f82551dcd0dde1bb840f881e09646e3440f9dc2095471c43779e823aec12e8de4861f10647b1430b931e2ebc17b8b5a85e70bcc1858bdc854b103c211400d801a03b45a582a516c107b64b082f71581036e18781ec8123036c048422f99860834668409181220dda04ec09d045d11762ef8c7888af17ac2f7847288a728a4521894f14ee1a44538444980723f3a215d21d0981066e07686a9033506660cc80e7019e498c823872f0cce0f4c2158772885f02a4124403f807e47120ccc19901ce10c40744199885e03a422482e324c60664059865b012e0f440018a0312824a945044449867a10ba223c053071d10ce7c284511f4910be215800f085d10c609181c6885f42b44f6442b82a603a40738037085301ac24d41e1945a03b42328a2e835f14e41164199833206bc0744199a08e066429d818a833303a40cc8192835f059c0d7419b8d3603b20c9c1e10326066a00bc017021a3f62213c02f00b5109616b810c883f0f84992441b8cda04ca17ecff9146e115a02ec05d1ba1027617e8bf90612269204dc09b013a3b6a14bcedf1b0e096c71941959fa60654212829684673f5c11942fd85fa4a7a153d2dd05f60a9a20bd2ad1bed0fe61fc8df8839307244eb43d587b20f545c844019ec2097476343f99eea097476543f19c3a106c71343eb8c7e11221f4c98d17422dac24c8baa87b70f6c1f2c26f04aa3b3a1edcdff04b236fa12fc41f04bd04262618109090508a6001822887a7003c8a343a789ce424a1ccc399074d08a601187bf0452205a1e5c98b1326261c4c7871513090ec6113914c875f27dc572854115c50e9e1788c768747172489b40ad889611341d1847722fd02a605680a9027d0e362608b56846728f41924227844e08cc1148b0486e32c241148b8a86af438c79943539ec23244713434797022e2c1eb8b88868309641378dc2844f2db41138b0a866f2e9c1e98b9285ff0c2c17f8b70862f196c2cd428f8b5e2cb2140c28f050208cc5ff431383ae416431a430389e213a42af42f9987e29741198bec85d70fb41e782e7a2da4cac892428f851e26c2162cc2118510abe27986988557105c7da42a79372270214ed103022d0a560018a9d23ae27da149ca59185a1504615428f97fe089c4bc428197fe08a44b9427b89ce1c3a097c4f9025d09e6226844b095a)) (q (ReplayFast.packedGroup 6 0x26c15d82bd1fe617cc0768501202e0a5c2dc80770af1026e82880e3019a033c206800f013606ac094807f03e60fcc28085f3057e27b20d5d05108fe035a04dc39b20a21cbc07180cd256e34a413482c11fe6186c14b8e331f7e06ac04d426981c6033c0668621091a0a5c07640e18172110c1cd90510e5e038c06692b706be10f421b852b0bda11fc32d80e0841f09a48c540e181da133c07180cf019a0a6c007848d052e363c18b90e115de27848c540b98a56110c21b843d06be038405c84650c06133c82890910bb2003c2f983a70a02405c2dc807701ae083c15d90951fe6062c73c8a85151228b418c8a6d06120842107c0e1099e180c00786688173180c267839b20a21cbc07180cd256e103400780b9057617cc1d390951fe6140480b818b0b7239d403b80d7052e026a05cc0b90c060e6c828872f01c6033495b80cf053617642f99017091a0bb205cc6030736414439780e3019a4adc067829b0bb217cc16090170322123405c40e18c06133c221839b20a21cbc07180cd256e033c848835f053610f421b852b0bb20d4423f865b0582064424682ed01721194200820f01c2121a107c40d025207cc03b85a5058e22d4111880c81c31194070820f07b22ff44e58b3f18cd100606780cd096249940a88400841f119420890b3041e1cdc9688bfc8823000c4b2420f8b5642cc56881458e5a160c22540e181c229fc4e540e1894612244ed40b9899e0e6c828872f01c64244206800f01c2026c1a283170b4a051410791e510b9026e6c38d291c66026c05c800081c30a5c6c783170e4e438437083d90ece306c0708bbc862f033c066831700ee169436a848911710c5e267862509460c5a176c603099e038c066839b20a21cbc848800f0822122c0d68465173a304417685b900ee2774001876515f20f441de448b8c221db43b787330dca122c5b68ba317161224851448d829e12c4781448b852e363c3938c150912300a243c003072d0c7618e812888ef2a34538857f15210d3e1a7838a86d70dac07642b1856211541d68ced03623c92233c47b01ad05366e0814d1c09115622a8d0d03623de222ac46703623b3422a8f1088cf342c66b8ceb0012332222ace9d00123dda199cd0b09a633fa180c3db06650bfe17f8300817706dc05d444d9bfe37bc6fa8df11b4e14cc2c64447936626bc23289aa88572a9c1cb90e11565012e4f98a0913e2012c5034423959e4384579440f88560c92205cca91a6a0974670434993ce0d2463e404f809e34c2178c2f108ca2f7c4e5869118d903e683480f881af035c24589cf13d212544ef41d585b2075439c43c78ee633021b4cd5901690d264f389eb0946323218bc9af091226b20f5cd69033b379c12d8ebc808b067402240d783d6035a0f8c00f062d00260f88008862705543bb4305801e1eca176c00f124109ce00788f884e3003c3f540458b660112135c0370c1d099623383c6838702ec0e14263860a07dc176899684c309cc9958312840712cc2054099a0a20e3c8488098833707dc5a88349154d03560018aac80c7066c001806280bb097c101805c80c72a945578aab155a2ac40318aa280bb017413080d504d6350a06ac26504c6353a02ec05d01aa37641388d4084d3128c133c48913c50986133826104d235ba0e9c1d306d10f761c7839307ba0e02202c44701cd100e85280e8848b02a41224401871206fa06bd29d01ad0f3675b8f2904ba377a1bdd271134d0d161a2918086d72e242328b84868b1224251898a8633254c4ab846512a1027e04f836a839710046f941059bee3b2412a8f0c8203376c75a825b1ac9024e19d8668811f086c898404d888a0414205403196ce023c049837a802b081c02680310396040400a80130062013428e83e7223244ac03e83c324ca4c9485e838b07021a1c84842a79a1a097466b4205934a125c5f840318cb200560268015039604040268015054e00540268423009a00540e5851d225601fc03e8079040e004c0ff820503ca06440db855921c60d141e183bd05be101408e8031020a0c621a2c013093602541c385b9256212e430742a78576108a06bcc79092e321a055c2df0489005632d8015009a1954103801300fa01e43c28f390ac6126c29c92b1071602541a282c0802b01fc02681b9036e06440f280150c7e081c03c807d0026187486080ab0a720f0c93283cd2562452c25884810c72004c86a80d7020b4b1422640d782ea28e479d8f991ed638cc20782a70d9d02ae1f68095040e004c03e8079009a430429c83cf225e02ac23f853909e6025403e807921aa07a420184b1019e140a055c139020a140a00ac04d0a9a1474055838b040e004c00a807d00f2164c8ff80d7070200641de40ab809a15341038013002a06dc04a83870156033c95840ab840e004c2588639015602a42eb440f9cde387c68f92b51eb906b65298c74835302940d4404d809a199c10381ac831b0634660436982f200a20d3c1b1034e32a20d6c013009a15dc32d866122320ad4357820503fe01e403e807f215a126c0c48cc106d206b41caca6914ce289c531845512990da6357812f23fe29ac07186af056a02cc1c985fb01fa0b6c075832788a60ffc8d582c5928e255c4a489450096256212ccdcb1bd2096472142499a62088471d41c9a56212c2044c089136e308c2498c268113) (ReplayFast.packedGroup 6 0x37c010800f020e023c7ee8fe319d2141c277809b03ea07f40a681df1982075c3338659064a40ec1d841d787da075c15682b50761077e51489450956128c51a8659145d053602080c5261a02fc21f8439020e037c0108fe3011e33a47ee84e70a0e13bc04d81f503fa420425c80950d6a03ac059829b001e053402b81df0cce19641928fd7013d077e1f681d7055a0ad458b414d801e086c02a8cc1029a076e1f1905306f105361e883ed046a032452f82bd0caa08cc06b40c985c60a6c0a682b5057a0c6c064414d883a306425182808137025406280df01660a6c20682bf057606fc35a908101d612e4021817900aa458c04d8659064a3f5c092c2a5013f027c1029297137e12544e3409f936e4a5c1bd409b87a2003c1f6809b00a23f5c0d4409b877206440078125060e027c23584890135027e0a6822303de400c6e5809f1c5905360a681550a661ca4336873f22b2151c2d9821082ab077c650414da006000433b866d0e261c640a6412581d60b8c949928f09f62fca083c0df02aa02e411884c7020e1ad2047c041018a10e421f80bf01be02cc010800f012a3f747f18ce909ce141c27484ef011e1ad40fa80eb03ca07f425881250cce19641f19053064a0de469182c3207606ac1d8412587a2003c1f6823503ae04940ed82ad04960ae434b83b483b733045134125881605a40d88a6314b246ac4a6408f801e06448c182bf057606fc0fa81e503fa12c4047812522c60ed40ed865907c60c9469182c3160e06ae0d5816883b7003c1f686970772102c07981db02d1096e1a383d5066d03de07b846684b337246d98e3d1c7e0e8c33b419d9f8634b471b8b831f1101461a2805081730554169805b898e1ad2016c00f003a02e412c8223005a016c04e8677079a3cd43a98ebe81730a4c05c809d06960672128c23100e21ad211dce3b1f9209bc7a1407180e2109211ac2fd012108c67eb86ab09d60d92111d23b1a7107be7058f8f04ba3b4a0cec19d1389077e66c825d1a2106ae20580f30a662e0c6e48db31c7e09b470a41699c763f2412e8ee281e73b44704825d1f1903c676f8fc104ba38ca06dce731a521da471940c985c60c341ff845325e20b12020c0c901c603340208013019e12c2064c39b0bf20104009803b0b7201ac84c80e3019a03241cd90510e5e424414d8021081a003c0d581910c420aec98d80ab04be0b64076819b01e2036c2d0862303be0faa078c25f03362a8c4ad8aa5154e03cc0788141067205a437182851fee3c8a06dc0db000219e434f822303de3d22111cc4502d106ae0208021207e41441cd872f01c60334009803b0b7201ac055825f019e000c1e389ee822f1904334404181c6033c06681170a5e01042464117867606ac1af8116842334b43028d3a841f18142f241f38532329a08bc0e3019e03341cd90510e5e025c1c48117080206fc190808100d611c48568250822f0b0408b81eb8caa0caa08bc00f0992045c25841ab83560aec07180cf019a0e6c828872f1fba00ec27584ef085e12c42dc806b08e106ae07180cd019e003c7ee803b09ce13bc34285b909622a6c14a419d989a316462a90b51869062e001873c8043110c01080e8825335a4217819c81e737a475f83fb1ad502e653484ab1299026e6258307092e2702028c98d1742125c5c44021a1fa10f4221852b01c60334067802100a2037404d83f30a020a7c31085f2813710f42219051086e11fc028843d01ba035c01084430736414439780e3019a4adc1af852b001e02e415d82bd212a3fcc1d38357031639e404d40b980a210f4010844307364144397835f01721864160409b945e11dc04d40b981ba035c1cd90510e5e038c06692b7019e0a6c295800f0c420d5c24681ab080202e45c440518042110c82880e3019a033c1af843d086e17b423f865900a204a418f831d07e6008c45e82231021014632d805081c32e2463a8a7118ee2efc6348be1047608d2028c39b20a21cbc07180cd256e033c14d852b001e0b0424684010c72014405c8b891802273c59f8c6e817302e40018ab2817302e404d858315a62bf459f8966813738f46c5825b1dc9014607180c907364144397909101362e246008bbf139e31a4637814124d603cc37086e30d924a1c5f082dd05c245b4028841f166644cc62d409b801e026c05cc00315fd026e04d800312cd026e24b8c1304622bf2010c44301c6033c066852b01c2026c03f83f30a0200842f982bf00061efa04dc0e1013602e4221905106be10f421b81f31fae11f40f582bd064a004c03685b883d7133c1cd905101c642441a481ea83e7038404d80b908860d7c21e8619099e035c1cd905101c642440f5c4cf0e5e033495b852b0bb2003c1d380ed03560aec84a8ff3031639e418c8469152e2a4c1088a748357033c06682c1091a1004072832b03d5038605c844320a2038c06680cf087a17b40708129063e0c741f980231192088c40d40e18bda110c828839b0e5e038432d82c0828b133c10740e1817217b4076843d0886414421b847f0136038c06780cd21220d7c14d852b06a2003c15d848d080203840a28003160505160a28c0518e22cfc4e84145828a16ac001896a828b0f64267844715ae051485940e1899e13448c583170eca099a04dc0b9099e110c1af843d086e14ac070839b20a21cbc07180cd256e)))) (q (q (ReplayFast.packedGroup 6 0x49f2034c00f00d204ec042808700ea031413f84b902a601c42384075873601a603a80690d6a01d4034800b00d602a419d847080eb04c403a4139805e44ec1ad412fa0020a9a056c40b1f660fe203ad09100ea0cec056408f865e080c04740ad83d60b0203ac2bb06420cac005800f01c6414405480cd019e0b840a985b90072025c03a83e10ce2190c047407582a6196415f83ed006204bc1e78075015a15cc0bd8456825f06fc586827718fd00c688b803108f104868589329037d03de210864c81e7003c32c85a081e30bfc09040ed81da0bcc4e382f5133103b60f68ae6809b1304026404f8caa0b04216872f009e0b5c3c084b308f502e62268dfa8153038c06881a30229017e6f58f1319f2017c72f408f89020b42038c2bb0451015e31c83568083098c0cd400b8016432c020404f8e5e02a403840418076013c7f38040809f002c07380cf019a04e400784b109fa13bc7ee926523fe03a47f183e70806348c059843908fa0072020c00b0332002c07392651fc60712010c6f30729002e005807700f6030c07185b900424992016c0ed10ba119443140218046053c0a8807f1fc606fc6608271044a1efa005c021001e010405980df018a02fc21f84390016137404b83c3010a021c04584c70626054427e84ef029e004c691847d06ca07d40f28207003a0e148b1802d00ae00cc027405781ae196c02b404f801e013c12d843310b9015e011846f04560b2445e404f829e05440a9840b01e6011c02782b31c7a36cc70a82130595013e80081470a2a3f2a016c02d00a2096c7d3402d829e171c078821308dd007600982e3029e05440df8cc10fce1e24535802c8017010405f80df00160e0c0478013003a173482281c8803b010406280bf011e004c263843900160e0c8b1838923fe10fc06e83d101be02cc14d802106a2103400786b5210207d400e80eb0626079411c804300ae05c48b2828b09e6171427c8b95074211ec16182d7041215dc09790ad0c5a19540c48191009e03b402883b506d60edc38286c9050625f40898b4c809f013c05c80f7028a33dc69c826f1955051600086771fe205140a38e17209a36d20a3c519200105167d0904d1d5903de07b8147194607cc0a28ca4828f143c0a38d1d19a60ba4688414784de18146788ced028b05142368c8481ef000410a86770cfa3fc439d80c91c3641346dc40c98a16083a05cc23b017232a469a826f19e902e600082150cee382420d8e2a809f02e40278f3d1f8a09bc71a40b999e6329c1378d2e809f000410a86771b620cfc709401d8082031405f808f0026131c0058383071247fc21f80dd06ba0f4421c80df0166008435a908103ea03ac25c81e500ae02e400e83b50192041c0d3804e819300740218191057e03b40aa914b03fe11ec1d440b9801e02e4278817f03060614064864d225a035c7eb91408193003c07b81f10caa0b0205cc0b90c9a44b406b867108f502e6009821901ed023e0058383008202fc06280df0192023c04a80b921022e54189828b00ad032610085cc811f010421c800b07060e2421f80dd07a202fc06280df0166008404a808f0d6a07d407580c9020e07f4007833b021e089a083ca2f145246ac4a240c983ea458c0648107067607f40078147215a026a0a3c40b036205a2083d08107a2041c02180290fce1e248d587d8820f07d410381fd03ca0f44007806100ca3f5c856809b056a0af418d831907fe128c22940c983ea07f40f283d1001e0ed485680c907be41fc111409b85021b2c2518c18811f010406280bf087e10e400580dd23fe0e241c180df004210340c882bf057606fc0a8908103ea12e40f282070086026c076808f02aa01447eb847b064a348c3168567020e05340a382210a3234e20a3c14d1c8214447214107820e051c69c8d3719560cb435085e8828f00040ad867d1b9618c472141078c0a041c1968d1103e608441a18533028e1a9436d415582aa181412441559a6a38fc7e38fca826b2c3c5d7822b16e1023e1da81c100a2484c7eb847b064a348c3168567011e38d41108d2a8137081c0fe81e500c201942358fd708f60c94691862d0ace026c09a84df029a088c0f780010cee19b41b784511f7614447dc414d8a1e142c2848e44826b04d41118001200619dc6e5823f1c5904d60838155026616cc2c4828922b104ce6728cad04ba34ea083c001200619dc33d866d0e9a3ff470681331c5d026e0ce9213011e088c8018e34811f16cc2c4874f0e9619fc3a0800122b2343a032c1b5062a035a030c40b02d203cc0008215068614cc12c402d8d661f92005c041087210fc05f80c501be4c340478013098e04d40058251041207d2005c041018a02fc04780131fba13a427381351fc6131c010843f261a193421c80df081a026c35a908103ea44b425c800b005a458c02b82a503ca003c1da80610cce197c0c783b080c3079434b86bb057a018408e9035076100b602a81070066289a005c0431fba13a427381351fc619341e88377003a041c00586670cbe0f8c691847b0059002e00e864d01ae0d347eb82ef01b2019486f8ddd1bc637b40058de8820f003c02a81db07da035c5868fd703c5026e06280bf0026131c06f80b305360aec0df86b5210207d4075912d03a6078c7eb809b001e2c1a04dc64d013e0072047c041018a4c3421c843f017e) (q (ReplayFast.packedGroup 6 0x29a42bf8394811f270c0898c4e80eb4af44d2406d81964a4a033c2d70489019658381d10351006600c92b1036a0f1423d40618206413c2f9405b875a15aa025c64d05b612cc0da401f9e2233ac72b80451d11003600280130016007c81080e9208e066411e800d23fe016c0e1400d800a007c19e80e9018a498c93084b70096007c07490470332001419e8013047a01b4005800d00b7050c0dd8067052100360cc81c5224e14b430f8111001a3bb4616404ba31e2b1a00fc0050026007c932809701c6420422d402788be09541378ce680430394078401f804e410c02d800b004e00846068771003e0f9c002800f2122018415e865b01520e349958003009606340e6909508320e5a025c04b13dd01860058027004230343b883d28043008406980512121008602d800501c6033401383d10016003c0548061057a199c32d838d0b424cac01086f301da437a030c027001e000c8f94041801e0f4c4f68a3704c1009e00280130016009c01c93191e06139c02091ff071e007c60681e70701010601c804101a607d2020c0391e0613ac273852d00ea004c005800f01c641442dc80cd045a01b413c83c0804f016c8488065001647fc05d83e705760afc04a83d10536001400790510152018401382dd158a066c02089a103ee49542044061a20a1682013c40d00be023c33485d90bd6000c030863b0252009c1d98100804f2ba4575802715d9023e20c80030855019602d806480eb037c0fa406585760afc002800b081a003c84880a900ca1964079809d0de635b46f58ec10d1a3c4a032c29b00c901a60c5806880cb062c032406987a20072032c00f003a0f4404b808b04a5007600182a2800b0194059801d05c6003c00280790402498c11e809702a249a41e881930f1201a4330865b0cce0c341ff92a50fe501a6934829c800b019400e800524c2498c0739047033212dc856865b0e4a0774194400580ca0cac00e800b24c2498c82384b708e2402c00286430889019600e80e880c31d74215401d8016003c00e801500d1016e06f8051818a07d2026ca51252e254a00ec33b003900d61cc82f108ba038200ec07500d201f401a801d017e003c35a829d098d007603a8035058201a4100800b2516013400e861d0319007603c81fd017e197c047861d23fe197c1e180bf01be02cc0fe820100fa01e40f2800b081a003c7e6810f0caa0c94085801d00ca0e7c25c804300a247a436540519ab64004683404d80ea01a401a82c1017e07f4100807d0016014430e804c80b3109c0179150809b0b04660810f146e062487884f30caa0c9408586190cbe0132028c0eb006a01d4059829b1492289c94b894c806b01d405f80df016601a40fe820100fa079414d800b081a003c0c882bf00c206dc01a805923fe1ad407e808704fe131c1c584fd0a02008c325806f00a2110421d909f09ba11fc18a805b0122356c7af8d01133e398a048cdad041a365a02dc21308de016a028c0b305c6002c210805080b72fec109827d0da60c12028c40d001e137422283fd00a2016c6ad91e911ea1e8c13988f111d60f5c359405b80460fe40e5846f04562fea028c84f00a2218c12d8d5880b302fc03e800f0d12016a01ac1fd00c2064405f820100fa01e400583c325160f4401a83e707c20e1c95884b909fa1404691808f00b218f484f408f9816103a02cc4b901d602fc05981e505c61034878802d00b2023c8f48d5b1d8a011c153402d909e218c01690e0811f01648f481311ab640da02cc6d5252e1e8a01ac06100f201f405f813b0a064a2c1e1819104020794005840d001e1a242ad84b90a0e13ac28f804325621adc01a8325021a1964259847b07fa016409891e9060e035a02cc697012100d603c800f00c21a2425c804307864a2c07581fd23c614fc0c880b304020794171800b081a0b0c18a810b011e0f8c090844f013e121421a803500b245146568ca3075a4a4a01ac00f006a0f2c08c868f20461c8436f8135200a03d202ccdf51be2369c6df904d0d62445201ac12f02be00d434e86a30e2619fc377805902661d5c68a911519b5027e005840d088a0fbc0578131013e47a405640af801e0f2c05791e9171e2d8c24c8b86815f057434e86a31fe219fc02c80af017205841d983ab1a3502e6664904d19fd02be65f8d33199a083498f409181b602448f48ca7027237da048c15d0d4619fc02c8d0502c20ecc11b408f87da02440264061832202fc05981fd040201e40f2800b081a06fc0a884b9077a010c7ec908d02f205fc02a80eb2516023c19282c3021601841f1839f015e1104092800f017247a494940b99ab60b3c7b940af80163f34059840d001e2c1c0578435252604c405c9145028b47ec65641319ab604ba06bc417059a451465340af813e06aa030c325021603ac1e881910166002c007840f01ae018487190190781018622283ef00c20cd41f4408f817e0ef403c800b001e196418a83ed021a12cc047843b073a115a047c00f088a02bc1e0407580d201d4186865b057a0aec848800b00fa01e400785b909de008c298847524fa1f843e382710f121fbc3f987cd090a132c2fe85a924bd01d6034807d00f201d42dc800f053901d6848800b00d208040fe807d00f2003c15f839b01c641442dc80a9012e03340a884fd09de14040df868907ce0f84691808f081e) (ReplayFast.packedGroup 6 0x16e41148005018601ec03b85b9201203340059091038e049c5ab824f01d2140401e807f057618f41914009808e0162002c00501a242040078009249a005c03e800d082614c42b180b3017e12e4263872f201e03ac85e83d107ce0e1c95881810485003600b807d000a002406890810016003c006838f01c6403c1c980b307a203f41f083e701d6007c00d908d003207ec04682428033002c006838f000a03448408009002e01f4071839307c2007c1b9908d003603f407583e7012a0f4405980e7001e005414d900f249a3304083804d004e0824338804f003207e48d58281129607444d190e0804f0b8c0fe808d0d960a0404d836925e1007e25c831309ee440c1aa8380801b0014807800d001200140689081001e0a7458b9097097100660f08319009a4a5c05a4017800a0344028800d88260012004d183000b0014009800b081a003c00681e500f201f424d801923fe08f42dc8015017e12e426383bd008600241c385650a064ac410481b720b619c480e871b03a2019c30e8017058241c422c865b0a0e007c01a8059004e0bdc1b68144806b141c00783db06160bdc02281631a0a0ccc67e92291a1610d431780351a0501168f48df71bfa47dc21a857f1bea00d62288b9e803f007c02c8c9f19f6133466a401f99d6376c1808220801300640068005002601f403c85b9017e0ef41f383d10972010c26380b3001e002c11e801523fe126c0f2840d071e42341b98045001207ec3388fcd031a04fc0758067020e02e4220843b003e186401a810500b2337a01ac10705820c6432d837d2356118200fc05f0556032c18785b314e50026022800d00f20014009807d003216e425c800b211a02fc1de83e707a2010c26380b3001e08f400a849b081a082481c91110a0e13ac09f85fb01d6012c16d801f023a0af4193845500b24154004819f015e333a004ccb119660024662401f801600140068019002601f403c85b9017e0ef41f384b9071e0dcc11e8045001e00541049111207213ac2fd849b00960b6c8ff84e90742131c10e908d07a2010c206801f22aa0ac43658371057a00d2022c00d00f20014009807d003216e425c800b071e0dd41b9908d017e0ef41f383d1008602cc007823d002a47fc2068191057e0aec0df816503f604dc00f8045088210ec030811d2522115c2ba86ed01d60124032922b00b24ba43918fc28093101c02491ab088e08ac4b8896e808b103400580050032003c006801300f208f400a807d0b7212e4021908d032206fc0fd801f071e0dcc15d82bf017e0ef41f384c723fe126c0f28045172a10bc05582c322ee171433480730c5a0154341805b1ef214447bb405b8a12034a02ac05500b2016c007806d0b66020c0d683ad1a3a332c65d820d0cdd020e68b83ad010501b66688d1b013e330a02ac0a9018a000433d874d00aa3de47ac8f771d3a15b498b4055800219ec3a6824709c214d42c48e6a808b012c16d811c803f007c02291450e46144c7a44045996e33dc6638cf90a6a065a00fc01f1e2500ae7488f3f19e6396c0228f3c8033003403c80050026003c11e8019005618742b1402b80320034002801300fa01e42dc80bf077a0f4425c8043098e003c005823d002a126c0f2802b03f601b404782bd0cce196c09f809100ce330451b8054811f0b0432a809c80ab003c333865b00aa0bba036cfcd081a04fc03380b114b2253405684410556128c2558a630cb229a202ad03b05d500ae00c800d00f20014009807d0b7202fc1de84c7001e002c11e80150936082481c911109d617ec025821d02da00ac16d82ee805710340058005001a003c0098079047a005403e85b9017e0ef425c8019041240e488884eb0bf6126c02583d1011a4ac435b802b057a2c5a015c2c10cce0b6c06c82b1012100660068079000a004c03e85b9097202fc1de800f001608f400a849b057e0aec02a816503f606cc046802b088210ec030801907da196404e90e3074201b2015c00d00f20014009807d0b7212e424d823d00aa06cc95881fb011a159415d82bf032202fc1de83d10086131c059800f001600540f2840d0056027431686590c9a0fb424283c500962e5421780ab05861714075808f25260324341857d1eee034e2858f7a8193031402c80c923be34da064c5b3045e084459740c58152000433b867d1fe21cec03280c51eb23a748cc8e68818b03242d98f7a80cb49647b6402b801a01e4002801300fa16e425c849b047a01540d992b103f602342b2815705760afc0c88043017e0ef4059800f0016005414d840d027a2c1c015865901ee19340328485047209d436186bd0d2a1b1408c89bd156e2652015cb0700560b542ef92a280cb010c206813d07a2003c1f683c500da1214025802b1ab205ca02ac0050026003403c823d05760afc0c8807d0b7212e402180bf098e003c00580150536126c0f2840d041204fc033805504ee0fdc28184730a0e147c056809d0cb201941808059004d02b60568d5b00b2327a02ac00f0016004c03c823d002a082415d819100fa16e425c8043017e0ef426381e5081a06fc7e6805503a60b9c062844100da027432c82ea80db003c03640c5801e2c1c05cc3e5060201640138c9e815f34e40048ce2815b33ac6ed812f233d016e6678d3700b63462054ccc91a1232e467f809f8a6a073a048ca5914ca))) (q (q (ReplayFast.packedGroup 6 0x10c400840178002001400b80df018202f400cc26b232e105200bc177000a000c06f8011812a09aa001c001000a01ec03b800306ce13bc2dc4003800201dc03d83e10006003c00840038002000c0de800d801a0efc0678d7d002b01fc143400d89aa0002005c00124d2135405e800b019e0fca001c2b700060004002901f078601ec1c9906900860d9a001c00301be002e146807f0001000e000800501c6071c0019069000f00040df8151023d000e00080e307c2026427b85a480030004001901e8003001c000800b0a42000c002809724ce0e6a005c00324fe00040018005001e0a6c00586f9001a0c0c01a85630cbe01e403e84490b72031c8e280a70146022c037848304a612fc0ba81a5042d003600786f9000600148c1807d057e06e434483f704ee025c1de9121022a021c045839b014e01bc8ba9163001a196408484dc801b28e412985c7160d002e00080030716001403e809724ca0f0c8ff90bd0736192c7ea80250d0d00060008007800a458400181768003000c93f800d001607940018005001e025c80f83c300f201f4045839b06c600540038fcd002e0ad415e865b0cce00dc063824d1882131412980a719821bb47b083530002344a00bc00b001a000c007901f162d001e001807d000a0d8c007801500f2025c1cd80870626022c80f814f040207ec8889039077a075427380a702d62c5c007865b0cce0bbc00382530079003600183930722001404b9265078647fc85e807d0736499c27384ef0d0e0e02005c003000a003c8c1807d05760afc04b901f0786021c045839b04fe031c01280a7002e0d8c00a801b037e11e46ab916309e2002c6918fcd0786003c9498b07003213b4044801d001a0d0418083a50799007616181e503fa0c5426181aa8033003c5839141003208247d483250cb228e200dc20103f600340ea8b071abe006661f89c317ea2ee45ec8c55028203ba00bc0f908f20e42004d0330c3d001e52e8a6514b215ec53440038006498c07480050621000e002800306c20014001886f001200148b08017057a0ad41f38009000a000c834800705360f4407180cf019a0e6c848800500324b8c2a7803b030e00a4660806b04ae3a9c00f4017812a000c0048005000e00fc07180170033082c01190ad007610a200bc00f13d900260018005001204ec01f9050801b0b7400c400980060254002813f019a033c03e84b109de0d9a001c00f0012001c0018563249a1afc08a800d0c361be400280170efe4c2c1e94017a63242441cd9051035e07a41988b7515ba30e400d8a5d01f60fd46a3815908a2145c718400380120034003829b000a003c00b82bd2086199c00183bb075e3b540104017812a002400680072086007400b8005001e424432f800305f227dc5728adf08c63b5200ec00d003a037c013401d800e0034004904305360f4400280e3003a034400783d30eb60fb40f58040803b000c1dd8ed5260a076200bc0df050e04fa004c00d003a001c1c383e107ce00148b09319000a003c84880e307364144068874300560af415785af051e448408a81e91a46005c1988483001212fc0ba8033145500ae071874307a5007600e8005001a458200fc9ef13f227f44f88a03215e281a00ec007001a0f8400e83e7000a003c848839b013213c4279827b03d23f3407180d1071e42448459051000a06346918483097e05d400180db032a27f200ec167205a139c04c400d801a001c002800f012a01e403e83110b724244881812b0cb62c5a00dc00916e90066052807505f60b92008c5b909ee14c404c400d87c2003c0038005012a01e403e83110b7213dc27780990aba0af414e400785360f44002918305760afc04a83112122038c828800710de00ec1f3906906ce1004275852b01020454035847100060032003c005012a0c4407180cf21220afc8c18191001e011c01580070062004413d862300ae430408a81e9066205f406a4011800a02541888047000e0afc15d800f0022006c15f82bb0cb2006200dd091053601a2008c005012a0c4402382bb0656196400280950622011c00383d121220aec15f829b14720072003c0052306025418880470056038c066905121220afc15d819107a2003c1f383e1017606fc1c380070b42087c3118057166e045c16f81e900ba18fc23f8062800f001418880e3001e001c05b80e3019a41448488011000602ac0224007800a0c4407180b7065600141889091001e007c63f80070c7a13e4017801703d20aa400d401f8622038c066905121220a6c23892b70482000c1bf801e80570c4407180cf20a2424415f82bb029e4c64296816f0366449c01c84e709d616e408a81e900d60cc423882d91586000c0158add07ba0dfa023c0e3019e03348488095057e0644002800f002a01e403e84b1025a0544277814f0a0206fc2fb81e90d12005c19883870542216200cc5f5003101163b0837f0811010e07f81be807b3cbc72c81a119dd00be3218092800300bc00086810cf21bc434f835902be0fc201bc0050cb60f2201ac4f709de157a013c03703e9008650389ef13fa25041328a02803f108c567896305f62ab200dc2a101a90036006825f0855004663f801109f210ba00cc02118821bcc7a64017829240da004c3f5023600246a3400d84be0b6c0cd400b89ce19aa002c0050186003c03d807700fe) (ReplayFast.packedGroup 3 0x38c84885b9069e0374066812d00a614041e8811720c617dc01682a9029500260008085010e12ec1cd4007838e0002001c00100fe01dc03d8005000602f42188287232e35f400980a0800705dc04a8001000a00540048003000201fc03b807b001e16e40a78013220601c40038b1680130004005809500fe01dc03d800500120056218826a8013003c11484d6800700040028003002e05da001c003000200141f080190012037c00a80fc8013187c7ef840509ce13cc004401987c2000400280e300f6169427b84ef06ce0262001c001000a000c00bc0c1002302f421880188007000c00b8b4f012d000e00080050006)) (q (ReplayFast.packedGroup 2 0x1ec001800f0b72002c15f8688800f000400380092152004a004c007001a0002003c00100ee01ec0028009000e002e000807f00ee01ec0078123045216e2004c00100ee01ec002800b000f004c00385b9001209aa005c00323fe0004002807b0aa20d9c15d81b90ab215340c8829b00ee003c1718123024e) (ReplayFast.packedGroup 1 0x1000a01ec00880e90002001400b800100ee01ec00180130b71000e003800100ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26269 : (runProg 6 (evenMask 217) (s26269,get4 s26269 0) p26269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h70 h72 h76 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s26269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4274 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1119 70),Z5203,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2115,(R Z5721 u102 102),Z2115,Z2115⟩,⟨(R u63 Z3037 63),Z7257,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4444,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨(R (R Z2345 u111 111) u125 125),Z5843,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3359,Z7423,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),Z4624,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,Z5413,Z1515,Z1515⟩,⟨(R u113 Z2538 113),(R Z6841 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3671,Z7667,Z3671,Z3671⟩⟩,⟨⟨Z960,(R Z5104 u90 90),Z960,Z960⟩,⟨Z1817,(R (R Z5551 u90 90) u102 102),Z1817,Z1817⟩,⟨Z2768,(R Z7158 u108 108),Z2768,Z2768⟩,⟨Z3881,Z7774,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4314 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1183 24),Z5221,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2147,(R (R Z5753 u36 36) u102 102),Z2147,Z2147⟩,⟨(R u63 Z3125 63),Z7274,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5326,Z1398,Z1398⟩,⟨Z2362,(R Z6755 u68 68),Z2362,Z2362⟩,⟨Z3493,(R Z7463 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u70 Z706 70),Z4682,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1547 u90 90),Z5461,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2570 113),(R Z6865 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3733,(R Z7707 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z980,Z5136,Z980,Z980⟩,⟨(R Z1920 u102 102),(R Z5577 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2803 u102 102),Z7189,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨(R Z4152 u36 36),Z7816,(R Z4152 u36 36),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4356,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1273,(R Z5248 u36 36),Z1273,Z1273⟩,⟨Z2181,(R Z5772 u36 36),Z2181,Z2181⟩,⟨(R u128 Z3218 128),Z7290,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u76 Z496 76),Z4540,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1442 u90 90),(R Z5353 u36 36),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2398 u102 102),(R Z6776 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z761 15),Z5057,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5503,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z7041,Z2665,Z2665⟩,⟨Z3794,(R Z7726 u108 108),Z3794,Z3794⟩⟩,⟨⟨(R Z1020 u68 68),(R Z5153 u36 36),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2001,Z5640,Z2001,Z2001⟩,⟨(R u128 Z2902 128),Z7218,(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨Z4192,(R Z7845 u108 108),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z4402 u90 90),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1299,(R Z5272 u36 36),Z1299,Z1299⟩,⟨Z2243,(R Z5798 u102 102),Z2243,Z2243⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7352,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z4576 u36 36),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5378 u36 36),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u49 Z2514 49),(R Z6814 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3616,(R Z7626 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z888,(R Z5078 u36 36),Z888,Z888⟩,⟨(R Z1759 u102 102),(R (R Z5532 u36 36) u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2697,Z7107,Z2697,Z2697⟩,⟨Z3854,Z7753,Z3854,Z3854⟩⟩,⟨⟨Z1074,Z5184,Z1074,Z1074⟩,⟨(R u72 Z2063 72),(R Z5676 u102 102),(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨Z2981,Z7241,Z2981,Z2981⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4282,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1124 u88 88),Z5207,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2134,Z5728,Z2134,Z2134⟩,⟨Z3087,Z7261,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4460,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1367,Z5302,Z1367,Z1367⟩,⟨Z2350,Z5868,Z2350,Z2350⟩,⟨Z3417,Z7434,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R (R Z5422 u90 90) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R Z6845 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3682,Z7689,Z3682,Z3682⟩⟩,⟨⟨Z965,(R Z5109 u90 90),Z965,Z965⟩,⟨Z1856,(R (R Z5555 u90 90) u102 102),Z1856,Z1856⟩,⟨Z2775,(R Z7166 u108 108),Z2775,Z2775⟩,⟨Z4122,(R Z7789 u108 108),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1189 24),(R (R Z5226 u90 90) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2151,(R (R Z5757 u36 36) u102 102),Z2151,Z2151⟩,⟨(R u63 Z3138 63),(R Z7278 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4516 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,(R (R Z5330 u36 36) u90 90),Z1405,Z1405⟩,⟨Z2367,(R Z6760 u68 68),Z2367,Z2367⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩,⟨⟨(R Z720 u80 80),Z4696,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1551 u90 90),(R Z5465 u36 36),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2574 113),(R (R Z6874 u68 68) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3756,Z7711,Z3756,Z3756⟩⟩,⟨⟨Z984,Z5140,Z984,Z984⟩,⟨Z1927,(R Z5582 u90 90),Z1927,Z1927⟩,⟨(R u63 Z2815 63),Z7193,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z4164,(R Z7824 u108 108),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),(R Z5258 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2185 u108 108),(R Z5778 u36 36),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3222,Z7305,Z3222,Z3222⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨Z1465,Z5361,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3575,(R Z7592 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5061,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5507,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2679,(R Z7048 u108 108),Z2679,Z2679⟩,⟨Z3810,Z7730,Z3810,Z3810⟩⟩,⟨⟨Z1025,(R Z5158 u102 102),Z1025,Z1025⟩,⟨(R Z2025 u111 111),Z5655,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2921 49),Z7223,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4200 u90 90),Z7850,(R Z4200 u90 90),(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4412 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1303,(R Z5276 u36 36),Z1303,Z1303⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5803 u102 102),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u128 Z3316 128),Z7359,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R Z4588 u36 36),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1503,(R Z5384 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6826 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3633,Z7631,Z3633,Z3633⟩⟩,⟨⟨(R Z912 u90 90),Z5085,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1784,(R Z5537 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2706 49),Z7124,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3861,Z7758,Z3861,Z3861⟩⟩,⟨⟨(R u24 Z1078 24),Z5189,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u72 Z2075 72),(R (R Z5708 u36 36) u102 102),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2990,Z7245,Z2990,Z2990⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1135 24),(R Z5212 u36 36),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2138,Z5740,Z2138,Z2138⟩,⟨(R Z3094 u64 64),Z7266,(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4476 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,Z5309,Z1381,Z1381⟩,⟨Z2354,(R Z6731 u68 68),Z2354,Z2354⟩,⟨Z3452,(R Z7439 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z692 u6 6),Z4656,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z6855 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3696,Z7694,Z3696,Z3696⟩⟩,⟨⟨Z970,(R Z5113 u90 90),Z970,Z970⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5562 u90 90),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2783,Z7173,Z2783,Z2783⟩,⟨Z4132,Z7799,Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4336 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1197 24),(R Z5232 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2167,(R Z5764 u36 36),Z2167,Z2167⟩,⟨(R Z3199 u64 64),Z7282,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1415 u12 12),(R Z5335 u90 90),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2378,(R Z6764 u68 68),Z2378,Z2378⟩,⟨Z3524,Z7576,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5472 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6878 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3761,Z7716,Z3761,Z3761⟩⟩,⟨⟨(R u24 Z989 24),Z5145,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1935,(R Z5586 u90 90),Z1935,Z1935⟩,⟨(R u24 Z2863 24),(R Z7197 u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z4176,(R Z7833 u108 108),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4380 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1290,Z5264,Z1290,Z1290⟩,⟨Z2191,(R Z5784 u36 36),Z2191,Z2191⟩,⟨(R u63 Z3238 63),Z7335,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4556 u36 36) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,Z5367,Z1478,Z1478⟩,⟨Z2465,(R Z6791 u68 68),Z2465,Z2465⟩,⟨Z3589,Z7601,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5067,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,(R Z5521 u90 90),Z1712,Z1712⟩,⟨Z2689,Z7071,Z2689,Z2689⟩,⟨Z3823,Z7737,Z3823,Z3823⟩⟩,⟨⟨Z1051,(R Z5163 u102 102),Z1051,Z1051⟩,⟨Z2030,Z5661,Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z7227,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4416 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5281 u102 102),Z1307,Z1307⟩,⟨Z2317,(R Z5809 u102 102),Z2317,Z2317⟩,⟨Z3322,Z7384,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z621 15),(R Z4602 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,Z5397,Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z6833 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3641,(R Z7638 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z917,Z5090,Z917,Z917⟩,⟨Z1799,(R Z5541 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2733 113),Z7131,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3866,(R Z7762 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1085,Z5195,Z1085,Z1085⟩,⟨Z2084,(R Z5712 u36 36),Z2084,Z2084⟩,⟨Z3012,Z7249,Z3012,Z3012⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5217,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2142,Z5747,Z2142,Z2142⟩,⟨(R u128 Z3110 128),Z7270,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5313 u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2358,(R Z6749 u68 68),Z2358,Z2358⟩,⟨Z3460,Z7443,Z3460,Z3460⟩⟩,⟨⟨(R Z696 u6 6),Z4668,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1540,(R Z5455 u102 102),Z1540,Z1540⟩,⟨(R u49 Z2550 49),(R Z6860 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3704,Z7701,Z3704,Z3704⟩⟩,⟨⟨Z974,(R Z5128 u36 36),Z974,Z974⟩,⟨Z1894,(R Z5568 u90 90),Z1894,Z1894⟩,⟨Z2797,(R Z7183 u108 108),Z2797,Z2797⟩,⟨Z4142,(R Z7808 u108 108),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4346,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1235,(R Z5237 u36 36),Z1235,Z1235⟩,⟨Z2171,(R Z5768 u36 36),Z2171,Z2171⟩,⟨(R u128 Z3214 128),(R Z7286 u108 108),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4534,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5339 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2386,(R Z6769 u68 68),Z2386,Z2386⟩,⟨Z3550,Z7581,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z747 79),Z4720,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1629 u64 64),Z5484,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2623 113),(R Z6882 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3765,Z7722,Z3765,Z3765⟩⟩,⟨⟨Z1011,(R Z5149 u36 36),Z1011,Z1011⟩,⟨Z1977,(R Z5614 u36 36),Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z7201,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z4184,Z7840,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4394 u90 90),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1295,(R (R Z5268 u36 36) u102 102),Z1295,Z1295⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5788 u36 36),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7346,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4566 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u95 95),Z5372,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2478 u64 64),(R Z6809 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3596,Z7617,Z3596,Z3596⟩⟩,⟨⟨Z875,Z5072,Z875,Z875⟩,⟨(R Z1736 u36 36),(R Z5528 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2693,Z7098,Z2693,Z2693⟩,⟨Z3831,Z7745,Z3831,Z3831⟩⟩,⟨⟨Z1063,Z5177,Z1063,Z1063⟩,⟨Z2044,(R Z5669 u36 36),Z2044,Z2044⟩,⟨Z2965,Z7237,Z2965,Z2965⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z276 70) 72),Z4428,(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1311,Z5288,Z1311,Z1311⟩,⟨Z2339,(R Z5813 u102 102),Z2339,Z2339⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4610 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1511,Z5405,Z1511,Z1511⟩,⟨(R u113 Z2534 113),(R Z6837 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3649,Z7646,Z3649,Z3649⟩⟩,⟨⟨Z949,Z5099,Z949,Z949⟩,⟨Z1812,(R (R Z5547 u36 36) u90 90),Z1812,Z1812⟩,⟨Z2755,Z7137,Z2755,Z2755⟩,⟨Z3875,Z7767,Z3875,Z3875⟩⟩,⟨⟨Z1094,(R Z5199 u102 102),Z1094,Z1094⟩,⟨Z2107,(R Z5716 u36 36),Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z7253,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4276 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1120,Z5204,Z1120,Z1120⟩,⟨Z2116,(R Z5722 u102 102),Z2116,Z2116⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4448,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1363,Z5299,Z1363,Z1363⟩,⟨(R (R Z2347 u111 111) u125 125),Z5860,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3412,Z7427,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z5415,Z1516,Z1516⟩,⟨(R u113 Z2539 113),(R Z6842 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3672,(R Z7673 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z962,(R (R Z5105 u36 36) u90 90),Z962,Z962⟩,⟨Z1845,(R (R Z5552 u90 90) u102 102),Z1845,Z1845⟩,⟨Z2769,Z7159,Z2769,Z2769⟩,⟨Z3885,Z7775,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1184 24),(R Z5222 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2148,(R (R Z5754 u36 36) u102 102),Z2148,Z2148⟩,⟨(R u63 Z3126 63),Z7275,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5327 u90 90),Z1399,Z1399⟩,⟨Z2363,(R Z6756 u68 68),Z2363,Z2363⟩,⟨Z3495,Z7464,Z3495,Z3495⟩⟩,⟨⟨(R u70 Z714 70),Z4684,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1548 u90 90),Z5462,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2571 113),(R Z6867 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3735,Z7708,Z3735,Z3735⟩⟩,⟨⟨(R u24 Z981 24),Z5137,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1922 u102 102),(R Z5578 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2804 u102 102),Z7190,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨(R Z4154 u102 102),Z7817,(R Z4154 u102 102),(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨Z1274,(R Z5249 u102 102),Z1274,Z1274⟩,⟨Z2182,(R Z5773 u36 36),Z2182,Z2182⟩,⟨(R u128 Z3219 128),Z7291,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u76 Z498 76),Z4542,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1447,Z5356,Z1447,Z1447⟩,⟨(R Z2399 u102 102),(R Z6777 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3569,Z7587,Z3569,Z3569⟩⟩,⟨⟨(R u15 Z762 15),Z5058,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z7042,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3795,Z7727,Z3795,Z3795⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5154 u36 36),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2002,Z5650,Z2002,Z2002⟩,⟨(R (R Z2908 u88 88) u119 119),Z7220,(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩,⟨Z4194,(R Z7846 u108 108),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z4406 u90 90),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1300,(R Z5273 u36 36),Z1300,Z1300⟩,⟨Z2245,(R Z5800 u102 102),Z2245,Z2245⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7355,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R Z4580 u36 36),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1500,(R Z5379 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6815 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩,⟨⟨Z889,Z5081,Z889,Z889⟩,⟨(R Z1760 u102 102),(R (R Z5533 u90 90) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2698,Z7117,Z2698,Z2698⟩,⟨Z3858,(R Z7754 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z1075,Z5185,Z1075,Z1075⟩,⟨(R u72 Z2065 72),(R Z5678 u102 102),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2984,Z7242,Z2984,Z2984⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4288,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z5208 u90 90),Z1129,Z1129⟩,⟨Z2135,Z5729,Z2135,Z2135⟩,⟨Z3091,Z7262,Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4464,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1369,Z5304,Z1369,Z1369⟩,⟨Z2351,Z5869,Z2351,Z2351⟩,⟨Z3418,Z7435,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R Z5428 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z6846 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3684,Z7690,Z3684,Z3684⟩⟩,⟨⟨Z966,(R Z5110 u90 90),Z966,Z966⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5556 u90 90) u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2776,Z7168,Z2776,Z2776⟩,⟨Z4124,Z7792,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4330 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1191 24),(R Z5228 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2152,(R (R Z5758 u36 36) u102 102),Z2152,Z2152⟩,⟨(R u63 Z3140 63),Z7279,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4518 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5331 u90 90) u102 102),Z1407,Z1407⟩,⟨Z2368,(R Z6761 u68 68),Z2368,Z2368⟩,⟨Z3501,Z7486,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z726 15),Z4698,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1552 u90 90),(R Z5469 u36 36),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2575 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3758,Z7712,Z3758,Z3758⟩⟩,⟨⟨Z986,Z5142,Z986,Z986⟩,⟨Z1929,(R Z5583 u90 90),Z1929,Z1929⟩,⟨(R u63 Z2826 63),Z7194,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z4168,(R Z7825 u108 108),Z4168,Z4168⟩⟩⟩,⟨⟨⟨Z113,Z4366,Z113,Z113⟩,⟨(R Z1286 u90 90),(R Z5259 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),(R Z5779 u36 36),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3223,Z7320,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z531 15),Z4548,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R Z5363 u36 36),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6785 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3577,Z7593,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5062,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5511 u36 36) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,Z7050,Z2680,Z2680⟩,⟨Z3811,Z7731,Z3811,Z3811⟩⟩,⟨⟨Z1045,(R Z5159 u102 102),Z1045,Z1045⟩,⟨(R (R Z2027 u111 111) u119 119),Z5656,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u49 Z2929 49),Z7224,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z4204,Z7851,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4413 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1304,(R Z5277 u102 102),Z1304,Z1304⟩,⟨Z2295,(R Z5804 u102 102),Z2295,Z2295⟩,⟨Z3317,Z7360,Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4590 u102 102),Z618,Z618⟩,⟨Z1504,(R Z5386 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6829 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3635,Z7632,Z3635,Z3635⟩⟩,⟨⟨Z913,Z5086,Z913,Z913⟩,⟨(R Z1787 u36 36),(R Z5538 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z7125,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3862,(R Z7759 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R u24 Z1080 24),Z5192,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u72 Z2076 72),(R Z5709 u36 36),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2997,Z7246,Z2997,Z2997⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R Z5213 u102 102),Z1141,Z1141⟩,⟨Z2139,Z5743,Z2139,Z2139⟩,⟨(R Z3096 u64 64),(R Z7267 u108 108),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4478 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1388 u95 95),Z5310,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2355,(R Z6735 u68 68),Z2355,Z2355⟩,⟨Z3454,Z7440,Z3454,Z3454⟩⟩,⟨⟨(R Z693 u6 6),Z4660,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1534,(R Z5444 u36 36),Z1534,Z1534⟩,⟨(R u49 Z2547 49),(R Z6856 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3697,Z7695,Z3697,Z3697⟩⟩,⟨⟨(R u24 Z971 24),(R Z5114 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5563 u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2788,Z7176,Z2788,Z2788⟩,⟨(R Z4134 u90 90),(R Z7803 u108 108),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4338,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1200 24),(R Z5233 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2168,(R Z5765 u36 36),Z2168,Z2168⟩,⟨(R Z3200 u64 64),(R Z7283 u108 108),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1425,(R Z5336 u90 90),Z1425,Z1425⟩,⟨Z2380,(R Z6766 u68 68),Z2380,Z2380⟩,⟨Z3525,Z7577,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),Z4710,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5477 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6879 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3762,Z7717,Z3762,Z3762⟩⟩,⟨⟨Z998,Z5146,Z998,Z998⟩,⟨Z1941,(R Z5598 u36 36),Z1941,Z1941⟩,⟨(R u24 Z2872 24),Z7198,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z4178,(R Z7835 u108 108),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4384 u36 36) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,Z5265,Z1292,Z1292⟩,⟨Z2192,(R Z5785 u36 36),Z2192,Z2192⟩,⟨(R (R u63 Z3247 63) u64 64),Z7337,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4560 u36 36),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5369,Z1479,Z1479⟩,⟨(R Z2475 u64 64),(R Z6792 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,Z7602,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5069,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1733 u36 36),(R (R Z5522 u36 36) u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2690,Z7080,Z2690,Z2690⟩,⟨Z3827,Z7740,Z3827,Z3827⟩⟩,⟨⟨Z1052,(R Z5164 u102 102),Z1052,Z1052⟩,⟨Z2032,Z5662,Z2032,Z2032⟩,⟨(R u113 Z2947 113),Z7231,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4418 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,(R Z5282 u102 102),Z1308,Z1308⟩,⟨Z2318,(R Z5810 u102 102),Z2318,Z2318⟩,⟨Z3324,(R Z7388 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z4604 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,Z5399,Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3642,Z7640,Z3642,Z3642⟩⟩,⟨⟨Z922,Z5091,Z922,Z922⟩,⟨Z1800,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z7132 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3868,Z7763,Z3868,Z3868⟩⟩,⟨⟨(R u24 Z1087 24),Z5196,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2087,(R Z5713 u36 36),Z2087,Z2087⟩,⟨(R Z3013 u90 90),Z7250,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5218,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2144,Z5748,Z2144,Z2144⟩,⟨Z3112,Z7271,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),Z4498,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5316,Z1394,Z1394⟩,⟨Z2359,(R Z6751 u68 68),Z2359,Z2359⟩,⟨Z3465,(R Z7448 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z697 u6 6),Z4672,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1541,Z5456,Z1541,Z1541⟩,⟨(R u49 Z2551 49),(R Z6861 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3718,Z7703,Z3718,Z3718⟩⟩,⟨⟨(R u24 Z975 24),(R Z5129 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1897,(R Z5573 u90 90),Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z7184,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z4144,(R Z7810 u108 108),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4348,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1236,Z5243,Z1236,Z1236⟩,⟨Z2172,(R Z5769 u36 36),Z2172,Z2172⟩,⟨(R u128 Z3215 128),Z7287,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z484,Z4536,Z484,Z484⟩,⟨(R u76 Z1437 76),Z5341,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2387,(R Z6771 u68 68),Z2387,Z2387⟩,⟨Z3553,(R Z7583 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u128 Z1645 128),Z5485,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2624 113),(R Z6883 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3767,(R Z7723 u108 108),Z3767,Z3767⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z5150 u36 36),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1978,(R Z5615 u36 36),Z1978,Z1978⟩,⟨(R u128 Z2896 128),Z7215,(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨Z4186,Z7841,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z4396 u90 90),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1296,(R Z5269 u36 36),Z1296,Z1296⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z5792 u102 102),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7348 u108 108),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4568 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5373 u36 36) u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2479 u64 64),(R Z6810 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,(R Z7618 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z5074 u90 90),Z885,Z885⟩,⟨Z1737,(R Z5529 u90 90),Z1737,Z1737⟩,⟨Z2694,(R Z7102 u108 108),Z2694,Z2694⟩,⟨Z3841,Z7746,Z3841,Z3841⟩⟩,⟨⟨Z1064,Z5178,Z1064,Z1064⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5670 u36 36),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2969,Z7238,Z2969,Z2969⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R Z4432 u36 36),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1341,Z5289,Z1341,Z1341⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z5814 u102 102),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3353,Z7393,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z645 79),(R Z4612 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z5406,Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R Z6838 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3651,(R Z7647 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z950,Z5101,Z950,Z950⟩,⟨Z1813,(R (R Z5548 u36 36) u90 90),Z1813,Z1813⟩,⟨Z2756,Z7141,Z2756,Z2756⟩,⟨Z3878,Z7768,Z3878,Z3878⟩⟩,⟨⟨(R u70 Z1108 70),Z5200,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2108,(R Z5717 u102 102),Z2108,Z2108⟩,⟨(R Z3017 u90 90),Z7254,(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4278 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1121 70),Z5205,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2125,(R Z5723 u102 102),Z2125,Z2125⟩,⟨Z3085,Z7259,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4456,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1364,Z5300,Z1364,Z1364⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨Z3413,Z7432,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R Z5420 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2540 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3674,Z7674,Z3674,Z3674⟩⟩,⟨⟨Z963,(R (R Z5106 u90 90) u102 102),Z963,Z963⟩,⟨Z1847,(R (R Z5553 u90 90) u102 102),Z1847,Z1847⟩,⟨Z2770,Z7162,Z2770,Z2770⟩,⟨Z3886,Z7778,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1186 24),(R Z5224 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2149,(R (R Z5755 u36 36) u102 102),Z2149,Z2149⟩,⟨(R u63 Z3127 63),Z7276,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5328 u90 90),Z1401,Z1401⟩,⟨Z2364,(R Z6758 u68 68),Z2364,Z2364⟩,⟨Z3496,Z7472,Z3496,Z3496⟩⟩,⟨⟨(R u70 Z715 70),Z4688,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1549 u90 90),Z5463,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),(R Z6870 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3738,Z7709,Z3738,Z3738⟩⟩,⟨⟨(R u24 Z982 24),(R Z5138 u36 36),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1925,(R Z5579 u90 90),Z1925,Z1925⟩,⟨(R Z2805 u102 102),Z7191,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨(R Z4156 u102 102),Z7819,(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4360,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1282 u90 90),Z5254,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),(R Z5775 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3220,Z7292,Z3220,Z3220⟩⟩,⟨⟨(R u76 Z500 76),Z4543,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1452,Z5359,Z1452,Z1452⟩,⟨(R Z2400 u102 102),(R Z6778 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z768 15),(R Z5059 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z7043,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3799,Z7728,Z3799,Z3799⟩⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R Z5155 u36 36),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2004,(R Z5653 u36 36),Z2004,Z2004⟩,⟨Z2912,Z7221,Z2912,Z2912⟩,⟨Z4196,(R Z7847 u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4408 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R Z5274 u36 36),Z1301,Z1301⟩,⟨Z2248,(R Z5801 u102 102),Z2248,Z2248⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7356,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4582 u36 36),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1501,(R Z5380 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z6816 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,Z7628,Z3619,Z3619⟩⟩,⟨⟨Z903,Z5082,Z903,Z903⟩,⟨(R Z1761 u102 102),(R Z5534 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2699,Z7118,Z2699,Z2699⟩,⟨Z3859,Z7755,Z3859,Z3859⟩⟩,⟨⟨Z1076,Z5186,Z1076,Z1076⟩,⟨(R u72 Z2066 72),(R Z5679 u102 102),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2986,(R Z7243 u108 108),Z2986,Z2986⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1130 24),Z5210,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R Z3092 u64 64),Z7263,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z5307,Z1370,Z1370⟩,⟨Z2352,Z5871,Z2352,Z2352⟩,⟨Z3420,Z7436,Z3420,Z3420⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1528,(R Z5429 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2544 49),(R Z6847 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3686,(R Z7692 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z967,(R Z5111 u90 90),Z967,Z967⟩,⟨(R Z1867 u68 68),(R (R Z5557 u90 90) u102 102),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2778,Z7169,Z2778,Z2778⟩,⟨Z4126,Z7793,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4332 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1193 24),(R Z5229 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2153,(R (R Z5759 u36 36) u102 102),Z2153,Z2153⟩,⟨Z3177,Z7280,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R Z4520 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,(R Z5333 u90 90),Z1409,Z1409⟩,⟨Z2375,(R Z6762 u68 68),Z2375,Z2375⟩,⟨Z3505,Z7487,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5470 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3759,Z7714,Z3759,Z3759⟩⟩,⟨⟨(R u24 Z987 24),Z5143,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1930,(R Z5584 u90 90),Z1930,Z1930⟩,⟨Z2859,Z7195,Z2859,Z2859⟩,⟨Z4172,(R Z7826 u108 108),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4374 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨(R Z2188 u108 108),(R Z5781 u36 36),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3228 u125 125),Z7321,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4550,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R Z5364 u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6789 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3579,Z7594,Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5063 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5517 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2683,Z7051,Z2683,Z2683⟩,⟨Z3813,Z7732,Z3813,Z3813⟩⟩,⟨⟨Z1046,(R Z5160 u102 102),Z1046,Z1046⟩,⟨(R (R Z2028 u111 111) u119 119),Z5659,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u49 Z2932 49),Z7225,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4206,Z7852,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4414 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1305,(R Z5279 u102 102),Z1305,Z1305⟩,⟨Z2300,(R Z5806 u102 102),Z2300,Z2300⟩,⟨Z3318,Z7368,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),(R Z4596 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1505,(R Z5388 u102 102),Z1505,Z1505⟩,⟨(R u113 Z2528 113),(R Z6831 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3637,Z7633,Z3637,Z3637⟩⟩,⟨⟨(R Z914 u90 90),Z5087,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1788 u36 36),(R Z5539 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z7126,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3863,(R Z7760 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z1081,Z5193,Z1081,Z1081⟩,⟨(R Z2077 u102 102),(R Z5710 u36 36),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3003,Z7247,Z3003,Z3003⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z5214,Z1142,Z1142⟩,⟨Z2140,Z5744,Z2140,Z2140⟩,⟨(R Z3097 u64 64),Z7268,(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4482,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5311,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2356,(R Z6747 u68 68),Z2356,Z2356⟩,⟨Z3456,Z7441,Z3456,Z3456⟩⟩,⟨⟨Z694,Z4662,Z694,Z694⟩,⟨Z1535,Z5451,Z1535,Z1535⟩,⟨(R u49 Z2548 49),(R Z6857 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3699,Z7696,Z3699,Z3699⟩⟩,⟨⟨Z972,(R Z5117 u36 36),Z972,Z972⟩,⟨Z1873,(R Z5564 u90 90),Z1873,Z1873⟩,⟨Z2790,Z7177,Z2790,Z2790⟩,⟨(R Z4136 u90 90),Z7804,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),(R Z5234 u90 90),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2169,(R Z5766 u36 36),Z2169,Z2169⟩,⟨(R Z3201 u64 64),(R Z7284 u108 108),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z478,Z4530,Z478,Z478⟩,⟨(R u76 Z1426 76),(R Z5337 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2381,(R Z6767 u68 68),Z2381,Z2381⟩,⟨Z3546,Z7578,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z734 15),Z4712,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z5478 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R Z6880 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3763,Z7720,Z3763,Z3763⟩⟩,⟨⟨Z1000,Z5147,Z1000,Z1000⟩,⟨(R Z1948 u6 6),Z5606,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u24 Z2875 24),Z7199,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z4180,(R Z7836 u108 108),Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4386 u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1293,Z5266,Z1293,Z1293⟩,⟨Z2212,(R Z5786 u36 36),Z2212,Z2212⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7339,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4562 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z5370,Z1481,Z1481⟩,⟨Z2476,(R Z6807 u68 68),Z2476,Z2476⟩,⟨Z3593,Z7604,Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5070,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1734 u36 36),(R (R Z5523 u90 90) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2691,Z7096,Z2691,Z2691⟩,⟨Z3829,(R Z7743 u108 108),Z3829,Z3829⟩⟩,⟨⟨Z1057,Z5173,Z1057,Z1057⟩,⟨Z2033,(R (R Z5663 u36 36) u102 102),Z2033,Z2033⟩,⟨(R u113 Z2958 113),Z7235,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4420 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1309,(R Z5283 u102 102),Z1309,Z1309⟩,⟨Z2319,(R Z5811 u102 102),Z2319,Z2319⟩,⟨Z3345,(R Z7389 u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z630 15),(R Z4606 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1509,Z5401,Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R Z6835 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3644,Z7641,Z3644,Z3644⟩⟩,⟨⟨Z940,(R Z5092 u36 36),Z940,Z940⟩,⟨Z1801,(R (R Z5544 u36 36) u90 90),Z1801,Z1801⟩,⟨(R (R Z2750 u119 119) u125 125),Z7133,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,⟨Z3873,Z7765,Z3873,Z3873⟩⟩,⟨⟨(R u24 Z1089 24),Z5197,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2099,(R Z5714 u36 36),Z2099,Z2099⟩,⟨(R Z3014 u90 90),Z7251,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5219,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2145,Z5749,Z2145,Z2145⟩,⟨(R u128 Z3115 128),Z7272,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5317 u36 36),Z1395,Z1395⟩,⟨Z2360,(R Z6752 u68 68),Z2360,Z2360⟩,⟨Z3488,Z7450,Z3488,Z3488⟩⟩,⟨⟨(R u70 Z702 70),Z4676,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1542,Z5458,Z1542,Z1542⟩,⟨(R u113 Z2568 113),(R Z6862 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3722,Z7704,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z976 24),Z5134,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1911,(R Z5574 u90 90),Z1911,Z1911⟩,⟨Z2801,Z7185,Z2801,Z2801⟩,⟨Z4146,(R Z7811 u108 108),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1259,Z5245,Z1259,Z1259⟩,⟨Z2179,(R Z5770 u36 36),Z2179,Z2179⟩,⟨(R u128 Z3216 128),Z7288,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u76 Z486 76),Z4538,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),(R Z5342 u36 36),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2393,(R (R Z6774 u68 68) u108 108),Z2393,Z2393⟩,⟨Z3563,Z7584,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z751 79),Z4728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),Z5486,(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2636 113),Z7038,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3774,(R Z7724 u108 108),Z3774,Z3774⟩⟩,⟨⟨(R Z1018 u88 88),(R Z5151 u36 36),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1990,(R Z5619 u102 102),Z1990,Z1990⟩,⟨Z2897,Z7216,Z2897,Z2897⟩,⟨Z4188,Z7842,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4398 u90 90),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1297,(R Z5270 u36 36),Z1297,Z1297⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z5794 u102 102),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7350,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4572 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5375 u36 36),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u111 111),(R Z6812 u68 68),(R (R (R Z2502 u80 80) u108 108) u111 111),(R (R (R Z2502 u80 80) u108 108) u111 111)⟩,⟨Z3614,Z7619,Z3614,Z3614⟩⟩,⟨⟨Z886,Z5076,Z886,Z886⟩,⟨Z1752,(R Z5530 u90 90),Z1752,Z1752⟩,⟨Z2695,Z7104,Z2695,Z2695⟩,⟨Z3842,(R Z7749 u108 108),Z3842,Z3842⟩⟩,⟨⟨Z1070,Z5180,Z1070,Z1070⟩,⟨Z2061,(R Z5671 u36 36),Z2061,Z2061⟩,⟨Z2977,Z7239,Z2977,Z2977⟩,Z4224⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z4436 u102 102),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1343,Z5292,Z1343,Z1343⟩,⟨(R Z2343 u111 111),(R Z5816 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3355,Z7411,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z646 79),(R Z4616 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z5408,Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R Z6839 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3661,Z7648,Z3661,Z3661⟩⟩,⟨⟨Z951,(R Z5102 u90 90),Z951,Z951⟩,⟨Z1814,(R (R Z5549 u36 36) u90 90),Z1814,Z1814⟩,⟨Z2765,Z7144,Z2765,Z2765⟩,⟨Z3879,(R Z7771 u108 108),Z3879,Z3879⟩⟩,⟨⟨(R u70 Z1110 70),Z5201,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2110,(R Z5719 u102 102),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z7255,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4280 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1122 70),Z5206,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2133,(R Z5724 u102 102),Z2133,Z2133⟩,⟨Z3086,(R Z7260 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4458,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1366,Z5301,Z1366,Z1366⟩,⟨Z2349,Z5865,Z2349,Z2349⟩,⟨Z3415,Z7433,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,(R (R Z5421 u36 36) u90 90),Z1518,Z1518⟩,⟨Z2541,(R Z6844 u68 68),Z2541,Z2541⟩,⟨Z3680,Z7683,Z3680,Z3680⟩⟩,⟨⟨Z964,(R Z5107 u90 90),Z964,Z964⟩,⟨Z1850,(R (R Z5554 u90 90) u102 102),Z1850,Z1850⟩,⟨Z2773,(R Z7163 u108 108),Z2773,Z2773⟩,⟨Z3930,(R Z7787 u108 108),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1187 24),(R (R Z5225 u36 36) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2150,(R (R Z5756 u36 36) u102 102),Z2150,Z2150⟩,⟨(R u63 Z3128 63),Z7277,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4514 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R Z5329 u90 90),Z1403,Z1403⟩,⟨Z2366,(R (R Z6759 u68 68) u108 108),Z2366,Z2366⟩,⟨Z3498,(R Z7481 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u70 Z717 70),Z4692,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1550,(R (R Z5464 u36 36) u102 102),Z1550,Z1550⟩,⟨(R u113 Z2573 113),(R Z6873 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3739,Z7710,Z3739,Z3739⟩⟩,⟨⟨(R u24 Z983 24),(R Z5139 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1926,(R Z5581 u90 90),Z1926,Z1926⟩,⟨(R u63 Z2814 63),Z7192,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z4160,(R Z7823 u108 108),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4362,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1283 u90 90),Z5255,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),(R Z5777 u36 36),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3221,Z7296,Z3221,Z3221⟩⟩,⟨⟨(R Z510 u90 90),Z4544,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1464,Z5360,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6782 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3574,Z7590,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5060,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z7044,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3800,Z7729,Z3800,Z3800⟩⟩,⟨⟨Z1023,(R Z5156 u36 36),Z1023,Z1023⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5654 u102 102),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u49 Z2920 49),(R Z7222 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4198 u90 90),(R Z7848 u108 108),(R Z4198 u90 90),(R Z4198 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4410 u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1302,(R Z5275 u36 36),Z1302,Z1302⟩,⟨Z2254,(R Z5802 u102 102),Z2254,Z2254⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7357 u108 108),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R Z4584 u36 36),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1502,(R Z5381 u36 36),Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6817 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3620,Z7629,Z3620,Z3620⟩⟩,⟨⟨(R Z911 u90 90),Z5084,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1763 u102 102),(R Z5535 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,(R Z7123 u108 108),Z2700,Z2700⟩,⟨Z3860,Z7757,Z3860,Z3860⟩⟩,⟨⟨(R u24 Z1077 24),Z5188,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u72 Z2074 72),Z5704,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2989,Z7244,Z2989,Z2989⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1133 24),Z5211,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2137,Z5731,Z2137,Z2137⟩,⟨(R Z3093 u64 64),Z7264,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z4472,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2353,(R Z6549 u108 108),Z2353,Z2353⟩,⟨Z3451,Z7437,Z3451,Z3451⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨Z1529,(R Z5430 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2545 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3690,Z7693,Z3690,Z3690⟩⟩,⟨⟨Z969,(R Z5112 u90 90),Z969,Z969⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5558 u90 90) u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2781,Z7171,Z2781,Z2781⟩,⟨Z4130,Z7795,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4334 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1195 24),(R Z5231 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2156,(R (R Z5760 u36 36) u102 102),Z2156,Z2156⟩,⟨Z3195,Z7281,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R Z5334 u90 90),Z1412,Z1412⟩,⟨Z2377,(R Z6763 u68 68),Z2377,Z2377⟩,⟨Z3517,Z7567,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5471 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3760,Z7715,Z3760,Z3760⟩⟩,⟨⟨(R u24 Z988 24),Z5144,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1932,(R Z5585 u90 90),Z1932,Z1932⟩,⟨Z2860,Z7196,Z2860,Z2860⟩,⟨Z4175,Z7828,Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4378 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,Z5262,Z1289,Z1289⟩,⟨Z2189,(R Z5783 u36 36),Z2189,Z2189⟩,⟨(R u63 Z3237 63),Z7333,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4552,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5366,Z1471,Z1471⟩,⟨Z2454,(R Z6790 u68 68),Z2454,Z2454⟩,⟨Z3586,Z7596,Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5064 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2686,Z7052,Z2686,Z2686⟩,⟨Z3816,(R Z7736 u108 108),Z3816,Z3816⟩⟩,⟨⟨Z1048,(R Z5161 u102 102),Z1048,Z1048⟩,⟨(R (R Z2029 u111 111) u119 119),Z5660,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2935,Z7226,Z2935,Z2935⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4415 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1306,(R Z5280 u102 102),Z1306,Z1306⟩,⟨Z2312,(R Z5807 u102 102),Z2312,Z2312⟩,⟨Z3320,(R Z7378 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z620 15),(R Z4600 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1506,Z5395,Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R Z6832 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3639,Z7635,Z3639,Z3639⟩⟩,⟨⟨(R Z915 u90 90),(R Z5088 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1789 u36 36),(R Z5540 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z7127,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3864,(R Z7761 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z1083,(R Z5194 u90 90),Z1083,Z1083⟩,⟨Z2083,(R Z5711 u36 36),Z2083,Z2083⟩,⟨Z3008,Z7248,Z3008,Z3008⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4302,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z2141,Z5746,Z2141,Z2141⟩,⟨(R u128 Z3108 128),Z7269,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4488,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5312,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2357,(R Z6748 u68 68),Z2357,Z2357⟩,⟨Z3458,Z7442,Z3458,Z3458⟩⟩,⟨⟨(R Z695 u6 6),Z4664,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1536,(R Z5454 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2549 49),(R (R Z6858 u68 68) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3703,(R Z7700 u108 108),Z3703,Z3703⟩⟩,⟨⟨Z973,Z5127,Z973,Z973⟩,⟨Z1875,(R Z5566 u90 90),Z1875,Z1875⟩,⟨Z2794,Z7181,Z2794,Z2794⟩,⟨Z4140,Z7807,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4344,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 (R Z1207 u8 8) 24),Z5236,(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨Z2170,(R Z5767 u36 36),Z2170,Z2170⟩,⟨(R Z3203 u64 64),(R Z7285 u108 108),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R Z481 u12 12),Z4532,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),(R Z5338 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2384,(R Z6768 u68 68),Z2384,Z2384⟩,⟨Z3547,Z7580,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5479 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),(R Z6881 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3764,Z7721,Z3764,Z3764⟩⟩,⟨⟨Z1005,(R (R Z5148 u36 36) u102 102),Z1005,Z1005⟩,⟨(R Z1950 u6 6),(R Z5613 u36 36),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u24 Z2878 24),Z7200,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z4182,Z7839,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4388 u90 90) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1294,Z5267,Z1294,Z1294⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z5787 u36 36),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7343,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4564 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5371,Z1490,Z1490⟩,⟨(R Z2477 u64 64),(R Z6808 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,(R Z7613 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z864,Z5071,Z864,Z864⟩,⟨(R Z1735 u36 36),(R Z5525 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2692,Z7097,Z2692,Z2692⟩,⟨Z3830,Z7744,Z3830,Z3830⟩⟩,⟨⟨Z1058,Z5174,Z1058,Z1058⟩,⟨Z2038,(R Z5668 u36 36),Z2038,Z2038⟩,⟨(R (R Z2961 u123 123) u125 125),Z7236,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩,(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),Z4426,(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1310,(R Z5284 u102 102),Z1310,Z1310⟩,⟨Z2326,(R Z5812 u102 102),Z2326,Z2326⟩,⟨Z3351,(R Z7390 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z632 15),(R Z4608 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6836 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3647,Z7642,Z3647,Z3647⟩⟩,⟨⟨Z948,Z5098,Z948,Z948⟩,⟨Z1809,(R (R Z5545 u36 36) u90 90),Z1809,Z1809⟩,⟨Z2753,Z7136,Z2753,Z2753⟩,⟨Z3874,Z7766,Z3874,Z3874⟩⟩,⟨⟨(R u24 Z1091 24),(R Z5198 u36 36),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2105,(R Z5715 u36 36),Z2105,Z2105⟩,⟨(R Z3015 u90 90),(R Z7252 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5220,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2146,Z5750,Z2146,Z2146⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7273 u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),Z4502,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1396,Z5324,Z1396,Z1396⟩,⟨Z2361,(R Z6753 u68 68),Z2361,Z2361⟩,⟨Z3489,Z7451,Z3489,Z3489⟩⟩,⟨⟨(R u70 Z705 70),Z4680,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1546,Z5460,Z1546,Z1546⟩,⟨(R u113 Z2569 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3726,Z7705,Z3726,Z3726⟩⟩,⟨⟨(R u24 Z977 24),Z5135,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1919 u102 102),(R Z5576 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2802 u102 102),Z7186,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z4148,Z7813,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4354,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1260,Z5247,Z1260,Z1260⟩,⟨Z2180,(R Z5771 u36 36),Z2180,Z2180⟩,⟨(R u128 Z3217 128),Z7289,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u76 Z489 76),Z4539,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1440 76),Z5350,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2396 u102 102),(R Z6775 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3564,Z7585,Z3564,Z3564⟩⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z4732,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨Z2647,Z7040,Z2647,Z2647⟩,⟨Z3793,(R Z7725 u108 108),Z3793,Z3793⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z5152 u36 36),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1998,(R Z5621 u102 102),Z1998,Z1998⟩,⟨(R u128 Z2899 128),Z7217,(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨Z4190,(R Z7843 u108 108),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4400 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1298,(R Z5271 u36 36),Z1298,Z1298⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5797 u102 102),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7351,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4574 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5376 u36 36),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u49 Z2509 49),(R (R Z6813 u68 68) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3615,(R Z7623 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z887,Z5077,Z887,Z887⟩,⟨Z1753,(R Z5531 u90 90),Z1753,Z1753⟩,⟨Z2696,Z7106,Z2696,Z2696⟩,⟨Z3847,Z7752,Z3847,Z3847⟩⟩,⟨⟨Z1072,Z5183,Z1072,Z1072⟩,⟨Z2062,(R Z5674 u102 102),Z2062,Z2062⟩,⟨Z2978,Z7240,Z2978,Z2978⟩,Z4228⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z4440,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨(R (R Z2344 u111 111) u125 125),Z5835,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R Z4620 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,Z5412,Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R Z6840 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3663,Z7653,Z3663,Z3663⟩⟩,⟨⟨Z953,(R Z5103 u90 90),Z953,Z953⟩,⟨Z1815,(R (R Z5550 u36 36) u90 90),Z1815,Z1815⟩,⟨Z2767,Z7146,Z2767,Z2767⟩,⟨Z3880,Z7772,Z3880,Z3880⟩⟩,⟨⟨(R u70 Z1112 70),Z5202,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2112,(R Z5720 u102 102),Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z7256,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26269 ok26269)
