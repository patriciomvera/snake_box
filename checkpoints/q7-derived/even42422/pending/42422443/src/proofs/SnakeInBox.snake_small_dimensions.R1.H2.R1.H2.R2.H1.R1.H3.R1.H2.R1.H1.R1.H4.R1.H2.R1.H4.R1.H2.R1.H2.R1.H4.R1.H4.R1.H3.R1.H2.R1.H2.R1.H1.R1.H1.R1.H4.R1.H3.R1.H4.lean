import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s31017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 8560226106682844512324) (lf 57349)) (node (lf 88858040197222780681601030) (lf 8322285592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523106831) (lf 1117024657305698416) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 92918464454789) (lf 1116999922186387510) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461225) (lf 7084333443002902364200) (lf 4362461225) (lf 4362461225)) (node (lf 47834326425623) (lf 860278798225293332) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 7969840193544191967244) (lf 1007735) (lf 1007735))) (node (node (lf 114908697043081) (lf 756683910557270032) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772813337) (lf 927837187193028654) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564549) (lf 1099000916034355242) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 6936777503711955402790) (lf 3424537) (lf 3424537))) (node (node (lf 6107127819) (lf 8321728536) (lf 6107127819) (lf 6107127819)) (node (lf 1581247) (lf 8855301948771138011194) (lf 1581247) (lf 1581247)) (node (lf 1639378441399517284) (lf 1004413780866187334) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195211) (lf 9002857882564526833714) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 107214866432024) (lf 9003056061838852423768) (lf 1597575)) (node (lf 1384489) (lf 1116988373152940060) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 860285394489851912) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926621024313) (lf 9002812823478508863496) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10403029131) (lf 1597536) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1004418175557320724) (lf 16711885015) (lf 16711885015)) (node (lf 1958111) (lf 6789167512429386874900) (lf 1958111) (lf 1958111))) (node (node (lf 12013707411) (lf 963849490866274320) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1080963973643681844) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577798375) (lf 1099000916571226162) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 8560172046994641551398) (lf 3211559) (lf 3211559))) (node (node (lf 10478020867438799912972) (lf 1080959575597105176) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 614467) (lf 12885688384) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 1044957722653294666) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 7674692312553558081592) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1220741) (lf 107214866432028) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 100062001020956) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 1004421473286946824) (lf 16309215443) (lf 16309215443)) (node (lf 136905641238713) (lf 909801898767892488) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940485) (lf 756683904919994384) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834773) (lf 819750793317351470) (lf 33538661834773) (lf 33538661834773)) (node (lf 12986944728738332016672) (lf 882810541465698342) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249018049) (lf 828743702544842772) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 105562780467216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665770) (lf 13825065012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282160193960349040680) (lf 1098983324787834936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391797) (lf 6936804527508742930474) (lf 3391797) (lf 3391797))) (node (node (lf 1237135) (lf 1116992771199516696) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 117661569302606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990771) (lf 1044953873624399960) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 7969903268128231079992) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 426019) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 786460) (lf 1548459) (lf 1548459)) (node (lf 2007257) (lf 882810539720867852) (lf 2007257) (lf 2007257)) (node (lf 8255332443) (lf 8560036924712169029644) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706439) (lf 837748699420655632) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 102266258800686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 1004406082405629994) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002920916466635718676) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 9150548910053085855760) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 1099000917242314812) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 8560262121186212380714) (lf 3440961) (lf 3440961))) (node (node (lf 6510092321) (lf 16107044888) (lf 6510092321) (lf 6510092321)) (node (lf 13893197963) (lf 16644014200) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 6789032397843495747592) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228021) (lf 882808888305942588) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 972885278900027460) (lf 548869)) (node (lf 88859811120685952352403462) (lf 783718697226534940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929465358) (lf 122608834625599) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 747672312182259720) (lf 16712130743) (lf 16712130743))) (node (node (lf 92368641532038) (lf 107214866694202) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583834159) (lf 8855220874082240544808) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571270) (lf 1004400583371014164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 882782500026875916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7674566190327676371080) (lf 95667175669776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 9150548926545760272430) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547845) (lf 882810542271004722) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 6936804525309719674918) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 864783491727163416) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 972886383981690950) (lf 7449927727) (lf 7449927727)) (node (lf 3457359) (lf 891810590002561074) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 117660831105048) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 105557411659804) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 860290892048072712) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 7674674271766769500168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7453250302387237781643) (lf 16644595832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319406406267060242) (lf 105564391079976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 67626072694811) (lf 1044957719029415956) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 9002776801278559600660) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 79173159125008) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 927843783054671924) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040911015) (lf 1004410481391730744) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 8560199068592405823526) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 102258474123288) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 1004418179583852624) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490139) (lf 846777892263657528) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 6442737692) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 12482723868) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089988771729391762) (lf 122604674187272) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956054201) (lf 8560262102494514708488) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3154255887) (lf 837748699420622864) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 927837185984856110) (lf 64325524332597) (lf 64325524332597)) (node (lf 843877) (lf 1004417077253636134) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 9150449830861283524624) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 16107044916) (lf 103916399648923) (lf 103916399648923)) (node (lf 136905372803303) (lf 1004411581171810364) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 7969822195638356869162) (lf 3408183) (lf 3408183))) (node (node (lf 1826959) (lf 1080966172666970136) (lf 1826959) (lf 1826959)) (node (lf 127008023044231) (lf 13825441870) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255332435) (lf 118754504335448) (lf 8255332435) (lf 8255332435)) (node (lf 3228009) (lf 7969930289725995352120) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 113262784528436) (lf 1122313) (lf 1122313)) (node (lf 12617859212) (lf 963883575726948380) (lf 12617859212) (lf 12617859212)) (node (lf 16443449493) (lf 909832137485139980) (lf 16443449493) (lf 16443449493)) (node (lf 138004951548090) (lf 7969759128750899150860) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 9346855575561) (lf 1080943082922541072) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 837765196524503086) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 1004411579963850794) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 945837292856688660) (lf 3244301) (lf 3244301))) (node (node (lf 84626873552489231146975240) (lf 1116971880478933008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 117659958689846) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 1004413780731969604) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1098971775352274986) (lf 3178821) (lf 3178821))) (node (node (lf 352291) (lf 113256140750872) (lf 352291) (lf 352291)) (node (lf 14027415693) (lf 113258019946574) (lf 14027415693) (lf 14027415693)) (node (lf 68727597867061) (lf 630578721870413832) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375481) (lf 936852083834486844) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 79168327147536) (lf 8560262136579375169606) (lf 155659)) (node (lf 100616656707719) (lf 11274616860) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 127558314950719) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781943) (lf 7453250292487068925960) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812045835) (lf 12885450816) (lf 1812045835) (lf 1812045835)) (node (lf 7583637521) (lf 864783491727261736) (lf 7583637521) (lf 7583637521)) (node (lf 9076798001593970114710) (lf 860290892853379092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 9003056020057410568204) (lf 2105567) (lf 2105567))) (node (node (lf 936836693155217544) (lf 8855220860888101011472) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953542185) (lf 9150666020136072118318) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449944167) (lf 936853737799548978) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 7969822193439333613606) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025421) (lf 95661001654296) (lf 33537051025421) (lf 33537051025421)) (node (lf 141300197728441) (lf 1116994970223067194) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194343) (lf 108864469827654) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 7969939293626715226162) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409392645) (lf 8321785880) (lf 1409392645) (lf 1409392645)) (node (lf 7046897705) (lf 6442876956) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 9002839845076273135624) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887580933094851559428) (lf 1117010363385823267) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102266796662930) (lf 113260972589096) (lf 102266796662930) (lf 102266796662930)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521))) (node (node (lf 1220629) (lf 8855256889685120040976) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1080966172666970164) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266164902) (lf 1004417078461595704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 972868786225610790) (lf 3178801) (lf 3178801))) (node (node (lf 1319063) (lf 117653515960344) (lf 1319063) (lf 1319063)) (node (lf 178125514752004) (lf 105559559454784) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584161873) (lf 114362027966544) (lf 7584161873) (lf 7584161873)) (node (lf 3408225) (lf 7969876246530466807864) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 13087244316) (lf 4764917767) (lf 4764917767)) (node (lf 10994736874783047434250) (lf 12885426204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564352149) (lf 1004384090159480844) (lf 14564352149) (lf 14564352149)) (node (lf 9445854497302812229816) (lf 9003056017858387312648) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301985295) (lf 79170877194256) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966136882) (lf 6863008546213539004462) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 843843) (lf 1044957720237375526) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 846758101054357524) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 9664462864) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 1080977167783411764) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789388457) (lf 1004418178241675324) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 7453367404769078444074) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 105559559241752) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846332147) (lf 127556167499880) (lf 16846332147) (lf 16846332147)) (node (lf 3195245) (lf 945857084065988664) (lf 3195245) (lf 3195245)))) (node (node (node (lf 22541666230281) (lf 131948912074804) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468967) (lf 136347495694364) (lf 7449468967) (lf 7449468967)) (node (lf 16443285653) (lf 972882532268441612) (lf 16443285653) (lf 16443285653)) (node (lf 114852675792889672658419772) (lf 6936804511016068513804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1140957193) (lf 756683905725431824) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 1004418177033715754) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 1044916484659019796) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 1116971880747565072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810909) (lf 12214829110) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250155) (lf 1004421477313478724) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 7969822200036403380274) (lf 3293509) (lf 3293509))) (node (node (lf 1876101) (lf 1080981565829988376) (lf 1876101) (lf 1876101)) (node (lf 1712325) (lf 1080981565830070358) (lf 1712325) (lf 1712325)) (node (lf 13724936101522781798452) (lf 7231790284410349322248) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506553) (lf 1044938474891575356) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 3489947672) (lf 972891875969794128) (lf 1204357)) (node (lf 1035927981531660455) (lf 864786790262095900) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125265038) (lf 860278797419986952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306077785) (lf 6789203534629336137736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5033287691) (lf 13826023502) (lf 5033287691) (lf 5033287691)) (node (lf 1369155862459121680) (lf 92367298658344) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 66526426882073) (lf 1004410478975811604) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056415) (lf 7231871355800711905300) (lf 2056415) (lf 2056415))) (node (node (lf 3422773267) (lf 837748699420852240) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119913) (lf 864791188308672564) (lf 66524279119913) (lf 66524279119913)) (node (lf 7449927719) (lf 1044957721042681906) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 8560136018197622521894) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 11677319192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 1080966173472718906) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943791) (lf 1004418179181199434) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 1098976173398786098) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122437) (lf 3489947676) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 864791188308672540) (lf 11342766217) (lf 11342766217)) (node (lf 12470512453668972421186) (lf 936853734980976648) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775456441) (lf 7674728314962298044424) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1206980094170578948) (lf 13087244384) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089973376620322962) (lf 136350717116456) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7453313349478921994260) (lf 8657969249) (lf 8657969249))) (node (node (lf 29139004497941) (lf 837748701971038224) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 105559559241780) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500754985) (lf 1004421476508172344) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326257) (lf 1098969576329019430) (lf 3326257) (lf 3326257))) (node (node (lf 1269911) (lf 864791188308672536) (lf 1269911) (lf 1269911)) (node (lf 1613957) (lf 105561438552128) (lf 1613957) (lf 1613957)) (node (lf 140753663541480) (lf 1004421478253002834) (lf 140753663541480) (lf 140753663541480)) (node (lf 3514795) (lf 7453376419664914595896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 1116998268757737500) (lf 15772016811) (lf 15772016811)) (node (lf 16443400389) (lf 1004400582834143244) (lf 16443400389) (lf 16443400389)) (node (lf 8389615731) (lf 666609717912698892) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892722831) (lf 79173158895632) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 819750796135940142) (lf 31339772796967) (lf 31339772796967)) (node (lf 942147) (lf 1099000915765919782) (lf 942147) (lf 942147)) (node (lf 3178761) (lf 9002893894868871446548) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 8855364976076177129488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 131948912312372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1080992019110461608) (lf 1044957721713770556) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522875) (lf 7453376411968333201450) (lf 3522875) (lf 3522875))) (node (node (lf 4362346521) (lf 13825064984) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 16643981408) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 134153237332076) (lf 16577880243) (lf 16577880243)) (node (lf 3211631) (lf 1044936275868319800) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740061028098481635332) (lf 13087719478) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260774) (lf 136347764326428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254355) (lf 105012756578316) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025498824900668) (lf 7969822179145682452492) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5436088337) (lf 92368640737296) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 11677728814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1044957720505810986) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 7453250308979743342630) (lf 3293461) (lf 3293461))) (node (node (lf 1946378251) (lf 229400) (lf 1946378251) (lf 1946378251)) (node (lf 532543) (lf 100063880413238) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 122608700719172) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 7231970451485188653106) (lf 3227975) (lf 3227975))) (node (node (lf 30239724199943) (lf 136347495645208) (lf 30239724199943) (lf 30239724199943)) (node (lf 114362766885004) (lf 136347495694426) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543)) (node (lf 3375485) (lf 7969885260326791331908) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 936856481880997956) (lf 90117)) (node (lf 88859811120685952419553314) (lf 1117024657037197336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 122604673818632) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 7674593206973476683784) (lf 16712130803) (lf 16712130803))) (node (node (lf 756683911430455428) (lf 107214598537270) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154452497) (lf 95668786282536) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215052822) (lf 1004393986301149204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007727) (lf 846753703007846412) (lf 1007727) (lf 1007727))) (node (node (lf 114909770817677) (lf 783705503489703952) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136309) (lf 9150512897748741242926) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443580645) (lf 860288695843356722) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 8560090982201348735014) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 783718697226534936) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 117660227125306) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868452) (lf 936857586962661446) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244363) (lf 7674728338052042227762) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 286744) (lf 1098997064119713880) (lf 1204363)) (node (lf 3825541159) (lf 95665833492508) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434513) (lf 1004400582565707784) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 6936804508817045258248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476770955) (lf 16107044899) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 7084387486198430908456) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644776150) (lf 972882532805312532) (lf 16644776150) (lf 16644776150)) (node (lf 1958079) (lf 6936741465019331723284) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 79170877423632) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 1116992771199516724) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257863) (lf 860290895269298232) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 882796793678037030) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 1116988373152940056) (lf 270359) (lf 270359)) (node (lf 680003) (lf 131954281152576) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 111063493083210) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 7748479288848530505784) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1613957) (lf 1597468) (lf 1613957) (lf 1613957)) (node (lf 12416524425) (lf 1080963973643681820) (lf 12416524425) (lf 12416524425)) (node (lf 14430134419) (lf 1044940126038065160) (lf 14430134419) (lf 14430134419)) (node (lf 136905641107641) (lf 7969930263337716285448) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1187981) (lf 783705503086870544) (lf 1187981) (lf 1187981)) (node (lf 64325524299827) (lf 837765192095268910) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450662432) (lf 1004410480183771174) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248952513) (lf 9002839851673342902292) (lf 17248952513) (lf 17248952513))) (node (node (lf 10000416900) (lf 7896071233846752313360) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 14362001460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196222757368004648) (lf 1099000916973879352) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424565) (lf 7231952432688632627242) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 12482723864) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 13825212494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 1044957723592818776) (lf 7852679251) (lf 7852679251)) (node (lf 3342691) (lf 909828287046959160) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 1597492) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 16107044892) (lf 1400973) (lf 1400973)) (node (lf 1777813) (lf 1004410478438940684) (lf 1777813) (lf 1777813)) (node (lf 8255135803) (lf 747674511205515276) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 864770297587531792) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 837765194645454894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 882810541734133802) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8560226080294565445652) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 79171280388112) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311931) (lf 8855301946572114755638) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449976939) (lf 891820491177246788) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 972870985248866346) (lf 3506497) (lf 3506497))) (node (node (lf 12953329809) (lf 16643981336) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576127045770) (lf 9150548944137946316878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 6936606350433440595976) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 7969885255928744820796) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 90119) (lf 3441023) (lf 9002983993249698086980) (lf 90119)) (node (lf 100617059377319) (lf 92362466721820) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 122609640030271) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 9002758780282980319240) (lf 16577880279) (lf 16577880279))) (node (node (lf 92368641532036) (lf 1116999922454822970) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583686673) (lf 9150368779262130241576) (lf 7583686673) (lf 7583686673)) (node (lf 8191327264458147414166) (lf 860288693830090772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 891789699281633292) (lf 2105595) (lf 2105595))) (node (node (lf 936828446616682632) (lf 7895990169053459496976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 95663954804782) (lf 31339772715033) (lf 31339772715033)) (node (lf 2007269) (lf 1004410480989077554) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 7231952430489609371686) (lf 3391773) (lf 3391773))) (node (node (lf 102264984453258) (lf 11274616856) (lf 102264984453258) (lf 102264984453258)) (node (lf 4362575929) (lf 12483264570) (lf 4362575929) (lf 4362575929)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 9002902918560800620594) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 13086965784) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 426012) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 1004406080123928584) (lf 14027448465) (lf 14027448465)) (node (lf 113643491687329514818043960) (lf 7969822176946659196936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1155085) (lf 1597564) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 8855301938875533361192) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765570287405265141786) (lf 105013293449236) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8658067577) (lf 7969795161945964691476) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 7084369458605781860368) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184553) (lf 963872580610506804) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577781959) (lf 891817741928415288) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 7969930279830390702118) (lf 3244331) (lf 3244331))) (node (node (lf 778263) (lf 105557411659800) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 963875879816708160) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 1004421478118785104) (lf 7584194665) (lf 7584194665)) (node (lf 3539291) (lf 9002857885863061717048) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 13087014940) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 102261024309276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1777875) (lf 1098983321566609416) (lf 1777875) (lf 1777875)) (node (lf 136904835801273) (lf 972852293551194120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5301739535) (lf 864770297587499024) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 95663954493486) (lf 64325255864341) (lf 64325255864341)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 7674692292762348781588) (lf 3195139) (lf 3195139))) (node (node (lf 3691175943) (lf 864770301614358544) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 16643981364) (lf 138001394393267) (lf 138001394393267)) (node (lf 132506789404841) (lf 1004413780195098684) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 828755797172748330) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 1116994970222805016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 14362034262) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255332403) (lf 122610042896472) (lf 8255332403) (lf 8255332403)) (node (lf 3309929) (lf 8560226100085774745656) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 117653515960355) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 113256140750876) (lf 1433647) (lf 1433647)) (node (lf 2007237) (lf 1004413776973873164) (lf 2007237) (lf 2007237)) (node (lf 68727732084845) (lf 6789203536828359393292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140973581) (lf 1116971880478375952) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 936853737262678058) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685))) (node (node (lf 84628054144109948558278664) (lf 79173159485456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221977629) (lf 12214599734) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181262891) (lf 1004417079266902084) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 6936804531906789441586) (lf 3195205) (lf 3195205))) (node (node (lf 417827) (lf 1117005965339246616) (lf 417827) (lf 417827)) (node (lf 1663173) (lf 9150666037728258162766) (lf 1663173) (lf 1663173)) (node (lf 13724936103172250681444) (lf 6124985639985762959368) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408249) (lf 8560262131081817030716) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047810576) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1080956277062172700) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 860264503768612872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 7969759126551875895304) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 13087801408) (lf 2885787659) (lf 2885787659)) (node (lf 7583834129) (lf 11274715176) (lf 7583834129) (lf 7583834129)) (node (lf 1777753) (lf 846758100181942292) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 1098955282677858316) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 9150368766067990708240) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 1080959576402952238) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986815079) (lf 1004418177570586674) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 819750793317302296) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118368) (lf 1080966172667281466) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194319) (lf 122608834936902) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 972875383295377458) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 8322048024) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 131948911951900) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 1004411577682149384) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554777) (lf 7969840191345168711688) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9887580933094851559428) (lf 136352529055834) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390700723) (lf 117659019165736) (lf 133053390700723) (lf 133053390700723)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 6936804515414115024916) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944596496403) (lf 9150404794865009737744) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475176) (lf 102262903357492) (lf 136351858475176) (lf 136351858475176)) (node (lf 1908841) (lf 1004418177973239864) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 9002983976757023670310) (lf 3211569) (lf 3211569))) (node (node (lf 1319055) (lf 6442876952) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 1116998268757950528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507192074449) (lf 122609506025552) (lf 132507192074449) (lf 132507192074449)) (node (lf 3440993) (lf 8560172056890246201400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 927847081589604380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728709) (lf 1004393985764278284) (lf 1728709) (lf 1728709)) (node (lf 9187586568371679461560) (lf 1098953083654602760) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731956875) (lf 79171279847440) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 843811) (lf 105014501408806) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 131951059927056) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 117654187327540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904835899561) (lf 972882535489667132) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 7674728333653995716650) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 1080969471201902616) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 786522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 127558314983528) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 8560262128882793775160) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79790579942186610048679940) (lf 8322048052) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 8322285596) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070428668052) (lf 1004421473555382284) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 14020102025499227619388) (lf 7231952416195958210572) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 44531361882121) (lf 6715371526736136437776) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 864786794288775214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768121016514) (lf 972882534281707562) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178773) (lf 9003056024455457079316) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107194376) (lf 92361661317144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559227) (lf 963870382258569270) (lf 12953559227) (lf 12953559227)) (node (lf 15772246187) (lf 1044942878508122180) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 8560118010396182773810) (lf 3342661) (lf 3342661))) (node (node (lf 15302197380) (lf 117656066375704) (lf 15302197380) (lf 15302197380)) (node (lf 14027366541) (lf 117656066457686) (lf 14027366541) (lf 14027366541)) (node (lf 16712114419) (lf 8559955857719852957704) (lf 16712114419) (lf 16712114419)) (node (lf 3539321) (lf 9003056046445689634876) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 4496719896) (lf 9002983999846767853648) (lf 1597573)) (node (lf 1035923583082487942) (lf 11677319196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 6936777487219280986120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (node (lf 1369155863667130384) (lf 7084369471799921393704) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 66526963769369) (lf 1004411578487455764) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023663) (lf 8560036929110215540756) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 864770297587728400) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 12214255668) (lf 66524279119897) (lf 66524279119897)) (node (lf 7986798631) (lf 122607492759602) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 846767996659007526) (lf 3490079) (lf 3490079))) (node (node (lf 10477894764999764770828) (lf 927837185984806936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231119008) (lf 113262583201856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911055) (lf 972888583004946506) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 7231970454783723536440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 4496719900) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 12214255644) (lf 15637749927) (lf 15637749927)) (node (lf 12470404365078690807826) (lf 1004417075240370184) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283625) (lf 7969876220142187741192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206980094371930116) (lf 1117024657037197347) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 11275305000) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 7674674278363839266836) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139004465157) (lf 8855274904083629555728) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949035) (lf 1080969471201902644) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642281) (lf 1044957721445335096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 6789203553321033809962) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 12214255640) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (node (lf 132507124957392) (lf 1044957723190165586) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539297) (lf 7674737348549831868472) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 100059182432291) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 105561438289948) (lf 12550758539) (lf 12550758539)) (node (lf 14161584277) (lf 860288693293219852) (lf 14161584277) (lf 14161584277)) (node (lf 8389615723) (lf 9002677717688710758412) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222795) (lf 783705503086903312) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 8855256906177794457646) (lf 31339772698647) (lf 31339772698647)) (node (lf 942115) (lf 1004400584847409194) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 891794097328144404) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 9150512881256066826256) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 8322285620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117020816129425576) (lf 105015977803836) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 8560199070791429079082) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 14362001432) (lf 6509830169) (lf 6509830169)) (node (lf 58829979607051) (lf 1015904) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846315731) (lf 134155384815724) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 1098979471933669432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098951421958) (lf 927848737836482614) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071961176664260750) (lf 783718697629237288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 122604942622732) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056891) (lf 8560117989505461846028) (lf 1056891) (lf 1056891))) (node (node (lf 82209907356971112272592904) (lf 756683908678221840) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 105014769844266) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 8560054953404329705510) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 6442680344) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 9150666024534118629430) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260743) (lf 7969840214434912895026) (lf 3260743) (lf 3260743))) (node (node (lf 56628540203047) (lf 8322236440) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1117024657037197408) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479)) (node (lf 3391869) (lf 891820485607211076) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 9002947964452679057476) (lf 155653)) (node (lf 88859811084653856798556166) (lf 131949717749784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 122606687084582) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 7969741112153366380552) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174032212100) (lf 12482797626) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583686697) (lf 7895990182247599030312) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415303) (lf 860280997248581652) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 9002857861673805905932) (lf 1007711) (lf 1007711))) (node (node (lf 114909770817673) (lf 6715398548333900709904) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558569) (lf 963865984212058158) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241477) (lf 1004403883919212594) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 801732000385220646) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957988797898440714) (lf 92362466721816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564855) (lf 12483035194) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 1004417079401119814) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 882803390747803698) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 1597464) (lf 1099005860212736104) (lf 1597587)) (node (lf 2751782921) (lf 100059182432284) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 860288693024784392) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445950943320) (lf 7231952413996934955016) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 102265856147496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072694859) (lf 1004421474092253204) (lf 67626072694859) (lf 67626072694859)) (node (lf 1827007) (lf 7231889370199221420052) (lf 1827007) (lf 1827007))) (node (node (lf 12013723795) (lf 79171280076816) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 100063880069172) (lf 106115288719529) (lf 106115288719529)) (node (lf 15638257831) (lf 1004406083345154104) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 95665833492504) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 136352327729216) (lf 1614019) (lf 1614019)) (node (lf 62129856946281) (lf 122609103372362) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 7969840217733447778360) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 113262784528412) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 100063880069148) (lf 15637881001) (lf 15637881001)) (node (lf 16309182611) (lf 1044957718224109576) (lf 16309182611) (lf 16309182611)) (node (lf 141303956185305) (lf 8560226073697495678984) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155205) (lf 79168327057424) (lf 1155205) (lf 1155205)) (node (lf 64324987412501) (lf 864786790262145070) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450596896) (lf 1004411579695415334) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303889133760) (lf 7231970434992514236436) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1237015) (lf 864770299735310352) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 737332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044840) (lf 882810542942093372) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506485) (lf 7453313361573549899818) (lf 3506485) (lf 3506485))) (node (node (lf 1826967) (lf 102260621656088) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 118754504278079) (lf 7852679219) (lf 7852679219)) (node (lf 3178857) (lf 9002920936257845018680) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 113254932578339) (lf 13356032135) (lf 13356032135)) (node (lf 12684976269) (lf 16643981340) (lf 12684976269) (lf 12684976269)) (node (lf 16443449541) (lf 891817738975625228) (lf 16443449541) (lf 16443449541)) (node (lf 16846315707) (lf 6789167508031340363788) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 9663905808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 8855274920576303972398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 936830093601931284) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 1080943082923048976) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504349) (lf 9150449851752004452406) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255283307) (lf 1004411581708681284) (lf 8255283307) (lf 8255283307)) (node (lf 3522881) (lf 9002983978956046925866) (lf 3522881) (lf 3522881))) (node (node (lf 12886220944) (lf 1015832) (lf 12886220944) (lf 12886220944)) (node (lf 14027415749) (lf 113256140849230) (lf 14027415749) (lf 14027415749)) (node (lf 68727329415221) (lf 7969624018563054534664) (lf 68727329415221) (lf 68727329415221)) (node (lf 3309941) (lf 7969930291925018607676) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 1044942872938086468) (lf 155655)) (node (lf 96218610196615) (lf 837761893560287260) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 122610042732607) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880247) (lf 6789167505832317108232) (lf 16577880247) (lf 16577880247))) (node (node (lf 1138699) (lf 107214866972730) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 783718702461075496) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571222) (lf 1004403881905946644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 7969930265536739541004) (lf 2105591) (lf 2105591))) (node (node (lf 936836693155233932) (lf 783705506039840784) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136297) (lf 1116988373153349678) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165)) (node (lf 3440925) (lf 7453313359374526644262) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1080956277062172696) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 963872581281824826) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110620845065368920025317422) (lf 1044943978019749958) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211601) (lf 9002920932959310135346) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 13087014936) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 113254932578332) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 882810539452432392) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445145505848) (lf 8560117987306438590472) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15944059559947) (lf 1080977167783411747) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945163411) (lf 9150449844055423057960) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765696389844703002650) (lf 122605479493652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 100065222246416) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897448) (lf 102260621656116) (lf 105565532897448) (lf 105565532897448)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8560226090190170095654) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 426008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8855401031261475225664) (lf 1613893) (lf 1613893)) (node (lf 7584194641) (lf 1044949475577888848) (lf 7584194641) (lf 7584194641)) (node (lf 3318163) (lf 7453367412465659838520) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 131954482479132) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 1080966172666970140) (lf 1400875) (lf 1400875)) (node (lf 14564352197) (lf 1099000913752653832) (lf 14564352197) (lf 14564352197)) (node (lf 9445854497302812360920) (lf 9002983960264349253640) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5301723147) (lf 9663873040) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 1080959575597154350) (lf 64325524299797) (lf 64325524299797)) (node (lf 876647) (lf 1004421475300212774) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 7969840197942238478356) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 113259361976336) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 1015860) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835915945) (lf 1004417078730031164) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506487) (lf 9002839863767970807850) (lf 3506487) (lf 3506487))) (node (node (lf 1318945) (lf 12885426200) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 14362083414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7718199347) (lf 1098997069152944216) (lf 7718199347) (lf 7718199347)) (node (lf 3342697) (lf 936849884811231288) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666164743) (lf 13087014964) (lf 22541666164743) (lf 22541666164743)) (node (lf 3154468903) (lf 8322236444) (lf 3154468903) (lf 3154468903)) (node (lf 1613973) (lf 1004417075508805644) (lf 1613973) (lf 1613973)) (node (lf 70926889558125) (lf 801717706734059532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140973577) (lf 79173158928400) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 1004417077522071594) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 972858890620960788) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210772) (lf 9150666003643397701648) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311925) (lf 131953610063926) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 945863686705791044) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 7231952437086679138354) (lf 3227973) (lf 3227973))) (node (node (lf 1384581) (lf 113258019799064) (lf 1384581) (lf 1384581)) (node (lf 13624713357) (lf 1080977168588996686) (lf 13624713357) (lf 13624713357)) (node (lf 112434676557187077582389300) (lf 6789068426640514777096) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3424633) (lf 972880880853516348) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1098987168515063878) (lf 1106053)) (node (lf 127005875364007) (lf 95661001654300) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 1004379691844468744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 8560054936911655288840) (lf 2039929) (lf 2039929))) (node (node (lf 5033271307) (lf 1116998268757737507) (lf 5033271307) (lf 5033271307)) (node (lf 1369129474180055056) (lf 92365016956968) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 66526963769431) (lf 1004406080929234964) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 6789149498030877360148) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 783705508321542160) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1116988373421981742) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 972882534818578482) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 828753598149492774) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477261) (lf 837765192095219736) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231151800) (lf 102262903668794) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 9002983983354093436978) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630683653) (lf 13087244312) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 8321925148) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 909832137216704520) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554745) (lf 8560136001704948105224) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1206973497100812292) (lf 131948912312355) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133053122240658) (lf 11275075624) (lf 133053122240658) (lf 133053122240658)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7231952420594004721684) (lf 8658034785) (lf 8658034785))) (node (node (lf 29138736029715) (lf 819734305340571664) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261800) (lf 12885426228) (lf 136352328261800) (lf 136352328261800)) (node (lf 66528037642343) (lf 972878680487878712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 1044926380263669798) (lf 3244337) (lf 3244337))) (node (node (lf 1564833) (lf 131948911951896) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 1080969471202164800) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141303419314385) (lf 1099000918584492112) (lf 141303419314385) (lf 141303419314385)) (node (lf 3473761) (lf 882806689282687032) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 95661001654307) (lf 9597689991) (lf 9597689991)) (node (lf 12550791339) (lf 105559559241756) (lf 12550791339) (lf 12550791339)) (node (lf 2007251) (lf 860280996711710732) (lf 2007251) (lf 2007251)) (node (lf 9445854497302006923448) (lf 6789068428839538032652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9731956871) (lf 1080943082922508304) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 100067235512366) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 942187) (lf 122606687453222) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 136349106503696) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 6443188276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803241) (lf 1004421476776607804) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 7969876238833885413418) (lf 3440955) (lf 3440955))) (node (node (lf 6509830173) (lf 1116998268757737496) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 16107044954) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 1099005865245966440) (lf 16443662515) (lf 16443662515)) (node (lf 3309933) (lf 972878681830260792) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9739988966106397196292) (lf 13087244340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 1117024657037197340) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553852) (lf 7453313345080875483148) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5435957261) (lf 6862945479326081286160) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 113261375242286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1004421475568648234) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 1098959680724369428) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 95660598853656) (lf 1269787) (lf 1269787)) (node (lf 12886450362) (lf 100062001315894) (lf 12886450362) (lf 12886450362)) (node (lf 1126030764498567338) (lf 1044957722250641476) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162439) (lf 828760195219259442) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 6443188248) (lf 1368103) (lf 1368103)) (node (lf 1712269) (lf 9150666042126304673878) (lf 1712269) (lf 1712269)) (node (lf 16712114405) (lf 666607518889443336) (lf 16712114405) (lf 16712114405)) (node (lf 3187075) (lf 1098981670956924988) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 13086654488) (lf 9003056057440805912656) (lf 1138823)) (node (lf 1035927981128999046) (lf 95663954444316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712209) (lf 860280996443275272) (lf 1712209) (lf 1712209)) (node (lf 66528305946681) (lf 8560090965708674318344) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161132302352) (lf 100066832859176) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1549304248486510616) (lf 1004413777510744084) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023647) (lf 747678909252026388) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 9664102416) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 927841584031383604) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 1098976173398417458) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 7674728331454972461094) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962132) (lf 963865983540641816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 565315) (lf 117660629778496) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 1004421477716131914) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 7305757431078695960632) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000375941) (lf 13086654492) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 927841584031383580) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512451469747699730) (lf 1004418174752014344) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283609) (lf 8560172030501967134728) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731940491) (lf 131954482577520) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 9150666016837537234984) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 7969822183543728963604) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182728842672787832836) (lf 9150422809263519252496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67623924949019) (lf 1116998268757737524) (lf 67623924949019) (lf 67623924949019)) (node (lf 13282196226605860044900) (lf 105015709368376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 801734199408476202) (lf 3309875) (lf 3309875))) (node (node (lf 1564827) (lf 100062001020952) (lf 1564827) (lf 1564827)) (node (lf 56630687948871) (lf 1080969472007602240) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753663541456) (lf 122609640243282) (lf 140753663541456) (lf 140753663541456)) (node (lf 3162467) (lf 7969885253729721565240) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 107214597963828) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 13825064988) (lf 15772115115) (lf 15772115115)) (node (lf 16443400341) (lf 1004403881369075724) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 6789149493632830849036) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 79168327090192) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508519) (lf 9150404811357684154414) (lf 65424767508519) (lf 65424767508519)) (node (lf 106994141370981130044981282) (lf 1004403883382341674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 9002902902068126203924) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 963849491537641488) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 131949717749812) (lf 1548349) (lf 1548349)) (node (lf 1117024664621465768) (lf 122608163848252) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375425) (lf 909820590465564714) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 737304) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 136355548954736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 5460866824533992112136) (lf 16846315699) (lf 16846315699)) (node (lf 3482023) (lf 7674728343549600366652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061028098951421956) (lf 963877534855512118) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664227982) (lf 6715398561528040243240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 1098983321835044876) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056887) (lf 828739304498331660) (lf 1056887) (lf 1056887))) (node (node (lf 114908697059469) (lf 8855193839290336739344) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558581) (lf 136351119769646) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 122606955888682) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 765703203366191142) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 131948911755288) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1080963974449463350) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 1099000917779185732) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293511) (lf 8560136024794692288562) (lf 3293511) (lf 3293511))) (node (node (lf 56628003266567) (lf 131948912312344) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523139655) (lf 131949717749856) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 6936723444023752441864) (lf 8121147447) (lf 8121147447)) (node (lf 3416479) (lf 7674755369545411149892) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8560262135479863541828) (lf 286725)) (node (lf 88859811120682653817520134) (lf 136347764326424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556239) (lf 122608163479612) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130775) (lf 8560036922513145774088) (lf 16712130775) (lf 16712130775))) (node (node (lf 92368171745412) (lf 927848738104918074) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362461201) (lf 783718700582027304) (lf 4362461201) (lf 4362461201)) (node (lf 118211661586583) (lf 1004396185324437524) (lf 118211661586583) (lf 118211661586583)) (node (lf 974943) (lf 7674728317161321299980) (lf 974943) (lf 974943))) (node (node (lf 720655664502898824) (lf 7084333429808762830864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 8855401021365870575662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1908965) (lf 1004406082942500914) (lf 1908965) (lf 1908965)) (node (lf 3326235) (lf 9002812839971183280166) (lf 3326235) (lf 3326235))) (node (node (lf 12550627475) (lf 819747494782369816) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 9002893911361545863218) (lf 3359055) (lf 3359055)))) (node (node (node (lf 873778601320824964) (lf 113262784528408) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7046766631) (lf 102258474123292) (lf 7046766631) (lf 7046766631)) (node (lf 1513271052884099088) (lf 1004403881100640264) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 113643749955258445950943288) (lf 7453313342881852227592) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 8855274917277769089064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033349713947) (lf 1044940126843371540) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 765693307761541140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161207443) (lf 1080943082922737680) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 12482723892) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 891803992932794406) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 100059182432280) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 12885917760) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 1099000918181838922) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440987) (lf 8560136028093227171896) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1006706695) (lf 117660831105052) (lf 1006706695) (lf 1006706695)) (node (lf 15637749897) (lf 864793387331960860) (lf 15637749897) (lf 15637749897)) (node (lf 133605092909203) (lf 105012488142856) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956185273) (lf 936823496532164616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 819734300642705424) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 11677368366) (lf 33538930286613) (lf 33538930286613)) (node (lf 106390194929471083827036192) (lf 1004413778718703654) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162371) (lf 7305757411287486660628) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 8855301925681393827856) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 786484) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282196226605860028456) (lf 1004410481660166204) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 7674674290458467172394) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 102261024309272) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 136353267253326) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986896979) (lf 118760074477656) (lf 7986896979) (lf 7986896979)) (node (lf 3211625) (lf 7748569360841078079544) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 113254932701236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548429) (lf 1015836) (lf 1548429) (lf 1548429)) (node (lf 14564237461) (lf 1004411577950584844) (lf 14564237461) (lf 14564237461)) (node (lf 16846250171) (lf 7453250294686092181516) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 79171279880208) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9150422825756193669166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 891817740988891178) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 9002947938064399990804) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846089) (lf 1080943082923098128) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 113261912113206) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742795) (lf 909834889686761540) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 9003056036550084984874) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 113255738097688) (lf 319523) (lf 319523)) (node (lf 1712331) (lf 1117005965339394126) (lf 1712331) (lf 1712331)) (node (lf 68727597867109) (lf 8559919828922833928200) (lf 68727597867109) (lf 68727597867109)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3539327) (lf 1098986069003436100) (lf 286727)) (node (lf 127005338443943) (lf 864783491727163420) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 118760074371160) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 7231889363602151653384) (lf 16577781975) (lf 16577781975))) (node (node (lf 1006739467) (lf 12885426211) (lf 1006739467) (lf 1006739467)) (node (lf 7583834153) (lf 819747494782468136) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061472918) (lf 846758098034458644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 972854492574449676) (lf 2105583) (lf 2105583))) (node (node (lf 936836693155233928) (lf 783705506442493968) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136281) (lf 95665833902126) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 1004413779524010034) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 7674674288259443916838) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025429) (lf 1116985074618007576) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557171361) (lf 102261024571450) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194347) (lf 1044957722384859206) (lf 16175194347) (lf 16175194347)) (node (lf 3244369) (lf 9002947954557074407474) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 136352529055768) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 117653515960348) (lf 3825541129) (lf 3825541129)) (node (lf 131955422773392) (lf 1004410478170505224) (lf 131955422773392) (lf 131955422773392)) (node (lf 113643749955257345633878072) (lf 828737105475076104) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15944059559941) (lf 113262784905294) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 864783495753891880) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696389844702937114) (lf 1098983322371915796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067553) (lf 801722104780570644) (lf 8658067553) (lf 8658067553))) (node (node (lf 7748434236364146507923) (lf 819734303461523472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 102261024309300) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15503777959) (lf 1004413779926663224) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 8560262118987189125158) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 113254932578328) (lf 1319067) (lf 1319067)) (node (lf 178127595151426) (lf 9150548936441364922432) (lf 178127595151426) (lf 178127595151426)) (node (lf 8657969257) (lf 1044957723055947856) (lf 8657969257) (lf 8657969257)) (node (lf 3375457) (lf 7674728341350577111096) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617368583) (lf 136352529055772) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380318601250) (lf 102262903357468) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443449555) (lf 860268902083624972) (lf 16443449555) (lf 16443449555)) (node (lf 9445854497302812360888) (lf 1044909887589253128) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301723143) (lf 963849490866044944) (lf 5301723143) (lf 5301723143)) (node (lf 11363464596172608782356) (lf 95665833541678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 942183) (lf 1044940128051331110) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 8560136008302017871892) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 9664413712) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 113256140750900) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905372803301) (lf 945860937725395004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 7453331375972059414570) (lf 3522871) (lf 3522871))) (node (node (lf 2214830105) (lf 963875879145439256) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177349128326) (lf 131955757547606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577896691) (lf 1099000919121363032) (lf 16577896691) (lf 16577896691)) (node (lf 3178861) (lf 9002947957855609290808) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 131948911951907) (lf 13745036271621) (lf 13745036271621)) (node (lf 3154436111) (lf 131948912312348) (lf 3154436111) (lf 3154436111)) (node (lf 2007189) (lf 1004418175020449804) (lf 2007189) (lf 2007189)) (node (lf 68727329366077) (lf 9002812825677532119052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5435957263) (lf 6420223621556246741008) (lf 5435957263) (lf 5435957263)) (node (lf 135801968418983) (lf 8855301942174068244526) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 945860936517435434) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9002983966861419020308) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252196339615170568) (lf 1080943083728535568) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 136351656640566) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 7674674294856513683506) (lf 3260741) (lf 3260741))) (node (node (lf 1876137) (lf 117654187327512) (lf 1876137) (lf 1876137)) (node (lf 1663117) (lf 117654187360342) (lf 1663117) (lf 1663117)) (node (lf 13724918087124272316468) (lf 6936642379230459625480) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3449251) (lf 9002983988851651575868) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 13086457880) (lf 8560262142076933308496) (lf 1138821)) (node (lf 819750800968704134) (lf 819750793317302300) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621122665) (lf 765686710691774472) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2885804043) (lf 1116998268757762112) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667130408) (lf 1080956277062271016) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53332287348761) (lf 882810540257738772) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056431) (lf 6936723450620822208532) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 819734300642934800) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 837769590141796404) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047274535) (lf 1004421476105519154) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 9002839861568947552294) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 864786790262095896) (lf 33537050976269) (lf 33537050976269)) (node (lf 9445602264933595545760) (lf 9150666026733141884986) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943823) (lf 936859785985917002) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 9003056040948131495986) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 92361661374492) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 837769590141796380) (lf 12416524455) (lf 12416524455)) (node (lf 63228026183699) (lf 1004413776705437704) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775456473) (lf 846751503984590856) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1206980094371930122) (lf 136352529055840) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133053390676114) (lf 131952670539816) (lf 133053390676114) (lf 133053390676114)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 7305739396888977145876) (lf 8658034753) (lf 8658034753))) (node (node (lf 29139004465171) (lf 102264245534736) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 927847081589604404) (lf 1531963) (lf 1531963)) (node (lf 62129454243881) (lf 972882535221231672) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 9003056034351061729318) (lf 3309873) (lf 3309873))) (node (node (lf 1826977) (lf 136347495333912) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 1116998268757999680) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1153054011731804368) (lf 972892981051457618) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3490145) (lf 9002893914660080746552) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 95662008336430) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 1080969471201902620) (lf 11745452171) (lf 11745452171)) (node (lf 1728661) (lf 1004396184787566604) (lf 1728661) (lf 1728661)) (node (lf 9445854496202495295672) (lf 6936642381429482881036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11745239183) (lf 1116971880478343184) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 819750795733286958) (lf 1499191) (lf 1499191)) (node (lf 876611) (lf 1098983323579875366) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 882786898073387028) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 9664692240) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 131948912263220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117024664621465828) (lf 1044940129527726140) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 882798992701292586) (lf 3506491) (lf 3506491))) (node (node (lf 2214797329) (lf 105561438289944) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 16107044960) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 1099005867393450088) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 9002983986652628320312) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740061023700435124228) (lf 878304194132918326) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 131949717749788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 1044957718492545036) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 7674674273965792755724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957257) (lf 7084306408210998558736) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 11677679662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 1044940128319766570) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 6789167522324991524902) (lf 3277077) (lf 3277077))) (node (node (lf 1946378259) (lf 105557411463192) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 1080963973644025910) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 107764958199876) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 9002839868166017318962) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 131948912263192) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613965) (lf 131948912312410) (lf 1613965) (lf 1613965)) (node (lf 136355885498596) (lf 9002677715489687502856) (lf 136355885498596) (lf 136355885498596)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 107214597963800) (lf 1044953868054364248) (lf 1204359)) (node (lf 1035927981531652230) (lf 1080959575597105180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 1004396184519131144) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621024345) (lf 801715507710803976) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9597722763) (lf 737347) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667081232) (lf 8855256902879259574312) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1549304248956297240) (lf 1004417076045676564) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2023615) (lf 9002758786880050085908) (lf 2023615) (lf 2023615))) (node (node (lf 10403094675) (lf 927820693310439440) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 100062001020980) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040927463) (lf 1098976173398679602) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 7969876236634862157862) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962124) (lf 95663954444312) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 581699) (lf 12885639232) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 1044946177043005514) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 7453331383668640809016) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155205) (lf 107214597963804) (lf 1155205) (lf 1155205)) (node (lf 128105521160359) (lf 963870381587218460) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 972882532000006152) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641238745) (lf 882780301003620360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1155211) (lf 79166716444688) (lf 1155211) (lf 1155211)) (node (lf 64325255864371) (lf 1080956277868068904) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450662480) (lf 1004406082137194534) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 17249018097) (lf 8560117993903508357140) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182836929063844724740) (lf 837748703850086416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94902964506261946789871642) (lf 105561438289972) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 108807751488355205487820840) (lf 122607895412792) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375413) (lf 9002812842170206535722) (lf 3375413) (lf 3375413))) (node (node (lf 1826971) (lf 1080963973643681816) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 1116998269026631744) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663492304) (lf 1099000918718709842) (lf 140753663492304) (lf 140753663492304)) (node (lf 3195235) (lf 9002902921859335503928) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 107214866432052) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 14362001436) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1777861) (lf 1004406080392364044) (lf 1777861) (lf 1777861)) (node (lf 8389615675) (lf 7969741114352389636108) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 819734300642738192) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 819750798014988334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 860290894329774122) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 909808495837659156) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 8855401004873196158992) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117024664621449384) (lf 1098983325056270396) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408193) (lf 7969930282029413957674) (lf 3408193) (lf 3408193))) (node (node (lf 6509830161) (lf 786456) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 16107143280) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 6124949611188743929864) (lf 16309182643) (lf 16309182643)) (node (lf 3178869) (lf 7969876248729490063420) (lf 3178869) (lf 3178869)))) (node (node (node (lf 92918464454791) (lf 107214598307894) (lf 92918464454791) (lf 92918464454791)) (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1099000914021089292) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056879) (lf 9002839847275296391180) (lf 1056879) (lf 1056879))) (node (node (lf 114908697059465) (lf 9150341744470226436112) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813353) (lf 11677958190) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693637) (lf 1098983323848310826) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 6789203551122010554406) (lf 3408153) (lf 3408153))) (node (node (lf 6107127827) (lf 136347495137304) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 105565599039546) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 909835989198389318) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162443) (lf 846774593728774194) (lf 3162443) (lf 3162443))) (node (node (lf 56628540137479) (lf 136347495694360) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028331806791) (lf 136347764326496) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647)) (node (lf 3441021) (lf 7969930296323065118788) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p31017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26dc59e8b1906422c8a59ec307061e2cf24dbd031136e269c18489aaa1b701040a150d98d2a1a2c32a4e618466089473050d79c12089c72750d58d5a19ca822c3a10ad6411486943b380660eca869c1e9013a094a1dbc4ff0ad20e740f480930066094c84183b68ee31eb43b850d18a1a010c0f950cf8a1617da37cc7ad0df143363b986fb8eb61bea865c4e709d219a281cc52f2071432606b810ca18f1ac41c650c589661ae421284c4a187078c1cc50c1873a0ece27f83b2a0a713f482950bf8b8a045409f82a50de7044437950bd874e12f425d83d2a177059c0b18eb4a17318e432386a6a16f058c09f473b813a0942088c7f50e75042e08881b3021542d602081f2a1670a141478906a16304b422442e386fa0b8a857c02f076601d4856c6cd0ed542ae017802b1d0d42a601783b2a14b0e9c02f80e307a50ab6013903b055a0bd20cdc4b3098a066c84ec7b121231ff4385439b87021b04193839aa11b0e041cd508983c60442840c17d095d3f5e3b187b78f721eda7b8c03d20c6009a3e9c66303060d0a3cbc3830cce163c353477f8bbe04b415a477581ae1c9e0f181068dfb137485285808db70b1408a81408d9f147402983c48d9b1fdc36d46c98b2a16f2002c0050a0e3f4a26dc5671f81029601e8142800b0014715850d1f62136c0528fc1074213d47ea83b30eda1b3c3e986578ace41f2329c6570d1a194a26dc02f21210296052839d21210296052909089b31e5c40386fc814b13643b586cd0f1a02940028e2b09ca13841f183e707de0fec7ea8fc91cf203cc2d4842689b313d41d940a589ea14347d883af1faa1db436786e90ed21b243de87750e4e0014715850d1f620e740528e790056029c7a481e9011a008c2858fd70ad213648408fc91ee2423484444d9805603cc05a4005a122001426c8e7901463d2427a83af0ed21b24393850b1fae1dfc2e28f7109b61354002808d00464206271909c89b3142c7eb877f0b8a3dc426d84d909aa133c002808d004613d427183af0ed21b2439390811e9242761299085866e0ada840c03321391dfe7ea800509ea14347d883af0ed21b243bf8fc1014e02947a48e79006642021d7c39d075d1dfe2b380050a1a3ec41ce808d004600742858fd709ea1dfc3de83dd07f642ac7de851509ba42a484290531f4942ae27284df079d42160f481eb1e9242147b850a9873a13d43e986cf0eda0eba853c4dd214b1f3c3fa87bca1470fac7e04ebd8b521c7e2b3857c800b1c7c2858fd709ca00e47ea80270b5614347d88fd509ea428c73c826704c63e947a4866f0ad215ec3e787d30d921b3c39d876d073a41e48508ebd000a04847b850a3806642843b686cf0fa615fc2be866f0ad23e941308f48a1430e741db509f8ad215f2849c66f0afd411e01c80848e3f424c7ea871f1f4a14347d8803304ce39e238fc0591e22089c27a850b1fae011402c8f1100b63ef428a801f2126427c7a485690cde1c7c36490468e3f15a400181e709c61c7c393873b040e094c00282d7066e0ae47b8509fa12614347d8803304c639e2849d0931e920164788850d1f62016c7de8515073e011400f84f507661da4364877507860fec7ea81e70a163f5c27284e1213a159c1f18fc0a13b13d41d987690d921ef47ea84dd213217143378f71210a3e92849c0591e2214347d88fd500b63ef40f38515073e01142858fd709ea15a4849856903ce099c7d2866f0b56089c136857b040a426e81f87cea1330ecc2c090978eda42563f387d2a12739e404983b30ed21b24393826d04a142462868fb0a11f19bc2f85083a1061c9a846c3fb081e3ef428a804d07851b4636887e30be1422615081eb09ea139426f8d370b8a137428a85171f7a3c4403283d321120874845c61302ae0bd2844c2391c56421e07880b4a10b138c1a382b6a1071fd43b450819faa15a42868fb1073a141c7e983b320ff1db436787d320fb16ac2be507b803a005c04250798a0200d41db5077822e050283ac61302ae1232839c1d5035a130c38988070f5d1bde3ed86f68f4b06b43d287fd0e2941c63bf87f50dc918ee318863b0d4d41be0a485fb02e218b4836c7030f721fc2835c42920d3164c2de5067836606c413e869b05ed022e2ca827c8113022c00a80888c8b18dc32286a685d70bac2c1c061043915fe2c184cb0afd16fe83181428b7716ec34785bea0cb159c2c05063823e04740e55059a0b21c7a830c38704f5417e25e859f0835412600480032091105e25e84168efb1eb43be47858f0a1c9a82ec7f50efd416e3648774a097001c00085170409001600380050586412a82cc7f50f89415e3fa87268eef1ddc3c05055800e000c2b48250a0a719bc2c047938da21e4a828c0090002413e28a83c28f8f1b343e3504d847607ca825c3390b8a0a9a3bbc6cd0eed41262b383dca08f1f3c2c0504587ba410e36a872c8f0b1fd43e747218fee1c8213bc38704ed1b5636a8784a0831c843fb8728a07f1fd438f472b8fce1caa378c7dd0de140f60a88155004d40ee0a9814f004d0e661c08398a073019410e50378ea2201c3fc503582420ad2819c07f0102009a818d03120660c6c18189b8a06740c45b2830113a940c618a82fd06262702817c5b10b5a3f62816c1212057175415a4ff18b5a16c47f8502985120a4c48943b1873a0ec2813c1e10719) (ReplayFast.packedGroup 6 0x934134517183a245bc2c4c3690b1145be35784c4a2db0954345868f06b206ec8a8516ba2a21a5c1ac516982f6459e32f8344a2cb1f6c3af51638eb612b28b0c4c7224e05c2870c6b921c243128afc7c70fa1457604080c10215456e1c6913102e1456681d82f6a2af0344205417782ee06728a7d14f0921162632f817b06f61abc0ea84b30f5e1ec43a890910fb60d141a1819d033e19d43399045012615a42e281150afa1f3c82b81110e3a094415285ff0b121ef28aac665030e0abc1ad515381ae454612a9060a29f1dfc1ad4715a1221c528a6c3e307f1452e33a88038e22200a8a4c0590435451e10d82f8a28b149410d514382fa450632e84aea27f030c08647058e0a1eaa89ec0d720c144ee01c81f2a27342740cf51379fae131289ac5030ab544ce01c90b6a2631c0c3b1512b8b2a4182880c59f20c143a601c8086a1c319d486fc7db0f61431e3b887188e5f1cbc38d50bf808242de28381f2a1671b5c3d750af80aa015c0e550a98da61c6284cc1ad0f8142062809118a0e71abc261506f8b2a09e2833c7590f75413e09685df056d411633984fd0ce9409e0ea912a954307a488049b9a1be086a156c3850559203e2599072901b0e7484c480b870e43a2404c1eb217d066e0ea819a900f0e748574805893241ba3fec02d216d1fee01790e08fef027482247f593722a823f7c29121650de61bc90c68fcf0e74854473b8ad61cea3f1c6c30b791f7625a90808f7306d483347ad873e413a36dc0350db5093e0f4824e84a707a4129425183d20942262c4b309890f061cf83c0878b0e7c1e242e586fa0b92103c1e7040d080e0f38202840b079c102420183ce0802104c1e704110f761d083dc85c30df417042df86fa0b7a1a0c37b06810aa60f582a8854f07ac15347a986f2409a1c6c37907191d9e01a83b0887b0e8c21e43c3873e0f0a21cc3a3087110ee1d1843a895712d425544af896a12ba204c4b908111c4e3b387128ecb1d9c3b247598ece1d623a7c7670e9d1c163b38704835b1ee40d6470f8f721c3a3c5c7b90f151d6e3dc87a88e071ee438141858eb60612009c75b00251ce63ad87388ddf1d6c37746e38eb61b8a369c7ad0da51bb63d686ec8f131f743c447438fde1d0a3ccc7ef0f311f6e3fe87fa8ea71ff43a947418ffa1d023dec8070f791b5e40386d68f47201c3d14787900e1e1a3a8c8070ea11d1e40387468fb31f6c3f147a18fb61e823c7c7e70f1d1e0e3f387828e6b1f9c39a46e98fce1ba22c6c7f70b191e7e3fb879e8f1b1fdc3c647338fee1cca38ec7f50e391b1e3fa86c68f231fd43c84689901e1a223e1c8090d111f0640686888f7f202c34447bd900a1a222c6c7d90b1913763df84dc8e3b1ef426e471b8f86137238cc7c109b906b638d81ac8e2f1c640d647138e3a06b2383c71703591b5e38981ac830b1c1c0c240138dae004a369c6d300251b2e36580128d8f1b1c009470b83aa12cc26287b10ffa1c2c0bd819d0ff6197c33987af100e1d441628342867f0dec19f434386f60d0a1a2c37b068912b625a84ac890712dc241440d89721032205c4b908150f7e1d083de887f0e8c21f44c38966130a25fc4b3097d130625984c0a21f078488751038472440a862c1df2189434e2b590d2a193078c86450b18bbe42c283cc39d20f11f4e1bd87d28d9f0e7c367408b870e022a13cc38704f109fe1c3827e883712f420d43e387520f8a20ac4bd0829104e25e8412883312f420c42f3870a0bca17bc38505ed0be61c282f886b70e0c1ad435587060d521a9c38306a511261d5844887a30e9c1e8449189761242247c4bb091d123625d848c85e30e1417842f5870a0bd21e9c3a707a50f3e1d383ce87970e9c1e543cd874e0f32244c4bb0911122e25d848a872b0e041ca439787020e5a1c9c381072544461d39110a25f142c85a5075897641d2845c385211544b628185f68de7045415286f3028144ae25984c30f621ff4385837b02f641cc0cf80c70156041a894c16d224f1ecc380c7ef0e0109ee10b821d0a5209ea38ac7150359449601a90a0a247050486690a0a24313a42fb479b8f721e6a3a5c7ef0e95447e2ca85b8a23b065c6f4511b842e086400a84df03e544662f790a1222f1dc43f25115822a0ed2889c6f90fc94446032852f07a5036e06f80db004d443e25986bd098543de88790f713160c1c54e50f7863a43da887c9cd16c20c2c554510d83aa1eec0ce87118ece1c42263c4b3098d442e292855aa21316442c784f295371ecc3f6c7ef0fd926e64dc8a9b13120c244c34a9b86420c3c54d49b986460c3418f89b8a1ff38d46f381971be50ed61ce8035027e43341da4aa1954243fa883c3ab074a11ca882c3a90ae613ca1abc38306ad440e01c8059010544062b4809309ba09443e1872f8eb61cba550d101063a0c1c5505101955a0c2c5b250ff9382263c18289d4a1fb016410e50fb8a5a14a435342a583d60a92578c28b15e143e62b481e90df943de4dd8305139943d63e586e18f5a1b82879c3a70a460f3a878c52504310d661c18358a1df1aac2f4867284fb0e1c13e50ed89f6150a875c8ef11ee0a2447e50e984f2439e2ce859909e5127623b849ca1cb07a40498252a1c7126424b8bd8a1c313ec1da50df846e0bd410f50dd95fa2e941438954967b415c3724b2381ea03dc6f049b7a062)) (q (ReplayFast.packedGroup 6 0x16a42be524380b60f42669c09d0ad60f7a667c6190bdd32f61c18385197304b42ef82b8996b42542c04c8186120c1c09f91130bdd0c161c186a30d260e049218c8119a6330465e8cb5060a333c2dc85ab16763066598836114650c169218c81198232f465a8305048a091c65c8c1907020e2c924c1611355491e59d82871599335e27b907c996b0e0c1c282cd0582335c65a92458baa0aca921ccd308de335c1c28383238632d41c08cc1197a0b0c3378b3f146a49061b08b32a47f024c05c50e58ad2439291eca29144e0d8c51a523b8c322d2a91cc515009a0f1291ac51521d948ce30e8b4aa463173408d843ca45f2b1c1448b48a45b2c6c4d68307166933061c1838106e90c161828385070e0e049179227196a43446609239060a0e141c08cd7246632049188035246a2c642e282a50e7a044437c87df027e17bc190922ca46b489c1628cb4a467335c1c183850702470c0209235196a07cc15f850719720cbe919832ea47348ec66b8501247148ee1828385070e0e04917d22f16322a3c1408ac0a47343446604305870a0e041968304a46f17142f7523187060e140898115056232d2182d231070232e491b8305061626aa91bc985060e2a4291accd7070a0e0402081f30a0e333c9198b4b065e186c65c52338d260e1434f8381065a193a918c3850702489c65a922f19ae0afc916522fa44e32d41c28381225e320415e922d865a32e2915c0392453142c0f9522787060e1415982b109c600640f95225870a0e1c911c059042d48861b68378a43f0dec32f87bca43b487459a8363164d48761b3836d16fd486e90d921d1786108c4a8521d884a107c4a6521b92a62f142108bd6a43328ac5a68369164d111e27483cf088e12428c1c6bf0aaa16e22eec5dd2305485e32f86748bcb009c06d85e4a42b418413e8259041e13ca8c3c0d1230d484e346869b0b7146f632e86af03aa45bc1b891bc8813077c0658409098d4846025802f00f2483e85683b0a37f1abc8df520d81a60354013520b82f6197c1a152098c220be2903c601029a0b92902c1e324070cac90150dfa1be19e2901c6c1211922561b488948e9f1d3c3dd4f7181463dc2900ce2f02c63b025f5cbeb17b947fe20f8a62a3fb124c24d84950912276a8fdc1d502fa44e689c84c282570c3c09551f9861e47de0a385fd05c93f668fb8fd90c3a40928fbc6190c463f6a8fac9df23e7438c5e651f182ae12428b0c1db22c147be0ed8170a3db47ac5e8849b13b547ae24a849713c5479e2fd86288257051c8f341278256049c0e549f3940e12544f951e9802e007404351e78d6a076c24d9160a3cb07641b686b106260e328f1c6c320d547864a4842117512fae20f8bc692b7256c5fd896d08422faa4adc95b084a108c5f3495b92d2107c4ad51df8b3e038c20c51dda22e17aa8b5c14d22d5476e3a9875ea34b4694850455f92aa10845e3455d8aba137c2af51d9829a18040d6874d05c5084e06f821304f942ce2598497029242cc263470d82f60dec0e8870d033203ac07887070e0205a2386c70d0e121c0436b80ed02d1475e0258206a367167c8d951d583820be28e9c19d23a306940b451cf8272073c0ce51cd8cba19d28e5c7030e99225e44b819ca39300dc042414f829e0bc2204c4090f6b1e243da51c785461f4a8e2c2a306850b563a182d4a37705348dd51c382420ac28e0c157091d46fe26191bda1be19ca8ddc4b706f6180415191b985c61d3c3444b038196032458151b581b609f28d9c0e304f945ae30082e2a2971ebc26240ad815a2f62870c08521ab007c0a150458cbe19745c84bb3864a42345b2c68d0d1e46da556c803033d225e3878756912b05ec32f914b033d1bc6380870682971c540ce40ad829602b452c8a7511d646bc2ffc28b144102b6056895481f713ec85040ad82962f742ff8af1169643143d890910f661c0421281d504aa44045d480cb0b0e02b45b280fb015e0a4455645ff969643143d881d521221ecc380916a8297052c53245e584ae41820a5c95502962f7226ec37b0ea21b5c1a1814505420bd20a5c6af169610948dc41378f8e137207dc2fb13aa04e40ce81a1034a46ea057c20b04f209dc34d91b4815b225444b86af169607548b787b10fb6179484881370f6a1bc43d9874b0f5e12cc1be80af21c2435482287bd015a15dc2ff81a1033e03ec8d9871a815f19745d940ad815e02b41be8895112e075435784b321c241143de85770bfe1c6c009814b0dae05f45d9516b85160a441b9839322d60bec545832513462b7409c8147034246ee0788168a3731c2c5c451b7841609f48dac1c105ed46ce09d82cb058a06940bc801300960b7a8d8c52f00ca0f428d7c37322d546b612a910181c644022f2c5e50cb243528d5d0a1235302d48d3c6ef0ee505de369872c826f04dc0bb51a58a86468e3e3876aa3430984830519f80d207d4299824aa33b199c8cdc25d06b146161c19184a333437c2615197a32644cc2dd51958e1e1d8a8c9c2470b7545b62838245216945ae8b68255073206bc0d9916aa32306cc1cc518f8a0e156a8c6c6c32185459e0bd836922cd449e263912702e5462e37787d6a313182c35351878b1610228c2c66506ae460e2ec86a6a3031b0c1cc517f8d1e09f28bec76322f71edc263517980b602128bbc57104bd45d63338358a2e7) (ReplayFast.packedGroup 6 0x37646188d77195631e46c68d3d05960c141c18385070e0e0415984ed0146099c67d8d831ab536361ce830507060e14159922709da088412182450146311c6e88cfb00961fec28b826d0ed240fc1024d8384da35fe1c58ac49a23344428084fd1aed34461c18385186a13fc9228dd899ef4284675d0970af931a63b8907898cb0e0c1c292449887012c0b080729873170c8474c35854249ba618c383070a470a14bc26d052d028e1c183870145308630d85ee8e0b1c140b843c38a2a01342a0807708460f0a60ec5a90a81256628a856a8fef01dc3bcd0f50a8115ae2d885408a8b059409f4305a5320c142a287790ad631d4943802b188515ae18292870a8a1de43c1856b060a494428687f7005a00ac6278c6524b6145462d82351afe1f2484a8cd70ad2159c63447f7860a15143bc87831826494461883ad0ad64a6435181c70d2606d408385b9253e16ac94487c9212a335c2b38c3918411de62b5854525320c143bc87f7005e13fc621926904c6307494f85ab0ad243aa3fbc7790ad625641f787f692b34a640e381b51ae60fcc08789588fef1de42b59299060a494435181c70d2606d461a8ceb1ac61fdc6184c35a5321a8c0e38693036a359c61a87f787e616dc3fb810f1b063442675c56b0ace14543bc85450eee1fdc1f98c2d09ee08cc2d590ea8fef071c0da810f1b061fdc1318cea8eef0ff4824877720a11de694383048ad7151418292870ad61de23c1c783005e00ac6304783985a00cc609477998f200ac623456b80064a64182925119ee0fcc1f68db11b4637446c883fd20a21de43c183dd0ad6098c67d4cf7860a4a1c6bb802f188d151667b8c210a8a36346bb8305250e4a6435181c70d2606d41f985b71b62043c6e88c470b6203dc9394d8d8a8a308467b80c31b071a8c34992990b720c1494389590b56360c93985690ace4a4c1f983ed1b2e03dc61a4959a53235cc4ac83ed1b3d360e18292870d461a4c94c85b90442494427b85ab24e615f43e887c7251a0fcc9448d8301ee30c24acc6a3060a49440e383d508361a4c94c85b91ae6363462183f31b5a16b41fe80f712b11516610822119ee4a6418292510d46071c34981b5250e041c2dc85451ae636346218dd118ea013407892730b5a36b41f28d9f2523025405a8ce78dce1b3403b45458d461a4c94c83050b72071c0da9287020e08dc110854519ce15a42b38c690b5630e2634cc5524ca31a261cc305250e49cc07880f5185a30e41f28c34a4e708dc1c28381128e24c49399291124e0bf468145458d461a4c94c85b9038e06d4083830524a235dc6c88c471a7a31e428a804d01e201dc36e86e30dd21f342a285b11b620f946d1929d812a02d22a2c385070215144a383091261339e6738cd6a51314546bfc4f724c1339e1829287044249443ea87d10dda1f1c94e928909ee16ac947830524a230c467380f124ca02d404a8d7ea53b13dc63285ab251f14542a052898fa21f1c3ea86ed0f9e415c182809304a202d427b8237250e08841c283810b560a1c0788b6324d2309429f8303167534ae69587d4a4d749ac3e8525989ee14542d490eb8a82457c2be4d2b8dda49b2688c0f71a5530861828387070a446a3fbc30524b2489494c92510d461a4c06182670b7234446188c2d184230a41f983ed067230e461a83fd0fed34468758d0907e634ac07b8d10a1d70e0c1fb8d771a8a08cc2d58339154d34ae1c38381046643aa67bc305250e0eb494c8305251233dc621926921421dac3e3929f0a8216ac6234cf7860a0e141c3929d19ee0eb494c92890fce1dac3e392a3060a49441c2838707024a942a085470a1e086411b928f1a554a9618292510b563642951ccf7075a4a6494487e70ed61f1c3b986e3070e0e04026851500ee1504950c28b25170a4c5754cf7860a0eb494c92890fce1db484a87730dc61da482b92511b1a4a2c67b804d03d24a8403b80f101ee31d46d683e91ba2367c2b4873b051615f2950c305253f0e141c3929d8442446a94dc28b0526265a94cc305070a0e1c11d90f0a52f18fc2ab529581260254949cce324ca359a869c02f214242b403b472f8ad61cbc8695083a1064282948c383070a249c49d82a312614a3e30a89b6a4f700ac93d528da4a2358c28a8221251215042d58d76a51749446c692871886013401781c7036a0e1c1c092651b3e37442b390a10ee61db4371909504c615f463a81070fde49ea944d2891ae613fc6e8528989ee13ec6bb528784724892942c11b0d8d4a0e0a491e7250341b40b6527f809a01e2917d22f166949f630d8b4aa4f703c403b527989da17da93bc0f10d8e1b94058432f870a0e04197525987060e141c382170432007c92c5275809a058403c527387060e141c382b3056213a4938c01f043d49be1c183851af6491468440a38146097a936c093016949ae3e38540a4d349441c283870a1e145410f80591861499e3b887e6a4cb0e0c1c392638ae6029c12f52618b5615023cdc79b0f8104de09b8542a4bf15a438e525d8df2050292dc237216945ee8bd874ca4b313a415c4ccf822a0b143c991130ff92fbe24d8bee8f2713e41628cce8ef71e4c3bd495d8932126c4ae496192c2235c24b8968a4af12e406881aca4ab231c18488ca999f171466752538c32278a928c385070e493e2978065043d49360b38078a497))) (q (q (ReplayFast.packedGroup 6 0x1b443b7447999021dca219c4bd080b029c2b983e2874b175415b413b97d62f62067d257019e04ec6e1846308be112c230867f195235d46dd8dd7022e00d42e190790ed21dcc3c886fb087e04fc32e82cb058a34ec1d28da10fba0fbc3d387ab0f46374c63b874b0eca1ebc336819322d6488426189bd13a20c9c94643a58276370c33f844b1b7611846eb85c308c632a408b845f1aea41e43b48791087e05f4067865d20ba00d41ce9257182212ec25884bd074a36bc1fa8c771ba6064c04a866d07ba100c6c7911119a20f340f380450d8d100e240847f080a100c84c43a58276370c2318ca908c2375c2258dbb022e117c6ba803520f21dcc37d813f019e19fc1b88d59083a0e94203c26718ed0e961ea80ab07f104ee2499257097612f409d83a508da11ac22983f707d632a46eb92931b7631dc6e98da108660e8c21a8477006202542b384fd1b1e44441e583cd19a2143c02281e7215104ee24980cf24ae304434884b10d3a35d424f8dd725261934280865d02761e24357849512fe20bc1d7817d03aa1dbc3ec84330bde0dc44188dbb08e611ec23c8131033a1c243d186d70f7a101c2574831897642c422b8d19058a32a2219c4bb086617146dd90b11a311e2624f8dd70d3a124c348864d2519127e6ba80cf24ae304425d84b1097a178c2378455195236ec01a811708ee11e46c7911119a21e243b387690ee61dbc3b6903f0df61bbc3d09095027e0dc441889e913ea127c32e86ab21de1ffc3fc87ed0f7a189c2c5851906320c0c10148319aea00d425d84bd106236841f383ef1b5e0f2c6e98c7709ce13fc1f180a719f215a493684250af920c625e84bb222233440f381171aea00d41ce883118ee02543638045079920c625e84bb222233440f38d75073a495c350869107ea36bc2db83cb1ba6143c27f85670e3a10cc4f3841f13ed1e2601a813d0e2f1bdc3b787668cff118c22f844b08c232a46ba8dbb1bae00d483c811724b904ee25e92a2819f4a946548dd324ae304425884bd13f620c441989ed140226040be81d5027611ac22a84611aea36ec6e180352182045c23b847b0ed2033436b87170f5e1e24067840b0cfe1312067ca01097a27b43508691083a107c2db8a04819b033406786c6827728044c081d513f64a946548dd324ae1a4434e8dd709fa27cc30a864d08be112c8898d751b7604ec860843323b927ce50092570976281c4f985fb0d6a370c26191130f660b2c3f6862ca54b1a4425d869d08c611bc5008dc30c9a27ca951c9e9092a27aa889c45f089635d46dd80350a02045c2e19112a52727d492b86910d3a370c3269292a53f12ec824529985f20cc2949c49513f1444e09f91130be14a3650089b30bd227fa944c4a31b854a1e8469030a4e7414468c526f8c9e128a934c2f705654976866813ca4af12ec4ed516583c21af432e836d2442459433951f38c2a12ec24d91f2a4a3016404351ff84da08128f8c4bb0b82170c63791b982461122875c49b214f12645a9508f8976044c08b811518de31642ef8448a0a3048486d4c5b8b8a045485087690ee61dbc08886fb18b541261d590b09bb30b5c1524c298a8230a403b4dd58976374630a84a29b63319c8888c529b5b016c1e64da38d5e19e26cfc5671b2f13fc67b45cb8b96197c1534d919536130a6c6d1ff14b9360e35f86549aff13ec21785a3075e357e8d185409ab708cc930495d92ba25826abc0530409353e2ac855b0b2642e26a0c64b0ab534f62928c909a2317f48dc4cff8f8633ee3a9834299df0504375c6f70dd5337e21e800d078932be853924a994f0b340cb90768fcb03c494e43dd812a159c1ee46f9859a30e40cb87e50df241da648c2e704391b2e39086ca99170b9c15a4c858ace42a2640c6fb027d31f630991f098eb081414c8c698e6a1c8a62dc7d9054e1b6c62ac3690be1313e92b87c09897058c03c4c3580220a9a614c28b040916062b4858098271d943f94b338ee20eba592c30503ce0e141c3866f159e1bf40fd8b24809f079c04b804f002521ce1c1838507022c5c58c8361144917b663487d50b01028e688830503ce0e0c1c283871862319405182b10566489c01185c109da097c2f68c35195e31f467f839d04ce15a46af826d10e635041218245189633ec6ea4873870e0e041638d7e8bdb0e0c1c282b1056613b41c3802304be170408980a3186234441828c13185217b41338c6110e631522f6cc3101460e141c182b309da0e1c158802304be304c61485c10226344465e85ed19c633bc5998cde8bdb0b2c18285690bda19bc6a2887384da00d41658385070e0e045608c81158917b618281e7070a0e1c1c08acf167e2c9443981fb06121c743ef85ec98530c141c38c4f190a099c64882c91851304e1c1838505620acc27683870046097c91380a318620c1435186931826313c6458c8504ce09146488ca70b7219bc13685ab1625304e1c1838505620acc27683870046097c2e08113244e028c6888cbd060a304c6308ce304ce316c6a24c298cde09b45674c13860a0e1c60982671852353c6778c5b84da0b343378ace98270e7418281e718b6315412182450ad2304c67d8c7498530e7418281e71666348c66f8243048a15a46148d5719f71fec28b90c6966700d41c18381059a19bc61c8b33167e1f941b0925c98f305841da40a398ca) (ReplayFast.packedGroup 6 0x3404090908521c9320627b803321421db484a924b07ce36a263ac45718ea32042318db89903170c23784631b9d03a622b80e91add31d622b84f7086631d463bcce5130235bc0f48569074632bc1f38d6a98eb10cc63a839d09ee07a42b4846307661da438e85170a2a20c263ac46319e9315627b803320fe4282622c5c3218e0eca608c26d154114d62b481e909ee0e7485087690eda1c7484a85350af911460678cad08a213ec27c8d7908e2376a228c0cf17f2001c2198cfd08a20004019802b1af231241f28db321a2088411c8cd501ea16c42b5c26d18e9114606780070d421a4422890a11af20f942db83e51b6610cc86882210ad61f2c3768cfd097a49b4073921a91770884868456b97f215aa228ccad11761da42288dbd074610cc67e81e917f212f42e1871d0ac20f8c3d5c02321b511460208bf908b611443d58d7908ba372c27184fb006642846ed876b0c321f1c2a1822103e52fe625d84bd0a2e14543f0410985a61d0c3aa40ad8ad241f2004c1210285001e08480ad019e00ac0198457188a001c6cc8d6f187a127c1f88d870eee36a2003c46d09ee00cc00480071ad226042b3907d0f9e1c74074c5c317f102b60848457019e1a84348869d01d230442f185b91b4a36f42e184631b9619340568c4588da35e2056c619012a13e40db90a122321dcc3b7876b0dde1f643e380b5017217ac62280e706e20a340564c45897612f430c90ed246a145c3f04c1d86ca3152608c10901d222ea5fcc46f1af922ee2378dda89af03c48d540e98212033c074846d08de369c5f78d7c81d3033c084846d08c622ec27b84cd09ae159c6b48d9d0b560ecc30c80e90ed522ee084846d019e13dc22b88bb1b3235a41d185ab19d60eca45dc69d0bc61a4408484630c9a11b435085b9019e115c1d08bef09ee35bc4c08d710b86186483e85ab0f9e22ec38e4bef8b56367a5f3c517009608b410249658b8619bc87c4109993a04244b28c990066033c27d90a10eda425432b8cac94d707ac38e85cd0b8a328422a8cb092cb0fc406786a10d2212f464f83fd195a16dc2d48bc4821332740678c9b0212259464c8cad097a12ec8888c83093e305c025822d0056114c65081e7012a0e845f184f70ace10dc3e28c1d07e2327a21bc6c7086e1c7209bcbe308d6117c6588ca50b86186409b4965993a00cc06784fb21421dcc37783ad097a02540558cad07f202d46cf80e70b4610ba084cc9b14d6326424f8c170156033c35081c90d2206dc1f88c9f021232b42db80f30b522592535c0cf012a13ec01990a10ed2417453583de97c712ec25e85170a2a320c538d111193529ae2b38cac93f727ec30d86191a7127ee6e786231a8527de25d84bd0a2e145466391111b0127ce26a84cd19bd27b621a83bf0d8d02ce03880b2930312ec25e85170a2a212666191111ac920ce026851509f612f46bf80e721a520c625d84bd199a44446c547e199aa44446c947dd897612f466c91111b291eae25d91b88f4f12ec25140e98f8e14f2067c0e9019e142c3d38ca908c2370c0b281631a761d6462247a788de03a23acc24322751b463b986ef017112be8d390c0894f12ec21ccbcd083e2f3a074c0e91aea10e422f8dc30d3a1a4432684a707d63682253c49f1b1e033c2298dbb08ee129c1fe83f11b5d129e25d84bd23e62f8a21ccc4501d235d4067845f08da370c0b18ca881d3375c28080e9006600d463b8ca9094e370c2288dbb0b8612bc69d843904ce18546e98d5904c619bc67c85eb0ad232d43f044af894e370c34884bb0d3a0bec93744a781d200d46548dd70d221a74249864d087234ec30e87a7169510e60178c45006631dc34881b70486099c203c399066903a66eb8501075a033c850876f0fb210e43ac84310b861eac09881170fba17ac2f782cb02720b3420380e9092611ca203c66d1ba503a685087690f2210f43b98d590cba1bbc1ce84a71062368420380cf02921bbc60884b1097a03a404a884914d61b1c1df86d11b1d129e25381831b4210cc1f78cf91ba60edc63b40e983b6130c3d987af0e021e8c36b8171095e026407480b28fbb375c3ac87dd0f5520c621983ef19f248fc63b47dd8976033c30a85c30a0242843b48791022e10f424c92888f57033c25d8ca90f561f7423190eb1b851f763d58ca91bae17a406784bb08c6370c24c849b17e51eae6548dd70eb2170c21c850121421dbc3ec87690f220e740678c110d2212c434e84bd0bd6374c33784631b86193486d8113024210f468c8149092e07ac5f38a71019a073c0be814a8f4f0afc93947598872375c28090a10ede1f643b481110ee6033c60884bb096236ec1d590b11a32172c22b8ca88b97171437d8501073a0b1436d81150be217bc0e7817d0b960a9c15284ad06d2051c3d387ab0e961d6438991f9009e45a221ccdd70a02428421c87dd1b751c1e3cc87068fbb375c25d83ab216234642e2876f0fb21404067844b1062370c2f7849917dd10e66eb850121421dbc3ec87690f22033c2e18439087e045c65488330fba17ac24c89809067375c06786910d3a0bec3278833092e26062318dc290672fe4231861d1b851f766548dd7019e1a4434e878916aa118c2f4864d17f11e260a481db092e1abc89484c28da312ec25e9111079a334402281e7002519fe02d90bc893f12ec25e8dac88ff)) (q (ReplayFast.packedGroup 6 0x193c165927c85c3045c2a2406d8cfe331402c81c50d3a0a8403682f504720872036c67f10190126299850f0a2e145402489f30cfe066c28b8515009227cc170850f198a08e489d818109c61f7416582cd058a22c403689f6830308e491540498466012204cc44908e5012628785170a2a31dc28b8515013227dc0c088b1009214cc0cd823702c6262a0c0c2e10a660af40cd40998092124c28a85170d221a742998099116219540b38bc482bf007c15a40998092124c28a85170d221a742998a7102c602643ee81358c9a494a04cc049036e29c428b851502c60b8428786a10d321a440df85330baa02641ae813517f2098c1cc85b906b216ac4e9835f139104d6456819718f625ca04cc5170a2a143c45d806d8d4207246628d4905ce0ad4159801f068e418410f40498a66066c28a85170e0e1f744188a6b130200bc17085090a26132426784cd09620b1485087690ee61db43c886fb0dc642544fb929f166601b408b843d027a10fc0be80490a6e15f45fc406d8a2e145438387dd05c20b144fb929f166620c45358981005e132485087690f22133c09a843f02be145428b883114d6260438387dd05c20b3409a80990a12056c2588513099e00bc26490a10ed21e4416289f7253e2ccc21e84830f3a1c4c3cc876b0f8e144426884d3030212a436387bf00da185c5fc85a70a8d27de25d84bd1795026601784c921421da428a851709a2134c02386c7012e026404789f7115a10cc1338ce08e0f145428b84611061012603e807903a201240238707090529ae28a851714d622c454a84650fb92a5617085330596066a535c50f1176145428b8a9485c3145c28a8a6b05c2260428788bb152b331422cc23721a10b8653585150a2e116441882e10fba190c28a851708b21e9c418480d998a1c46121853980724942170ca71006a145428b8a6b0a26144426484cf0a1e12ec25e91190c2e14e4406803521421dbc3ec85f122320bec28484bb096212f488882370e221efc3a589651a1a0b841738a8e92cb00d485087690222045415291f907691c4611b865d1529142625d84bd1812444460244598a2a145c22c87dd0926259211ec49f198a08f402c8c9088b329ac28a85170992133c28784bb0a122ccc1d590b108ba11642e98be31302112401a8113003e42841da90bd0ed2058c6628c331a1a0444388450998d6142453585150a2e143c02181f318f708dc63bc8bb198931d636686f48e2337643884c6b8992133c4c0846f17c6045c01a83b521421da43c8843d18af125c5a34c458262066a535c53314d6066a5e5cd0d222232da535ca6b0a2a145c41888b102ca1a7429986910caa2f1631189e2966712ec25e8ccb2222361a538c533033529ae34884bb0d3a14cc230926e93e712ec25e8c332222306a4b2c5e30a2a145c348869d0a66193491d8830917712ec25e83ca916312ec25e8d2d222232ea456c4bb097a36c2406c3cb19891c4611e90fc8d1340fc36c457983d209b439d4577897614d629a90a7136514d624a849b1361129e17382b2890316a42bc4401993a10cc643419b819e14d401f819b17c6100428583f7193213ec65683ef07ea327464f85a903e608849358ebc8803066c658819b0802033c27c8be30a6a1a8434883ef07ee0fd464e8c99195a16dc64f83a10ace16a424084bb097a079c4568c8307fa29c2240cb330e31100625d85c30b8a32848248c888337033c29a819b09ee13ec1fb8d788337115c29a80cf0d421a4434e84bd08c611bc32683f50b6e066c6df8db91b52186409d419b8a6a066c1d1869d08de1a44231864d019e1a840e484bb036e12f41fa85b708020f2c1e6850f00b6099c131810f243636cc6da8d4d12ca33b2200cd851b2636546c585a90c322f720cdc69d08de1a44231864d0a6a033c350819b090211dc6e78dcb07ea16dc6d584010b52185c5ee44019b96303406786a10d2212f42db8dab0b52298c5e28bd717aa05f4200880e8337001c3508691097612f45e88a5f17822f2c5e686b502fa066c20e85b7094d14d600380cf0d221a746288c7b09ee15dc633846f18fe47c4231864d18e618642d585348aef31ec06784bb097a444462984f708ae31bc1d1846d08de318c63f91f10aee1da41d745778a2e079c27b871d08a2159c62b843318d514d628a845718de0e8c25d846318e611dc29e88b10f8a416c3c889f30e3911460f484f724bd04de0b680e9a2620e32003c0070866033c22884f701d22f8c64381e90ad204dc652844b08c2117c6508cb119320e8c622413781d2114400380cf0a6a124c2198c870ad207a45f184f7075215dc2298ca1074622ec09b457789763264239839d076642c43b48a6b191114d600380e9019e114422a8ca1074610cc643856909ee11ac64c83b30eda425492583e7193d03a6067845109ee001c219846d08ae03a463b80cf000e114423680e918ea14d427b803321421dac3e3876f0fb210cc2378d010c3217ac34484cd0aee14f2344c4f7006642843b6909508660f9c9258cec8a6b033c22884f70066001c2368c7521421db484a87730dde1da482b839d01d2124c34884b10d3a07a4049856908de14d487280b5101a48fc2be871d0c9a0dec19b904502f60da40e885a50b4e144c0ce87110d1103a622b84f7086613542e080e9006642843b490571902170c2e6846f1a42) (q (ReplayFast.packedGroup 6 0x1abc38550f9879e037c13b50f597f6280c5fac49717e92d465a8892708422d623bec51d00a61df410250eb8946112c24850e597462db418389e0a1c7061c81950bd8d6e42f2817d02f21c6231418188c6a1c70c3c18d8916a05f24cc5a5830111ad3c4e7898b4b16420c3c4da4f139e260c6c18189be9e272dec1808a029c5b274c18d8bba9bf740bc7e685ab1f9531a66348e2d044e37ea634c233044a3c4a14ec66118d20a7285ec1d922b52b5657c8afd13322b1c7eb8ad4a1672f744f08bd709362e8c6c38bd6a163019410d50a7a15a01f2842c9e120ff2f7424d8bd6a0fb126c46a47418e821d2282cc51717ce41642a05065871a304c316504b967636bc5ac504596b2126c4da4c439c9a40848058c431e650d261a482b69faf076c24d85fd028e1ad426387b31dcb1c043a587ed1dc93bc632f91ba9dcb20340b682c50c513af62d590029ca33af47284ee3a02e16ac80c4ebd8b6216b47784e519dca16ac7714e438d5617a43144de58d5637662fe81472131375e02c805705f1374e35a81db0936131a6e1c78b0fe136ee370872c9b634104102477d8e4a1df43674daf83c236026d6c41100ca0f3a59ecb3d24d9363e0ec8d8e9b4344a42634d8f8936360205dc0bb1b1707040834d87a21e3f5c3d44d818d7a45f43d44d7fa1ea01da6bac1e32119357e71780f11cf9356e30d90229ab303c40954d3b8856043a68cc04b21a533e611990d68177138426f86a3196a041c2e480d70b4102de2fe862c800702ec00180b699d7016c8794cdf9536131a668cf37044a3942665c0d704ed331e6638ccb062a0c4c5014ccb9696332619089b4998f2eec59d831b13a532fe2f483151f5509d613a85a0996b06bc0dd8106996700bc0258be70d131a2403b4caf806a17148404ca982924582653c05b079d1dc628b85410f8a1f2c81f87712096428264ec5c5022a0a9a640c03318f7357c8504c438a2e310a63cc0331b3d31de28b854098d704541e1415f85ce057c6484c43805e30e644d8c2980961da43b9876b207e1b8c3e38c288573138c26f82e71922007c15c4c2189f64692605c4fb18f11cbe1d0872e981312649414c05a1ce485225bc4b723b12fe60ed912697c7076c85942ad89e20ab25e8c4f918412f2e1148c42978b0b3461c46f989fa1be254ac4f7249529c627b8d5a88131084204470b86ce1c2a404c2c5101129ae27d912493ef00c465349f3806642824eec4ff20c9260627b8ebc92e71b0c846421182a6084245dc369241522c60ea916e87670e741d9473b83d21cea3d4c6bd0f5101460288cd0915b06bc0dd810c913713ec3f34849812615a412848338a024282414c6132381208e28f85210d4d20362fe82e28ff7141c12547e1898a1ed420547dd807602123d2c69b0d2e178488447a180c60f32223c01f02a2111a3cec527079d1e66351869b09760554247879380be072a108c21105ed1c1e38380f701ea3792383ce4301e23a32330c5170409190e1239132865f44bc85a8507065d185e2ee82b68b9312f406c81ca8b8f20a427945a783a607740ec88be88fb125423e459785460b4a2a2c59709e514de21580d90a27078c89f44d3885a16f2268c17d0951133e0ea819c8957077c210916e895307540cf447d8d6a479a227cda7086634021e1c5c505490f0623585330336113c22a847d00da12a427d803521421dac3e387730dc61da43c8905b09760f0c0b18c3d08ee045c1e08bcc8787416c01a84fb08c201b4620823310660f0c6d543c183b60eec02484b10d3a47f40b184970a7a30f460183c1087a161c20f86b90b8e17243de914a88fb11840368533095213ec01a90a10ee61b8c37d876900a21a4425d869d097a276c4ee89d913be208c22a847d0226045c08a8db91a2647ac2ea8c8b0ca911f61df839f027a033436381d502fa0f6423e8c41046649fa23ec4b108fa11dc60587a5095512a6230806d097635c4538844f185e058c4ed847708aa35ba227c18100a110ee2ea85f687ff1ad48fd40518a66066c66a83ff199601b421d8cc30a66134c27d90a10ed20144666846119b2170c2278cc70ee61bec82d839f0092159c228871d1966003c3d683fd19920fd46298ca704c232fa227c06d073e01242198cb308a2335221dc05108be33321ffc051199a14cc2268cc309f6134c2268cc309760eac8588cb7089e336416285c509a1014602884a919850146299819b0a66134c27d806d180a0e7c02484bb096212f485087690ee61dbc82d87910df61f643d08537099e332c23b843d0876226c5e08bcd078a171c33080cd00a20ffc289813916850ffe09e849d0c3e05f40ea81ad0dae1f043d783ff0989133e25d83ab2162115426745378976045c08a8ccb209232da289c06d097614cc52f84930d221a7423b90e319961154326450f82722d1a284c243010d134e01a819a899f32dc3c98cd8895301b4249869109761a74299846b0c9a12a45e8845308ee332a254ccd90c32333209ac02d24e901b603684f7095101b6267806d08be20c2036c4d30fba14cc0cd806d13e61a4434e849302c604d2269c46b099d13466e89118899f08f41ce806d13e61fec3b587c70092356c254c4bb097a1f821a3c6430f4d08f625d84bd109101b624f8cc500da137c11c913a80db1a4434e85330cfe331403689f7047a22c40cd81810fba) (ReplayFast.packedGroup 6 0x299a97bd31714b14b664ea828913454ace9908a50a3eb273414489988a8b030c2a24bb186420c544da828913212cde032879c94a727f45d889d08a8b128c21681ed03de151495f8b37020e078c5294b3781aa034c3ce8b368a8b042c34d80d90822041c0d8849125b20eac2a24a53885a07b434d92bf14a62cdc0698107036243aa59bc4a30d3640f48754a53885a042c0f792af083a124c2c283bb0a4e1e7403292f50b42092c083856d05f60734134835d14a64bec59b931125ee1adc89389fd17630a244cf4b3796722ee452a89d125ce2ec2529cdaf139a13043d787b10f0e424459b92b314a547b68f691f496d305240a38b68a6670844156462f976618ba998c6b1224d4cbe1af836b06da293a996c4a30d36124496c83ab22114cae09c8896a5db278c97689e4a65327440e78a54a64f277c5ec8b4714c22f3435b8149026d4c96190831513594b96351869b05ea26e44db80451f6238ac9728fd2a5d317549744a539432455c5294b37966e455c5624b0996120a245d74baba5f22e82582cbab16094be697c8bd6a6471adc35d8bdca643298c1448a1a9887402c81084fb18854c7e061810a83430dac969919503414c76134835704bd4c260909308885b030c216531b95fa0a245ee531985122bf298bca21051229d2988d31114dd4c5635186970d421a3c41192af262713842d0531185122872987ca51174e4b045d04b9182fa05ec5c85309a6124832986c36b14cd4c2e27f90d2997f0db465f419983a60dac969919503314c2627882b4a60f4bfc982ca1526070dbc5674c1998320dac1af8a4ca57f13ac95f52ffa5fe0a24980c36b06da288a97fc36b06da29da978c6a30d2e1a8434792f0a5fb0d6c1ba52fb97f62edc1448b0ca5f30a2457c52f796b20a245654bab97e20a245d540a18baa433a04fc0a1013e072a072c015002e039297ac05f079d4bce151916aa5e343ec10f52ef8a3e14a412552a3a5464422976c979258226b2975c49b25814ba62ef84728f4b118422587a4a5cf04e49654a9b83622a6a81bd037242d4b9627d90d2a4e704e40e786ab0bd249ca56bcadf25962b5a971d04f05e94b862c985850d563442965c65d02fa4b2a95ac5e90d6a4ad296fc17d101d4b7618d92b6a3b30c3c560506d828e17f40ed85e91fae03dc8364d11970a2f6c5b58bc306f6344219fc1d502f64764833833ea5b7107c4ec52d9888212428f5c14723d54b5e5218fd71465198e18786629dcb051c2fe8ee4a5ab147c2ac52d383a60dac1c652d183be108426352cf828e165c151924b0e7d4b3627484ed0b41449e09c836b039e0e343b087630e021c3c89352cb833a200e40190eea4e7051c2fe927282a70bd4179815304354b2635792c782724ae254dc1c1021910b6216810a8cc7076c9298a9b0cc54b161b2870c8cc7126c35a8662a587110424652c18d56075495b52bf89de168295ec3631b5d47e61e78c7ca39704e4151816d2396203226cc49b03b6051c3598fd7027216c426c816c8267126c0ed84b30bfa051c1be86b3256e130c3d987af0e021d2c90f87bd02da20348fc8659026600b4153804b00ee1b8439e52bb953618aa95bc371256d4ae60e784c30f661ec43809091224f449c0b652b78bd24ad694484c2a567076c09c819d034a44a244bc8bb06d205ec44b52b18f3a31f2957c51f0aad4ab61928d748a8b166c2a252ab862604da954cec10b563afa953ceed0b563baa09bc1d9026d474e17e91d2a54b1284951413782720dac09b52a38882467e246848902aa0f3a5d9c3ab074e12222efc3ab0bbe13ca3dcc3251766082c3dc4663a2f604ac8cf80b68307198c0c184ac8c5f40f4247462b8c5e19f4315529381ca072a25fc5e90d6a12fc944c7b30f621fb43ed86290d0243ba90ad215098129e621685ba948b29e45228fd714694a0e7eb8b70a5032c3c58a8acf1fae2b7a93fc80303391fae35587eb0c5d49f60a38ad89b1f0c846c746718bd219c293ac74b05c5113622684908fd71fac33c5273a50218a2937c17b0cbe1372935c5fd243d497e09c88e4a4af2b641518ae2a22704e4889525389361ad4263524b8e8e492a688c4b90cbe0a8c0a38d10a4971d4416f826d068144a689484c0a333055c17c416b82720dc445887b30f621c04848816b034a133a889c3712225368e8cc8da2a1bf1ad42f488b106e2437a5fcc1db098e1ec484881391b422fe40d280f10331443688684c4a4770c9c3275215a13a12a2654c6b9195119c633886810c51482e02d8414a3df051c359812b23de16c426cc7030fe202da0b8c4d902e147f61b78d86a3f7051c8b051f1828e20328f5c2a1101944de35e91370f51477635a917a890717ec24147eb8fb61faa8bdc1db22f5476635c84c6a3a70dac6d7517ba3f2126c8bd51c18856042a8dcc155043d45f66bf928ea2df126c5d2462d8bfa0c3c31651699c9216ac72546f18de205b2074c1d902720dac074816ea2b711d4251506d89361ad40b8906d0c51452e3e2903f1aad44fe07b8952a267055c17b4d578a3a355a1a4c12906910de60e9836f06f12ab60be8aad239905a609c81688347192c2ae41738bd222c454d862682df05cc0d1816ea263074445891130f661ec407887012122474a893c1a5033905e60bc86d29d5b3abc2d58eaca22722c484e81a0a21f17a409c8ed2a1fb))))) (q (q (q (ReplayFast.packedGroup 6 0xab6578869b048a1fc41088551055a2bb259bc321050e0c544c842ad8d364b9c1564af1a0522bb6122869b0fe2084405d8aed0aa21a6c40a82ada21202fc06282ac95ab2cd418d89cc95a72b4c56a89490636232a56ac313062a235a569cb4b12360c84462490795a62d8a3f8c7f109262bc23f8cbad0b2616cc2a889b7048a14cc8e98b3715aa241c5b087f11741241e07c8287120d2cde5d685930b6615444db8245017641f42af8ad59f922cdc1318f0f1e8e09b456a51d3975a164c4db85330176474c97788e3166a24ac46592731295258681489609dc7295c1458a1895e72ef41458af2966f164c59b8ee32659241649589051261495697b925506420c3c49552f79292235c183893295a70a2c569506588422f2256fc6af0fc11fc635a80b717361fc43db92d095b34c0498249079436241c2fe8ad923fa2b7a483c90726064192978d2f106da0dbc46e52f191da0dac49452efa5de255c47281d323fa41942fe892ea5df4b3c4ab91fd06da23728e9c949169623ac49989690abe474a976c28703ba2c144ba836f13494b9e42c92a9850e224a951c28715b52416144890497f72fec4815247a48e0a4c1458ac497f7249c144891a97eb2fd41458b47143a2b649398b0e961b2c341458bfaa5432f741458afca5174a2c14491fd11d14a2e48a828912dd42ce14389cc9c5b02ec4aa4bbb8bd238b25d6caed175a0a2c8594bad95da4a2c57d490783a64aa20ccc9071222236c48186bb026f04e409b81a503312bb605d896192822eec4a9495d92ba258496d8495119d257e576895f12152bb6576828b050e2eb2583c0bb25b12bb65768293160d257e4a1828912bd2bc628f80bb15e215442c9869b23da2ecc951529b93a20a1c4cf50bd850e2bf283ecb0d050e2eda734c9d5050e268a578caf11cd240a695090bc9cd339a483e89669cd325045ddc28912112bc67348af117760a1c5884af1a0522bc2734ce6912d926fe4df828b1325280e50189a30516235a461d2e72536232c14488c2a5cf274c46a828713414b6e4cf89fd0516234a96cc8cd13c20a2c4cc52cfa59e0a1c9808acaa59f24941b588e6a5530dac8324e69a0522522709ce5f01e2384c1368e049cbf397c1368e68a4fb38ac0788e78a3830d9c52440c784d21a5c06391c12639492e1fa85baa42b42348fac1b105ed47061578026a3272be41438950a1eb4b045ef50e39fd225b285ecafb21670a1c5d14fe991d225bc4989273124d258e4b18bf705162c2a7f3cfe706360c8459a4fe796960c4c5d24bf18aa216ea5bac17b242929065208b1f16f22fc45ba42ab8d562ee205dc0bb055629e42d991929c8b4b6c4ef4e2d8272197c96747e98cbe492c3f44c4f85464caa155c0bb0d1e0aac1218d7497eb29bc5ac8bfd24e62dda518ca3115962d6c5a78b1f17ea2cba5f8c1cf25cd2ec612d80a8963306248714b099f5216ac7d344c18d760e32155c4c11c5a0aac8594a55848608e417b44c1a3ea1304584831b245d13068fa80bb0982190c1218dfa898302ec5848bf1010201a434d841d01fe04142608643048608e47b192a9094644cc52a92ed217a363c144927c94ab2cd458c81391fae2952584c0bb00d24bec96c92f716962c247168bbb20fe1af40744b09969602ec96c92fb00d22c246278bb11749313e35c80e917492fd60e7837f02f6197c2fe84b9189d2fc65d5849b23e92c2696c92fb263245ba582c6b70719294e06191c093e3051c16f49cfa1ea273c4f889fc939f126c24c8bf0933b26744e78b0514a627c624a89f0939f267497d8bf525b126765848b0514a612544e7828913392c1624d849916092c2697d92d9092e2c2260ccfe90b563f9a58ccb19027228e2167c2cf0b6216ac72342cf9c8a16b472742ab859e4bfc155441581b210525c0cc1916762e041b28a56a5db0a249834bb58d6a1adc5da50658d6e4192972c0d500cd44e60bd9138a57f00bc6cf52b389fe34627b1cfd50b563f4a792c51514e12ec65d893349dc701849784dad809a012c7924c43888612324bbcee30b6216b480f40bb81764c7a3ccc1e103aa076c4bb45459e6209b47b140bb87e210b405d842b2629130635186a10b7d02ee06180ba859f28cc59d836f16b90aae5de837114ad031e2b6825e8177362c65a841d0a8a10b411086a30d1e1a6c167848f23da0aac86181e31aea4ab41b981070176172417d8ad5018e0354966837f25e217dc62184c117b22f6c2f48b46898312cc97681db16d2130489487af0dae1044515931114c9104609c817d02f62cb2155c42b0a8a0b3c34d8d8b091e0f9c21692cd262617dc95f922f23da362c2a282210d364acc15582690ada168429492ef262e310c17d90512662104416692a6855747b46c58cb501ce088434d835d06ea104417d89b725de092c9728211055607b4130920d0152009a208d1ed264e4cc4976813926710b3e6c58cb5083a151421685850d360eec2938411079e36b41e585a104961e642b682fb039a078c134931706ba0a84959922f216647d409c82cf0e8a1d0c387878b0ec206740d3840b179247945cd533d905247b299dc503255d4c9e8f6932717414ce635c92b8a66f149c1e54d8b8362362a99acb4b06264b6696c8a02a627137c98952f99b5e4be2716d22f1c5a2ec45ee533197be2e8c99889e0a62f4a6412553118bd2) (ReplayFast.packedGroup 6 0x126c09b81a114520c6c98741a19fce161405d806b0b2604cc0c78799093604dc0d086b5256e2cd20d0c49b10aa4c3c59f4137850e04dc2108af4831f1e645a58e6914b22efc581813906e21abc0c78ba923c2444c3f0913101e20eec4db816b0926125c4148bae831f1abc1b881390626068407a913082672b4c099894512d2234c4b5892511ce169c9788b050bd204e416a876082672b4c3cc88cd0266238c4a5894925d6246a099d2f10d7a0e343b187b7026603bc4ab413391d625c42af88b082132ee41438b0e80d702ec347869b00d62eb41928395211a0d741b981cd03620bd4150904f026604245018aed25b61ad4401899501ea25f44e4870b14090426084818f03520a2c5198a77149a29bc2f4865f093646fa0d4ca15143a288c18d849b2569063e2ff8a74821306a4084818f027227e45c9889717f9063e5ae8b59166221bc438858901dd0426145818f063604e426c8b0f15c617a408488ba89b30c6c359849b084a2fe20c7cacf16ea063c56141a996962c3409c81a9172e225c60041a985161ae42128ae70e162c52099c5510266280c46288c911b24b6c2f4865f237d04ce2cb813309b206a44b781ab12cd165e47588dd11da239c18d92b489b304cc35981a9063604e495c896b112e24e20d4c919125224940c7c8bb20ce03ba099cb4b127a4cac4b840ef8d56126c261406b81761614035835d175a0dcc077813303522bb44df837d0bfa0c0c26c897d13922814151865f0d56063a26cc6b3132a4b6a0d4c1a909b22c845218b7d03562dda26cc1d70516285c560813915ad06ae18d849b259106a62c2837d061e17f40d584d90b2e29dc52686ab0546197c8f887490e961d4c3df81a90685165e1878199173241b45c941998272051c187819889b3051c1be8a33159a2cc45ae80c902f61aac5ac9045101d06ae187828b03562854511906d143906ae145830f03561a1426c81390bd20c3c57192570b2e1d048f8468585162b1a0d5c147061e2b3c574813903330a8c0bd92c523e21a1467d87488267280c099895d16f504ce0eb8b4b02660a2c53a8b97189e3002099c14706022b9c5108b15054604e445d92c50eaa1a1c93a40ef8b0a40bc077813311aa231c45f88c511922364359837d0bfa0a8c32f818f91761d543a9874b0f8606ac406413381de40bc099893111be245c0cc892e826703bc8178133093625ac49c88e7121e2eec4924133828e03bc2fe902f0266236c46e88ed11c2390c15187e8826704cc939891c8267073c0a38929239624fa077ca03169624cc475893d1dca25c2076d03722cd01ae347806b05f60e544db406b940e04cc05d806b25b605e483f8bf480d702ec96c8133140e2414077849b00d63f5c076828b25ae4b045be406b83be494c3d9874b0f5e1a3c1cc81af09361ad4259869700d62c845198acd06fa051c09591f10192368407882a10dae0d5c0c78af0920b281c09980bb120a491c7eb906d084a2bca503d2a1026702ec4a88e2d017640bc110813325b240bc24d90e3205e281a483c0bb119905e61458af881df109407780f70d6a126c0bc413382662312482c9071209275e1b2836714b526964d2828713ad1ade59c828715950aae35b82aa855b032c0648b0080df0ab4925806e97ef0dc49654b0786e22e520d0c1390341258e05d895080df02ec03792db1dc6075c05d806f160e2dd44b1828b17ed258e50e8963161d2fde5378bfd02720dc49658bf695e72bcc1438b129dc702ec0378ee3160d3b960e78c4e9dc74b6c473896b124a073c4b1c13906e24b2c4b14d819f9618647e74b579f92406c30d9016960f2c344b44ad990ce21942c48b2890af28949358a2690ab275c18d8b3e826f2cdc09b47f1942a215c42a9171158504de0ef828715b23602037c06f055a492a037c68f026e01bc3f849f98636126c35a92c689a310944f0406f826e3b8c17d8325160e134435a8697093601bc07b80ef084a05e60bc89f9148641b453b49f98936077c35a813902de1c044fc4179959a2c84519837f028e4b7c5ab406f8936077c35a806f1fae03b41458a43256e2df2076cfd70936077c35a8a17256e4a02037c1df24a61ecc3a587af096601ac5668b2125ae0dfc064814723e21b5c1338263054205ec1aa8b3080d7077c92987b30fda1d2c3d7849b0d6a12cc145885710aa2854560837d028e47bc8bd91f1016e3684076806b00de2f9c08a86d702f21c92771c13701761344466832505f6088424d81331fd2281e0ed849b0d6a066446f8ee513f31ecc261419983b6126c35a92b709b224d2099c49b0b0a237448b892723de04cc494413789a202ec4618199248e0c6c0ed849b0d6a02ac09b89f8833302ec46181db09a2126c35a80ab17f62b4c0cc413785260a1c09b8a1e920f241c14992a293f31ad477192b715e506660cc928b11c64adc4a544d1855a02ac05d913914064b9c503897f16960dc445887b1212213444fc5139855a44e48e992e7883a16ea8e9cb4b015629940ed911317c144e69508e2c94b329641438a20977f2c541438bbe96eb2b2c1458b5890071ad44ca897d139228140bd865f100612a24cac28b084a25d44ca870b13492bc635a8aed09362bc4598913914652bc61458425142a2dd45614aed93220a2c4da495d85162b72156c68f055a09143f8c26707291546249907512b9)) (q (ReplayFast.packedGroup 6 0x8463cc9328834b05f4267418f9742063c5d141a1891e47b20cccb6d083e2d9a0c7c41f1735061624d8ba082eb1e640ec81d312f505ce06183f882db110c251412d825a11ca09bc65f02f6046693f86748213048c2f040d19162419c8b340c79c6203c473f40bb8d6a125466f847c816f20340d2834281372cd41438ac680df2c8c73b80f11c5101ae4a583711235003e035859300de02ec34b868f0212003c04d89ff1366234c4bd89e914024a344cf82ad03a20dc425c837f018e0dcc1ca8399035e0d5c06882fb016d034620e80f517e210ec74240c7936628044bd83710b0a1a6c4e3817b0cbe031c4de832509ba1fe487740c78cbe1aac2fe82a30f861d4c45d40b786fe12e44d983710d561a5c3478585072a0e6419281af036226f42fe80b713de031c3bf8357138e05ec32f82a319fd031e2c2869b091a124424983bb0c52370c8ab40b7937a26cc34b8585016e0d5c77889c6816f26f415084b702fa27d204dc00f17b22d1c18d8a6100d6031c20e8bf1013603dc07a8109001e02dc037859317b21aac0eb8585168e04e42f48371181203441b98bcd1a220c9473f843b211503468cb8de2818f003c530806b0212003c04d8593055a02dc5ec81d70d1e161434d80c705f60c6c1878395211a2d3c5658b1f06ba0dcc0d884b906fe0462063c06b0212003c04d80b70b260ab45ec86ab03ae1a3c2c2869b018e034409c85e906e2302409b8325072a42341b981b105ea0a8482782d30e8a1cfc3c58751081622ec1dd8c7d171904de0358109001e026c05b8593055a2f640eb80c701a204dc1b992e0826f01ac084800f013602dc2c982ad17b21aac0eb80c701a204e42f48c0906e21a3c34b8399035e06c409b83571482075c09c8371259606645c741378b0a1a6c150877f05a61d1439f878b0e8e102c8f883bb09222dca068c4b90d561a3c2c2869b15960dfc0688325072a42341ae83730362046659782f502f6197c150904f06861d5c3c581ad081605241dd8c7d16a50346565837f09721a5c3478585163e051c5188373073206bc1ab82a123e21d340d6817d16a9031e0eb8b4f02720dc49658be4816f164c5ff8a7316b62fa418d84b9016e2d6c09c831b03ae1a5c347869b16f2051c9628b9506e60e640d781b106ae0a843bf880d0e9a1c0c0b68493093212345f940b797d212e4539868f16b604e434d832504220e54846837303622e5417a92c5209e05249588bf28137258c007c10900d6164c04d890713ca02dc007842113b1003e2c985a312f21abc0ef868f0442161406385e90e1646f44f380cb0fc2003c17d839506e62712007c39f06e222c43d887db21de196c32c868121be17a43d987ed0d5e11f40b9851509ee4a3c3e2905b0e3a003c1e240c791621ecc3a586af03be1a3c34b85850d3626bc40c881b0b12032c3f089a907760dcc1ca839905f60c940d781b1134e0d5c150877f22d612444d840b78d5e077c347806b0b26163c03780bb0b0a2d2c4178b030abe25fc4f5870b13961f841b983bb072a0e6411b8269035e06c40d9825b03da07bc121910900ce031a04dc10900d6164c0ed80d1026e1ad424d818f013610845a0831b256e297204dc49b0d6a076c347806b0b26494c3d987430fda05d404d831b20da02dc0658119064a06141ca41198b0a076c92987af0f0e102c1dd849b0d6a1ecc3f6831b0bd2479c51f8119030b0d7495a41198d2e1a3c34d8399035e06c4248877f06ae28dc1b392b4816f17a48f3868f147a29a4192908b072a0a841ae82d08137076c92987af0f0e126c35a84b30b0a2854516837f0192102420583bb016e2894187809a816f1a3c2c2869b064a0e5484683730362289c17a921f209e17ec63e8a2e813720ec41c81db24a61ecc3f6874b0f5e126c35a84b3144a215c2fe814722f647c405b83370f7a18a436b85170b8a046432e865b0bce026c0c2871a82eb126c35a81db25ba076c92987af0f0e1d4424d86b50d1e01ac2c985a30b0a1a6c0ba82fb061e0e54846837303621fc41bf80c915b2102420583a10776068417a82a1209e22ec63e8b2b165a05f45f141a190b6162458b417583b6494c3d787870ea21ad4347806b0b46161434d81a10196102c1dd8175064a0e54846835d06e606c489887f105ea0dfc150904f117631f4595841117c505d606586b503b612cc58d87b30e961ebc34b858506fa17f40a391f1243e1b5c59382a102ea0dcc1ab41a18f661d2c34785930b461a5c43288670b122ca41b9839507320c940d78b1d23d60d5a0c7c13701a2076c347810900d6164c34d906524a6063c3d78a350ea20c6c5228325072a42341ae83730362293c17a82a10fa629b20c7c13709361ad4068868f02122d3418d8bf906ba0e541929282826f0344084806b0b2602ec5f0855f1696299409c837103b61a3c45891310f620bec8488395033a0dcc5c840d1821202ec716895711ca01ac0ed84b30d1e164c05d869b01de1ebc09b82fb205e0c6c1ca8903123e0d741b980d124de246209bc49b0d6a076c95b891c8267413c63e410980d6164c05d8133026e4a6c05d806b0b2604cc09b907d0d6e04245d081d7050e4b3c50e813925962c2a09bc0bb00d6164c0998585031e04dc4d281a1139906a6029820683432cdc14392ed12ea266c3b184210f6e22c209bc585017601ac2c98133031e) (ReplayFast.packedGroup 6 0x328c6db803301260ecc08b85c30ed21b1c82b871d03fa212251bc4bb231128d627484e30ab512a68b3817b01a21d5c20e870f021a02ac2544a31a1fa2d2a389c37d028e1c4a1a1c681068528be3618394945b0d9c05b492b864e182432a485789ce13b415b81528fc315542dd47838a9a154c27946cba34e000a269d0752071103e41487e90fe10e8630482f4865f44242dc41f98d9608120fbc30507060e141c381f719c628bc1978c61014634241d081f9185a08941338d4506722b4453f82d9048a349a1d0c32f014634240fb8a2f1aee0e0c3518693070a0e1c6b985b90b562b9456d82a3159907e60fc832f0146342463081f7145e338c1c1838704ce091c6a2833914fd07e6182822703f10cbe18284d303ee338c6bb8a2f10921ca439083051aae358c1978d6703ee338c6bb8a2f1092415c3e785690d46335c6b983a1145a103c67543a183ee338c6bb8a2f10921cb43769295015630b43c19086865f07dc6718d77145e212482b87cf0e5a1b5437680ab0ad20f7466b83fb1ae633ac61687830fc907de6bb8383070e498c6b383a10ace098c63081f7065e03c461682611a8a28e468487e112550cbe19782611a890cbe42b81f704c631846bb8305070a0e1c51c8d09125628c453e832f146928c613181f71aee318451c8d0912560e1c1c192631ace4a542b383a1146202d43f087829463215c0fb86e50dce40fc3998a3714620a52495cc61070e325c1608a3c90af0c14269c225044e30b40fcc6431ae507de18286a30d260e141c081f905060a0414281f716c6134c49541f9870e0e0c9318d671aee098c63092950ace0e840fc828701e230b41308d451472342442b87d50dda28fc3f08c96947f00c40cb80b890af35dc1c3838324c6359c2b382611a8a0e0466b8d73048e215a0fcc3870706498c6b38d7704c631842b382611a8a28e468481f90f0628fc94e8d7b0dde1f5c8294a3987060e1465c8c65186235b46bd86f9192d07e652082611a8a0e1c1c192631ace35dc2b383a103f21f8651c8d7b058617143f04a399aee1a8c3498381225e190c1218d730b72349c2d5838b05762cea0fccd45070e0e0c9318d671aee098c63092950ace0e8418281e7070a0e0464b8031022a065c94e86e50dde1b1c3eb81f90afa0a2451c4a419aee13f427b8d7b1ae631946848643147f0e1c1c192631ace098c630929507420c140f38c2d0f06012c94e86e50d8e046c08a8d6d08ba325a51ec197142928de1828243048a30b45f38d72946b0b646934a318716349a517c30504da338a516c523048e141c2ac855b0d7e16f2513c63f226928960e481b7097a288e086921a94432124936828b213d28760f480930d8d135e04984ff09ad285e09f8c7500f11b3e23b86ce941f1bac09f455f83ce157a433c0f110cd282625d84bd1391281e8d487e6940b27cc88b84b694071a8434885b893f31abc6d149f58b8610fa4f7cdb104a126364c68a1302722a5a05bc3030546197c2f480b70e7e0b424f6c6c30b7102de3a38751016d27ae3f480e312e927a60ea91be93cf06c484649cb8bea17cc27949c98a460f2a4e2c1e30725143e530850f13bd26964d28418937f06cc4b949af8f9e427a4d4c9490ba6173c0e1848c934b0704248499f81b21062259c4b509662f4a4cdc5210c1613ca01dc03b22f1265e00880b08a1300e4284499585962f423c0c78d0f0125fe89d897d89be45220f0c1e1226d17e61c286090d4d0b962fc869b05ca07d413e497580ca25d24bdc54f0a9213ca4bac52f079d25c6307848e92d70eac22180da92d3139c270855a92c717741594071942201c44bc45d78bb6175c353495da1e6148c97a80650115252e292821c8f1f1e3c3b649498ba2173c353493f847e442a1a0d1db068124f635f86c8927334e469b81ca9267181430184f2925f16548c1491b8c0e12843264919a53a41c41ee44838292126424148fd8d8235d203ec607091d01ee03e800100f503a618980e891db23b454488fd050e2aaa487c52b0d4d241e12190d0920b491c5fd48ed91da0a4c14488ee91db2a0414588f691d746c413e859f266d239e01380db00b209f246fc4e925e9017e1e8805f082d232634b868b0b7122fe34b868b0b790f061e080ce90df148c2ac4867809a16ac27b823322f9216e5048a130512283a1b0caa514220d845544857941e2abc1b48aa290ab1ae43578bbc907700b48504839805a2f2a40dc4fd17891be601886f884eb15b413a48198c164b0a407c6b31769203618791f09007162c8ab44478c16111a3fcc02f10651fc630991328fd314bc85847e189fa2c9221bc3a3086d100e25c84028fa70e7c4f647bf897a353a3dac0351b3d1e6624884a28e9b425c1d747458032007c043474180b61e72226c44d0e822bec1408ba28e830a141478aea8e17362c17b47038a52086235bcfd3046638aa343caa915720c844c54629931a2624144898284eb14a413a45ff8a3e179e28385588b2f159c2b48f448b0b39144f0455f80a642a22a8c2251e2a3c2c95f8f0c89b309b426c44dd822e0ed226cc22d1965133e0268806896f170c2f8447d850a265a226ca8315520a2455b441195722ad424a8ab288172ae455a849b1315102627b84ff200d0dfe3f3802f214d0b56026804b1e4d084601a908082eb05d410842d38f6a461a156c44d0945))) (q (q (ReplayFast.packedGroup 6 0xeac0f191af028605bc8c6839907261a3c36082fb227a09341bd81ab108a213c40b8851109a212c20f84ab0bd2076c63e80bb108d06ae0f183990d1e44f412684f109ca1b042fb86a9231a46bc1cd81ab117222dc887882c87370dc41b2888c835746bc1cd888d111606ac410439b83aa078c06b8b0d02f612a44578835117a107c09c910c86f720f443a885f10da0da4254416f8036078c01084eb02de480c1cd821d19960994043877482df22a41ae837b09e213942fb801b004a050c8d79107092605bc40b88351042197c2f489e9105905be27884e50bee006c0128143220e124c1ae837b235e008418d80c30eea01a404387b9095604e4594816f02f61bfc84891ce895721044288a2d107d0dee061881d0042006c3ba90c900d21074043886d0f7204ac42e40b79086224c40a8b0d074e0eac0e891af016e12ac2e384ef10f6217443b84b901960d9c09c837b02f6197c0ce87090e1e1b5c4008145029243bc43e88810c0e12422e3c4e50036220c3dc81f2895702dc8d78815161a12ac4578b15111912ae0e884ab110e217c25c80cb06e2171c0be88888b8f051c1be8715239d12ae0e8817b189e21a425c80cb0e261eec255886c816f205458680b70196209a05bc815016e207c277c7b9164502de58684ef235e02dc0bd882089df12e441340b7a35e0df40e8883510420da405b81ad0eae22ec151881c816f13c427284ef09d60e9c1d58145029a171c2488607105e02dc40e4b2b89422c3a594c8771042222c42f927311192c9641f8c7d108d2c8e272801b03e52c86345839894eb0da453a4b1d836644aa58bc8b121fa162258ac4b910ea214441a814702720c049624b0f8c0e2eca586c59f074e0ea4071841a8827164c2094b0b81c6417a581c32707292c06193860905ea06c41cd474f89be13a42a4832e81df076c077874f10192bce81c91b295e345bc4e6417f86de05fa576c17f265e4902574ca51174e03445bf4379a3b60de21a0c65f06812b9e2d680d095cb46cc3ce827c95c72d1c24d89ac81db0da40764add83c60e6a3c7c78f084d2b6e142890895b32aa41438a8295a32b4417b4ad7956e0a2c5414ad18a56184c9214acf83122ec2561ca1121fa2a92560c1d522192abe295860724850d362b8834d04bd2aae02d90e895472a4454b828914f5027e04f929295030dc40d547d38fa60e6253bc68b0bc129d635780ec94db138493c4a6983661a3c8304785a13e1e1439d4a5b8c0e310a52cca590b623af252cd0010b5a4032527cd5b203d293621290fc92571b044954a4786022b72522cff11831290e221847294832a2c14588fe947b0dd4134466184da15a4330800b04a115e62bc8f529473090c91549d7876600cc8d4491181ea065c0014873967a02e2433c26d15991fbe303848c8f83469c01980f524d90f0e27683c28f371fbc3e0879a8fa706cc13e47c185060a044a3479b92220a3457747719e2209b47a4476789f61dc2390c0330e2f13ec28b8c7a8a37165400743398e2e04fa129c339186a094a28cc033012602d437286ef20ae1dcc12884cb2141134e3b98766890700d48914171893205240b88482894b035c13e43df8c2646621e3c25d0cce0d6a1e1c25910150cee025833a86ef134c888433b8452493214cc7290e660a62184c2270b56145c27b80b904da1ca439087c70e66080c29f8309052d0b660158866849f09ac42441ff8a9e24ca0fec4e909c6155a0fbc21d21e2017483041c7841609f20dac17b06d2067a099c593078e1062051c1332115013e1c0804f1aa60e0c1ba404f8146328c02781f707060e041fb8c71032e05fe91e932f13ae291a051c04f08da07da027cdc707060e140278dcd0146491468a40a3809e373418281c3038e06d40de80a319e605fc0fe87290e42142c01f82671aa607fc15d81f3127209141218dc1187e09b45f341ff84ce354c19c830507060e1c1368ac283fb05fc0518cf3147a15a4182833904da093a0bfc0a3198209a205cc26d1091028e051803304c631c2051ccc11aa6013c6e684ff060a070c0e381b5037a028c1318c71225e02e449c82d9057621ca05cc221060a090c61f804b01e2434a051ccc11aa60e1c1c192631b36328c08a82c104c631c404a819719de02e2027c4ff073a0e0c1c3804f19e6498c6cd856704c631c401983b3012a1da43b9876f20ba1bec3ec83df07ba0fec0518ca302fe0b341308d5282ff1e442b3830503ce303c1bb817f1a2a32f46db85c3022e10f425b84a50fa61c742f7813f0bf6120c33685190f3505fe08881e70b8a045438e86c703fe0f0a051c30503ce303c1bb8041186234542e2871d0a3a145c28d85191b1237046758c3f0096004c08d817f014617bc2f886ab0cd6458c3e040a38a0e070c0e381b5037a0afc0f982451271013e027845703fa36da027c56909fe303c18283771946028c1d9804f14723452051cca30ad213fc1d68c0f060a0ddc0518d1520f2013e16281150b8a00d41ce81e70ed21dcc3b781110e3a1bec02787d907860a9c28c86db027e17bc2f8817b0676073c6f241fd947234542e284ff060a046c0fe90a1076631c4136905520ae1f3c52041fd8ad213fc1ce830503ce1da43b690570e3a42545208c71012621240fe80330d8d29062b49053147b099c6a94a398ad213fc1d6839d060a079c6188cbd0146) (ReplayFast.packedGroup 6 0x98463f90611bb60b6441f8c4c96ab2d6c34e82fb0d22193c0e281f505ee2d525adc2fb0d3a07140fa82f70d2206dc2308655250d2d560db928696a70f346194b5186020c6c5b74b4f8392071434884bb036e06fc34e865516292cfe683826718b12cf61629114965f350c5978cb09673141c11d90b4966f37448404b2f82c23132596cb2d006a00bc60b4b2d993200b46174b2b8c7e1e9a594c167045248423bdc4bb097a1dea1cdc52507352c960b2803506712c8e66e8c5d076e34fa3bdc52307a51b3e23b86cf0ef648c2590c961039206dc0618106963307240e284bb036e06fc8f689b712712c568f68938961f2c3c18b831113992c3e4c583131551239e0e481c5036e06fc4734037806e050a586c5250ab12c0e8b68c4495db0b9c1994aad92fe033a52dc4bb23d9288e2d58d7893cf4a7c17c49cb897a2d424d4c3991209266e6b4843319c925fe25d864b094525ee25d8d0f209236622f7d1f30bdd256625d8d1b209236f2499c5f109aa414a497c1c9036e12f45118c6c921f1dac3e38a708f0b369c68085ab04da1e12087c1c9036e12f4087921b187514c61e6853091db30ac0b18d5488f341e401a84788f6b35f46ed87b51b4d239e49c8c4102c2329245ec6410ab922ee0b18165184d22e632583348bf705242fd48b79a360b146ed48b38b563692457c04b009a01b2455c5c30b8a22a66b7929f1a15229e34d918286c70d8c6c348a183b604e48e891ce84a7171427e866f0ad217c43ef90570222094a44ec1170879182e30581510915226628186410875224e30386508f2705f48e74067838a0724033406380c61e4a446c1f521f614941e040e181c2009a445c04d01ee35fc4ac460b891220a430582b485330a64424443f822e10fa444c1470bf5221e05189750fe1220e32e87bd0f5e41ca440c69b0d1e193a15cc237057207ca3a7c525108d187e2ea850b074a0acc00c820b03e516be0168c4a8a8f16bc30f85468a4f149c487401b80361d3a43fc01b236907fe00d81fe8787006c1e1478380361e0a43ec01b139521ee00d899a865f006c19748798036239a43bc01b126521d600d915890db006c4bd486980362c623d2c01b0f49179600d85e490c7006c906485f8036301242ec01b1ee1216600d90e690ab006c884480b8036202a428c01b2075213e00d903c909b006c81940278036009a279c01b09e50b8e3b0875d0e961d44171484b8bb61122423c01b0c7615c44e5484589fe201a417c4e3105d20b6187882c804b01fc012417f871205fa1d8c0330761209e25d89a8903f180c41344418882207a421c4a114b521063608b028267038409946c98d861b2241fc23912fd172e35e885481b7006c06d44b5896a172a2a8c22f0aa120f61be8dd88ce31aac33848358d564a2209bc369026d20be27492e882d707540b5482d893647ba14ec227053920ae3069332904f13a49524825860649ca410c3712591207e27491f8903b073c889472f83d21cba40ac31b1fad204e0d882f88f3700cc91f47098656104a33cc68f23210d0e17982f10d1a279a171c34305c519de1a981af16420d5231ec6790cf619da319c6330c7a1a9a25cc0350971157e34d868f0c9914c6302853089d700d408b84b9a4ba42821d4c01b0cca199c4bd43a78a3a157a05dc79b11d902de0ab861321d620a2012c20d25c9008600d85f30bea301200dc86311420084384801b016e227401288250292076c8948139108500961d480ba80432cac1d3401b904a229c4098025004213ac10f83a71646155400d881511260cac90284b8902b009443c814710c622ac38486b12556210a409c8a7074e24bc59146758d7e447a25cc085049500961d3802506522c8a012c025016e1c2425c402591260e9c360839506e6009205bc0b7104913c635f85550c9d02de1d380b705f623f440e8892804b0e9c2788025056e2c0205bcb230cea0bec1d384f1004a204c05b830710f2082c40f4813902a216433a83a709e2009415b881316024aa2409c675074e13c401282b710262c041898892903f0adc37f4815902a21e233ac675103b0c4c43148178c120bda40ac30110c519d617d83a711261b041b98394877b0ef421a90a8834b04e40d245fb83b63682272c4fb14d6145486340bb902a108421288990176229a1d3c8ab10c619d41d3882f105a1c249608816874f218c33a84e5109e17ec0ed86ab0e120e9c6c88e428bf7212c272c8630cea139444986b10bf5139627884e50bee006c012814310c619d4591870906e24b2409c881d064a22dc939887e903b3b0c2f488b68ceb1c2433a882f116e213c35781db06e204e426187b12122069445946758e1217a418d882d102e0dc44f4865d105517ee384912687570c5c1918b4a838f035c0e340eb82fa197425a8aad0cea200407581ac874f0e9c1d585fb0bfa2c9220ad2750ea90ea61d383a9083a107c20a88988e132284384889d09262c3c41288a1093622a238ac36f239e46548f24709892e20920cec1d302fa067237fc60905e51aa628084fd2011171e947915f213d13be36090c282ff05fc57644b99156210c8fe88a089571bbc3b983b0895303c404a84ff140d104e3608394873708ec10e437b89fe06ae2be90970fcd06a634a868b0ca105be28e81a8817710a41d383a9082502de05b889301ae2c34012801b074e)) (q (ReplayFast.packedGroup 6 0x33c27c804900620cdc67081e901260e5c38e87190ed21b4c4578c2b048643446a383b31ab90e5e2b48d5c866f12ec0758b03057641240fd819b00620b346a881170b860e8c06784f9009210cc6a58095066e351c8688459048601446ae8c2b03ce012c6424337897603ac58182bb209207ec0cd82cd0866352c06784f9224a1db484a86571ab90aee03c8d07059a32220fdc50701d609140f980150ef600fc3218b0321a22cb40fd82cd1aa230ac6a38c5f1a920e8c08b8501009a42843b487730dde287467084330fca352a0fdc0eb048a190c58190d1165a325464c850121421db484a8cad0a0219bc4ee8581080103ae03c80670d421a640e481c5097606dc0df869d1a0a412469983a301d6350c2e182bb1a4a0b34646819b0c862ce461382f7197609f48e181e706b210cc1318d2f1a7e317408384fd0ace19bc07886fd126a07ec48a42bb84c2019c15d8643184e01e46829051191a00b425d90491a66045c283826718ba0e8c35081c919ba34fc8308177197608ec2928b6303e505de04981e9009605da15dc067019e099c62e826119ba34fc03380eb1a86012425d80791a0a412469985c3074611442b487690f9e2a541d98d3107e234a2075c06700f2341434e80eb0d22118432a80a081d7019c03c8d050a0610ec033846b1a5201e4682846f191a06fc0e481c5036e2cac49c85d50c8622ec15d833701d6099c1308b2281d71a640e48691036e06fc1cb835901d6098c12a886d020e230a15dc5030baa071434e83a50566006482682f681d71a640df919a80f3019c03c82c305820aec075846f19190aee6588435188903ae0cd864106ba101a03cc06705760b140758d251ac228e4615802d08f6033c1e0822d00960d1c47680790dc61dcc44d846b1a8d11ee3208407848a1a440db840681d70aec16282a100ce07240e281b7037e1a7407582f51a86142c23d80cf165624e424c8cbb0476150e1cd801503e5126603384551a6628243678d2c88f7019c1628d4308c214cc0338b4e81d70aec44680cf00920b1408a81eb0d420724075824314720984868913b04ce41846808d7d09be31fc41f8093073a00d433f8cd91b2a09b4113805303f103ae15d888d019e1a840e48691036e242c23082670782041c07590d10b7204c45968227119e26342d58c4881d706dc0e48267020e0aec09883c108aa033c024822108d62cb44678c41185e300c61e8c1509f6173485087690ed61e443e3889d087e150c2a3854108f6126424a85ab09d62804469819301d5233e46784fb09ee35e2467c04b009212ec4878c631ae203c40b185af11a6233c37184950f9a150a487c0491871243685685ae9217223406782c5054231344858221046e33641338c7f01e2098468088b704da16ac14c490b911a033c02482c5054243446be88b7118f243c44d488d858a0a8435081c90c86141c122826104ce43440f99061002a115c63f8131165a22dc6808d7d09ae313222bc1c50d3a19042fb833309d2451a15dc0670576115c646872d83361a840e481b70c8609141308c1704ce2d9c8308c8718a2041c136822501e223ba22bc1eb00ce115c6228b031a660e8c08d86431672309c13382611a7e32ec62e8cdd009600ac049817782ee02e2352c01521a910d68b68d42876f16ac4e742bb80ce349464a916d0335019e34881b705f642340338b550c8607240e2869d076e0aec39681070d4a0bd4818863f111a329460b8c51086a059c07882fd118d22360e282fb0d3a0bd45aa8643057a2cfc61180f102c2231c17e88ca8d4b019c5aa85070d4a1a8434c81c90d22242c446823b03e6005400c821b22a20e92485c0670baa06dc5aa864303920edc15d872d020e071417d8691211a141c350869d05ee09f481882b5003207cc2aa89608e5b019c5aa850705f61a640e281bf0d3a00fc133826303e632541ac823b057a0bdc9228d0685770edc0338b550a0e190c17d8699038a06fc34e835d058e0aec1c58c890baa10d401f826303e60d6411d9268886b305c0db82fb0d2242340e484bb18a2041c0788ad3128a250c465863f092e239a1dbc46f00cf2d54283864305f61a840e481c50d2206dc34e8b5b03ea0bdc1db90b5211a09f421a82bf0592019c133810720a2316461182fb0d3a03c492a84f112c1019e17d80410d3a071417b86430d3206fc0338d06886b0bec5aa83b708ae010434e81c516b607d417b86430d3206fc6df84351ac20aec69080678242470c1ac825b004e282403344358746313402581f503921a8413e81e7097606dc1338261020e31fc6808ddb005603c404980b904da1cb4486890b086a1b4a1dbc2fb0d3a07145ad81f505ee2d543218691036e2dcc1db8c4d165e08a44c382fd211a26221dbcb550a0e2dcc0f9803f0032434417d869d038a2d6c0fa82f705960afc1648c991912314464a82b104c20cdc64383b719592dce0db81c516aa190c17d869d16b607d417b86a103921a44110908d04fa40c432884f108be2dcc59789cd05fa26ea5b9cb550c860b2c64c8c170a02012c81490d296b72d545ad82cb057e0b245b38b3920a232da5b3c5070d4207246418c950476149413081f320c22d8e00a821a96b72d5428386a10392336459c823b0a4a32c40f982c7002a35848d0821a96ab1a840e480cf03360b2c1638b55078201440368d6104ce) (q (ReplayFast.packedGroup 6 0x13fc07884ce80cf020c075807900ce004c348869d019e1934028806d046e099c19982e703f501e60fa81c90d4209f404180eb00ce004c348869d0576012c112807921a2099c1308245019e19340248a5b18e6372c67a80f10b5615aa03cc08301d62c0c112804b00260d74396806700f20b440b18337019e16bc23986e308621dcc44d88a8866f020c0758b0300ce004c03c8261048a260c239826d253e336a168c0eb1606020c033807909760ae468b42bb85a207d40e486a104fa020c033801301d61a4425d869d066e090c3218261019e193415d85b9044e09b45448a8b150e2a142d584951b950cde04180eb1606019c03c84bb0572308a168c08301d6019c350869109761a7428690d10eb2091462085b91892033c32683b68577020c0758b0300ce01e425d8cdb0573412423940bb873a0e7c6b24083810603ac009835d16061cb435081c90d22098483080bb0486190c24f883f019e16e46c98cc50b56089c4c640bb8106117c05d80cf00da01240758b0300ce2cb415c8ddb189235e427c810e857303ac5818b2d00da004c130826706ba1cb403c82b9185e22a46318ce50746045c0bb42b980da0e7427b804900260984133806700f2043c626827f182a307c2e18c10821f089c61c40bb8026098413380eb1606282422f8c331b26319c6748d65165a135a041c0eb155a0ae427c80bb01d6004c1ae8b030e5a07240db8267021a020c0878c491b6600b4119888a821f02ec0e481b70026099c08680830d421a4429985b7125e0b6408740838026099c07584bd048600e489d90d10106138400e914c81770ae427c80ba857314cc075801306ba2c0c39680670d4207243488ddb0b7216ac133826118fe418416c8c4d048620fc4c6822700a102ee05d807912b203ac009835d16061cb41f883e7115225ec01a8bee84ff12ec61190491879023602981e7022e01241cf84bd14d613943b48c290ac21e44363843f011a0f6c1f18c3683f703ac009835d16061cb40338079184622dc16c8c588177170c075801306ba2c0c3968117009214cc1cf86a1039206dc25e80bb006a29ac3b4876b20b61e443e3843f087a375429e85a3085e099c1f381fb04fe041c8308509107e011402887ad03ce0f641eb83bc84ff098400941fb809222cc29e40bb8b8603ac009835d16061cb408b8049073e03ac009835d16061cb403c83f107ea0f9c6858c631af235a401880950ace0e9c661823705ce446c1358aa104c23392033c0eb0026019c44c80cf00920f0423580bb08de118451c826701422cb430a81e9185e13ec11391a483d306dc0e48107019e08b446740678bc601e4033801306ba0b443a187ff017603ac23081c9036e345c59f8a3904ce308c083816301e2236446888d30cba1abc33940bb88de03ac03c819b11323222059c46108d635c204ec23f1a79004e03c8013013a115494f8d20813b004c07580790d321a440db81bf013a34846898d0706ae28e42858c230166033c1e080bb1a160fc42dd8d1b073216ac5c040bb845a01240758b0300f23224016827e816703ac5818079191200b408b83a3048a43440f98d0b002a00fc3bd8c591a1a065c02681e919b610cc68784a91a35027600980eb16061a640df809d01660d6405d8643048a141c86881f3165a005400c803f0ef60e946ca8cb11b7e31fc6808c4d1afa0e7c0268117032e07a650e86e50f3502ee05980bb015609a205dc0cf0d3206fc0598359002603ac05d8243147200e489d8c7f057213d46ed805107de1e1205dc699037e02cc1ac801301760fdc13440bb819e012407580bb1b7e31fc6808c4d1afa0e8c01f889b0572376c3b48cd9207e114411691d70b820b5c15940bb81d6175428583a5056600640f98329219d02ce04e801301d61a440db826303d2033c0cd8049016628e41e080bb04420e640fd8c15005a11ac631827f89f630e20fdc3c1039203ac0db8a3904c6041c0f3819b086612ec25e803103f630f461b83a3022e025451f86e50d8e01140298b5283f70f040fa81c90d4209f40cd81970d421a4407888db11c60a242dc88e8817707d435081c90d2206dc2dc8399020e09f405d40b384c610cc12680eb089e31fc0598c4d048643446ed85ab0f6902ce0cb8031012a36fc08b83a301d622bc059823719b2079c93b40b3915e00c404a8dbf022e0e8c8688d7d09f6226c3b4877309d61b1c37780b3106d07a6131824d002603ac5818691036e190c12290d1165a0e640f4844f18fe31346be84a91bb507a607586410669027600980eb1606354464a8d610746045c44c809d04c6317c2198d4b012a03ac5818c950026358451c8c2b005a01e403382d10e7e1d1c35081c90d2212ec0db80cf07820124457822d03ce07e4369826b0e4a475c8b585b90732041c4af409d8026358428585d501d61a8434c81c90d2212ec0df8359074a129c159801904fe07cc1228325065211846aa85b91339004e0758b0309760aec82481fb03360b3419b8c5f04c633840f484bb01d62c0c15d904903f6066c166833718be35746a881170b860e8c06784f900920e5c228871b0ed21004615802d115e226c0098d47013a0fb46a54401897603ac58182bb209207ec0cd82cd1aa2170c1d180cf0486434489d8d4709be139433f8d48866f12ec0758b03057641240fd819b059a354408b85c30746) (ReplayFast.packedGroup 6 0x323422f86150b860844694408d8392071434884bb036e06fc34e86511629020e046822f01d6020c4c540eb81d6118c22f8b2d0896023403c8067002612ec0b08b2f193232842e18b3681d70234041807900ce03ac283813502e242d44734171811a020c009822f130904d603380790106023434e86910ca212ec117841081d71a743488651019e066c11a89fb02c2263a046c4bb011a128c03c8c4d089630f42e1845f185e14042318b2d0026185488c408d8d3a019c34880790ca2004c62692331881020e0338691036e423403c806700260714348869d010619445a589b713f60bdc11d80ce810701e403386a103921a4434e80830c9e13c411d827d1641020e225845f00f2019c00981c50d3a2d2c4db82f70476033c0cd861b189a35f46df8117181501e622a806700261184237846b00f2309c60b8c2f187a020c620407988c211ac2378b2d08aa019c00981c9038a06dc0df80791a6634a449c8c8d1176045c19c407988c211ac2378b2d08aa01e46508d6f1b72023419d8b33045e04d2046c6e309a501e6230846b08de2cb4033801300f202340258229165232944738117142d0236033846f08c211ac5968079011a004c65288e7022e0ed427f8dca811b11bc03c8013097612f40b3808d1906444464d8477136102360098083822e2c9203cc46b08de004c64c80b302c20b8437a86cd0f3e0cec11e85770939019e00984bb00ce08841228237019e066c028804900f200d427d808308c2043c62085352349020e0338245033608dc0288079019e13ec01a83ad00922c0c009810f189a020c2398c4108621864657827e810701e40338245019e13ec11b80510442066c01a8049021e0bec2258c3d0b86045c27d80350092043c00990a1011a0ed410887690ee61e4437d889d20ee073c0b8407980f2019c1228a0301d6020c03381c90d4208dc13e80130d2206dc1318261020e26a2075c69100ce091435085b9046e014413681c904fa033c00984bd15922b2c56685ab083e0fc46d9408380ce091406786a10d2216e467e85ab002607240db83f707e2041c4e58cec80f3019c0e486a1046e09f41228051019e004c34880790b72288c566826d04c6339203cc067048a03aa033c067010601e486880eb985e318c06780130d42072434881b7020e16e451180f1124d020e03c8067019e1a8434884bd007e0fdc13392291af2351c6178d7d0cde0fd41f785b71ad635a42d48abf01d62fb203cc067019e066c0c6803f2452020c22581e909f600d4249804921421dac3e38079022e30f45388dbc80f3033c27d819b006a1a4401f922904ce42843b787d90ee61bec05583ad073a012400986a102820fd41f785b700f235746d28dbd0b863074397826319f901e63b6909500f236646a88da90ace19bc240407980261dcc37d81410ede1f643b487910092170c40d89f500f2352c6a683ff0ace16a445a871c83d331346ed889b0eda42541fa83ef1b6a26046d3418d80ce066c04184610896063463f82bb18dd0636041844b08c2019c0cd8035073a033c0f487690ee61bec0c6843303f622bc15c8cfd1b7a045c50e42b980ce033c1ce808308c2112c0f4876905a207ee0248c4d187a312460f85c308a107a644d83b318910636033819b019e020c230844b03d207ec08b84fb006a0e740248013097612f40a0813f039e063419b8c4d1806312461b85c30766159c50287690e3a19b433581e710d60ae44324337806a045c1ce88af11361da450e833704c233f219bc89b05a31dac3e3804914e10aee00984bb0b86374410841fb8106112c03380cf009230f44638dbc83d300d400981e9115e226c3b487730df61bbc0fd879120ba13ec01a80490026301c6ae8d4b1ac235441ee80950ace170c08b8a0520ee27d444e8437042204fc355866b039e06340f382b9880601b20fdc1970282004451f41e99856313461e89f7219a29aa075c22d07fa08f2041d0d100ce066c04180cf00261a4425d869d1ae230bc29a816316962614326822d0781020e03380cf09f62c0c04181e921a22cb485091a301d507a60678013038a1a4434e8455253e19341998b4b05f215dc0fa8c4118e6372c16c883081d743440338b0301d60f0423940eb81062c0c8688b2d00ce066c00980eb0aee07a462040eb819e012411390ec8107019c348869d007e48a4133864d007e48a403380cf0d421a4425d83f50b6e47b46e78d551b9636ac33785a917bd01e60098d4721023582033c50703e6005401f801921a22c0c35081c900ce09f403c835d0e5a020c07580a108ad03ae041897f038a1a7423989e70665020e30a86410c9607140db81c90d4209f40838b2d002612ec258869d097a11cc94f844905f217040418923123e2484492891711ba240c49488c5092e0df430081d50b161abc44140838026020c0788c73211e31fc631816308f1020e0098c2f2102313203cc06721a22c0c0e28691097606dc34e839900f20cd4196864105720be203cc691036e0e6445c4067836e072428381f3007e041c00a86a10d22451483082610732004c5498b35051a2472009c0eb0026019c041824521a1004e03c801301d61a840e482430c8609843ac805120c225f2041c079010603ac009835d16061cb435081c900ce0984122850704ce41840f980150ef645146668c1b19aa330c6298cc502c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c48e45ef803e411a2eec94124aa36bc4a845d7945a2f622e6c9c3145a26ea2e1c8e512ae233454089548b7f2d845d291f7139916de0ed88ca8b3b44f43478d748b1745541ad84b78cce13ca0b2c4b71bea059472545819fb2293a2bbc2bb079d151e308860d09e514f62ce859910fa157a29cc6b30d6a2f5a29acdaf16c1100625284008a4f08cc24a44f196c20c044e644b582ce12d2275c7f10945133e26784eb1fe618747f544eb8c36188c7f744e582ce27820b6c16d0f3113761c98395036645fa26bc04b09a703dc98544cf9f563e9c30c8fa4897b3a940b08f428977145c2d884948973137c10e44b782ce058477644b582c23b32258cd5724ce1c92254c01f10f1129e27f878f0fcd127e0b1883b09721dcc00686e30b5d127602d897515c90abe15784f2893309b43b3449589f631ea240c4fb190111ee00c83d688ef078c08644578096145c3fb4451945e0e543608556889f2b545d2443f8242009a21ec569087713fc3a6857c80ab01549054013802621f221bcb4b23b2264221acae316950e9e02b83a7010910ce346869b0b7910c616b816e8843062c0334411902e0bdc2908556880f091c86844038ac20f8a031c87d00c51006042801f10fd0ffe5598ab5092e262a1edd26d143a1b921ecc90912820a0447c43d7836e0ad21e0c8f908422ac21d4c383075201b21dfc031141e4a721dec3fd12310ede1c086c3037d0ed65a48b41083e2d1a1d3c0c315350dfe0b0822f06fd0e5e015908685a70b4c4584347a55a0c944e2868d04ce1c2a19dc329015d0ce688283f880c3018402e8066866f0b1463542e18db6433441942d18c1248ea0b4c1d3062605a2003c0070e9d0aee00385268573001c423427f800e18ca11ec00712c5027e003809e83f7001c32241e9800e185a0e5c0070bad07260038948838b001c2fc41bf800e208a0dbc0070bb9066e003885c824f001c093418d800e46120b8c007215d04fe00390fa8257001c85c40fb800e18ea067c0070f2d01e6003906280db001c3534067800e072a031c8770ca1014600385be8093001c03183ce8027001c2b68846800f001c009819a800f001c009c64300cd001e0958079006a033c27d80fb0eda425402883d50866012411580070bc6004a003c07909f6001c033813f00da376c51c8d3e827f019c2278a3919b9012602883d5000e01e401a80cf01f61db484a84fb078201246ed844f00db16a484f4049819e0f04028843300f200d407d876d212a13ec095806d002701240f480130a7618646e5909f19e901b603c8035019e03ec3b787d90c3626542e180128093124c028843300f200d406780fb0eda4254095806d027e004e0038079006a033c07d876b0f8e13ec02480130a7a08442d485c512b104fe03c84fb0a76112c678909f1b7901b602883d500f200d406780fb0ede1f643b986fb0ed21e4427d806700d2004c09f4051800e01e401a80cf01f61dac3e3876f0fb21dcc37d87690f2213ec024806700d2004c0288da50b5214f403683c11b4e186430d8d9d0896366409fc1170b8641dc4fa84b709ba22740e7914302921c12036c0cf044e04aa028c00700f200d406780fb0ed61e3409580670b62089c036805107fa109c0739102825701e401a813f025603ec067413f82561dac3e38079019e012427d8541000e16c4067412b80ce091c003841d0d421a4425e8ab51562107c2de8ab6811b28d42fb4007811a04fc00384bb094606dc0e281bf039224e403386910d3a00e40958a55211a2c62095c067038a1a440db869d24a20bdc84687f4800f04fc04687a71b560fd40958c73194a45b4003412b80f200d409f808d00ce01a400987a7181a05c46e788330ed21dcc3b781110fb207a46dc929f031a345c2e284b518d608440958bd283d301e409883ad086211ca0c6c07908aa4a7c6e780eb1a2d05c651c8066827f04fc0338a3908c2019c348869d0c86195209fc61500f2004c348869d027e193c3288463089605c40c68c9f194232c41fa85c318a200cc840418d80f2019c00981c50d2206dc34e81e90422170c0c68d3283d3019c0e28691036e1a746a1818da11a43dc29c82f682e3091c033413f827e0bec30a80790c96033c0cd804909f600d4850876b0f8e14f4046806700d2004c25d8b43168e32a44d6413f80ce1a4434e86430c9902ee02c82412289020e1b781e080f3020c1f886a10d2216f4041807907ee0fc45124079810604fc1f880791b6a36cc6d584fd0176114c6d4413f88be020a05dc07901060fc46da85c307ee31b4033849f1b0a11dc2368c9f022e00c409f843c8107019c3218067093e359405d80791afa22ac00984bb019e012427c8083031a35ac1fa8b451686218463183bf02e2001c01883e71ad20f5c38c83bd0da60454454418d80f235f427c804900ce127c6b280bb11560ff46b4843319ca35e42d48451135d02ce27484e30ab101e623584bb00f20d1c6b891ed00f20d1c320818c80f302cc249846b08aa35bc03380130d2212ec34e84bd0aee2d2c32a8ceb1aca11dc03c89b0831b019c348869d147219520b8c0950126266a09fc1170b86004c3ca87910df61f7c2f7813e826b05f4560408d802601e44d64083802612f45a04079802612ec62b8b4280cf019c03c8083011903ae2808b3c811b350c00984bb011a112c23184a31a66) (ReplayFast.packedGroup 6 0x15a0c3c1870b1511f634d86988893137c89040879696021c5a58a8f061e26121c2c87505031a341ca40598c5201644d0828113a50d260138067824a019a02bc0570e8a00da186c53d0949062e34d81a080af434402b4059851e11f202bd22b0c86016402b88af011223f4226805900ae1d1444091e9007221e202bc0590112062c8f4830d15ba015a186c08900b20cb43a291e9121e00e489d92510619062e321818a86472d3459380d11455062e02c818b0d821d141c083232456157c32443238d8248ac48d430d90a2138c1a4418b915e01641968385155620a43a2818b089a14f425480390bc9062e3208719013223b4095417191162a8a02cc449121e0224082805900722482043c3230619016604384a3089222bc044803924a21fc4226890f007204141c3805904aa062a043c74523d211244878089020a18bc8f6804f0e9a0c444e28039010e0dcc0b8474f95260c6c4c5474d800a44ea317d1e9089222bc0448aab007218bc346869b1aea239a224caab06661d3419a83810666243c044810501fe2aac414913b1472138c23981270891192636d8098869f16ac804405980b2332a02bc90f0072021c02b8745020a03fc324832d071e0e621a4c10501fe0e14304874f0f020d2415b834f04d124861c089c506e6062a210c2ff13810e3e1c0838f06e61082487d0d10112243c490488b91160a3c1428ac4924344ec2708aab115e11348f491df2299247e29284a4922b4b340e4491381b211da487c74500722342445cb3b05022b32430c861161e222c59a490b85f6194a308c1c50c2104b6090812c9213242454b88f1051629ea484c90905060a445664909924e0a1448148b78d82182441b430d861a269a0e1c1c30c1922d657991de90b722dc45a828f10b5085612c82148673139c27083388ab3139c270855886c72e8c5ef8bd706c62e1a476c4e325a9239e8f4874510f2113246dc6950d16193245bc8b714ad23464318476919f10141fc48cb8e3204aa45ccd8d14c11a1e45c8686918f0a2c53e48bb91760a141488914917725bc1418b12917322e41428291122522e6588828312d91a1e5208abc86230c4434348b790b60a0450f48b590b60a1450c427ba19604fa02cd22500b2488c06b827a842b085427948b38a8e21d2457c42d0111210e39d904319a520de193921487531afc1d445fb892e17ea129c2c304a50b8601a82e0878713841e1482f89da20ba418c837106107e60ea907282a30544421413f83ea04fa0f3c1e703f122ae0178a06915315a41bd48358bd220d244ec22d20b10abe0c382ae91373d0421e8fa8867313b419c43d987b20a0c1468aea8e9f375c3a7488d82f6473a445c31d135921968a28015216d05fe0bf8864910712fc532486b90a20bd2432d21d174d1f064e6813914a10ebe3e083ae90c32c3c54944d99eca3934810900b09b23cca220c44109451fde18989e285331dc414c8f4889b71fdc26d8fd490bb072c246484b84c24bf237ec9b313fe271c37e8a00908f096c1ad41a18926068241dc30706262c7a1acd22d05fa0c4c4dd42af855e0d62094cf11044a38aa033c12900cd20de111830490630c141128c249047388c1128f088fcb2ad40f08aa8885b1f94216481ba53a462c38f47f79f6239e47ea8fc109fe00cc2be918b25391f963218a788fbf061c081447b88f607ca3daca1115760dbc55447ad8d7e193a3d3cfa70466388a2b5c04b0a2e15aa0c5d1e90e8a021c0b8c18b02e11e56515879514c91e7e13682988f370ac422382b28f331e64530437997b629845d0837914c2459c5c246278d5617a431345d78bae2f6a3cccbdb13be2dac5a38ee517090abe12e82af06ad1e5e427848c8deb215437a47959492299c5168a3a8f2329945f090fd17111e3e5f08a6514622e223c2ca2b166a0dbc5a64781820a03fc033460d8c1a01b200dc6bf00350186030821a8ef734ac84f469d8d2a1a723bcc5d510a91d9e0fa8219027f0c1409f44f989f2115a0dcc1b9015221423a7c38510a2009c033812905f11996508898b15762a4c4108ab4863f21f4326431187560c7c188831913a90c7e18f8b4a8cab0544332431f86460c7c4d544658c9e119432a474d816e128a22bc22d08ad1d1e3c790c08e8712841e5473fa3da1a842ad43fd87fa0f743c084268e5f2aa417e8a9c8e5b3fd47f08ed101d63dfa38dd1ed0c2e25d41ef4719909611ca385c01d21e51c1640a8a3a843f25c410f46fd945a26f203dc77900f506164e88185176d170e2e189508a13475404544378a122d62181c43706060c6c52343038606268a37ac57509e51996221848a896f0d6c33284b68bef140c0e485f68db707240e584728d4f1a6c34786508d43148c4b8460f870601b4067c0cf0c1d070e34f81c3091d1a762ba887a8d331a5434c43038606264a34cc5750a8d14264fe813914dd105e03f850887c30f8420b45d7970a2dac2eb8b468ccf199c1eb46918392433a168c6c105a119fe11782231c0919ce03082168ccf0bbc174824a8caf1a541a582f88c8b01049844103820603f4033463b80ba0872254c01d095118ce5548daf156918662ca83870d7e21dc036461789264cf2308c13f0439182e3bf860a8c1f199427944a9802a12a22fccbdb0bf22f82306ca370c1e13ca300cb4d13ca0c045b845f9969a279440a8b708b87)) (q (ReplayFast.packedGroup 6 0x7c1ae801d02aa01bc20e80fb009e128c3f88261085a168c2ee8d5f053203c4712843d1c1901ae37a81ff00d501be07d806f061503ee133801e80d738341128ef6803f03ec00f82690852101407d8155003e04cc00e842d0b46118c0db830500d63ea47cd8c791f3d0c2e21685c2860b357c078830e836f39cc207830a8267168c18240fb803e055407d84a3086622fc283826907f2112c05384050b2646cc09989a524c6148c157855b03da009a00fc01d003e0c5c3fd854b04c616cc2da85a307d206dc3074317803a10b40e4826320dd02fe1f48fc0803f007405f8221003d01ae978806b11c5007e00f80c587a21e1205fc15501f610cc00e842d017e0314251884f039246cc045895d12d61242187ce251bc231e471343059c5639e407883e709b500760aa801d049631a4332401d860a0f9c00e42999bc239cc4548e64803b28bc0aa86c3211a06cc04583050b660c3c027906b053209843fd8221094606c41c085a30d3a118c225801d21d50a662518373070225a4283855b21961832027c5a31c563f540278e7901e2098414c430f84ce28ba022c8f3102a23c200ed0f3090a011400e806d069a0c3c7128fb51e163d0c73980f10f3d0c3e1ce840f06160c3c7608fd11e96357c08b83da861f165c6cb430b9cfa367c73a43058d8642340d88a2f02aa16f4219906901f6163c133914d0e1643aa0e8c1d11cf509961628f6c845b00cc6cb41ff806607de2b48d96837307040dc41d19bc239cc0178e5d0a2e39ec24a8e7282cb07444694087861e108404341558926001c12585330aaa47b43f88155030a10d44db81ff04c241bc21685a702ca07dc8f287610fda08b45b58bd90bfa189a116c42d093642f44aa41ff8926001c125855502aa061421a91ed0fe226dc28d842d0b4e14cc110816503ee0db400f8d23083a16d42fb8cbf03c22f620fbcbe109362f6a0b2c9bb13c627942fe92211826189a0aac493000e092c2aa91ed0fe21fec51789730d8606c440c88550b7a10740b28373086a2d440aa86fc82cb1b0c24980070ff6092c2aa91ed12e606c440c88550b7a10742a584f30ac228bc3f883730926001c2aa91ed0b4641ac0b290db0d4a43cc32a4165892607dc37e831702ca103c6cb41f78e9e055621a89790bf243f44e1400782aa001c9098d8306321adc3324155845a001c9098d8303ee47b40aa83ab223e1b0c0ff830a845b001c9098d8303ee47b420581550756447c2ca86c303fe123c0e0912b22a20984114c17f0f4d07fe2ca89eb2072121c8a892e283ef001c9098d8303ee07fc114830f05ee06c44b9831083ff47b43a2862e83ef001c9098d83085a168c634840b1fa608b47158fd51e2213dc44e826b0ee207241328a2e83930f6444d41258d4213cc43d885c81f7013c7158f11009615ba04cc25d09e5013e33f8128803f3e847848e231f36135c7d4400787c6006c003801f07c61afc02781a90d4e0722027c01f07c6153c02788550baa1bfc17f404f87c618c404c804f0a9e006c35f82b9075241bc03180fb0dfe205c092885681f70bfc00f4099803e0f8c35f80990b6603ec0d481c9838a0bfa07dc01f01f60ffc3f882fe81f70f8c04c85b30c620ea400f854f00361afc41882b9216e41bc031801910ae0bfa04cc3e30a9e03ea00fc3e300360264003c1c90b66001c00f41c98a9e006c35f893d086616f487881530ef2194200fc6bf035219440e281ff10f20862003c5b303ea0c1435f8631000e07241d481f710da007c89581c10c3e0e8204cc0991c563c4411286648adf3ec47ea84d389a63f2204cc3e30d7e02641ff86070ca21fc4549854f003603ec2d98827075221b415983c3153a2a0c55282a31a063bfc15c826d1e7502661f1854f00361afc3bb90b5216e434400c80290dea026407dc01b0d7e22bc2de40998b6603ec32886030c0e026207dc8310a9e1afc2d180fb00c615bc6cf87a0915f163c031489b95b223e21f1c31907c61cfe283910a87c7141c868888b0ab6148c1f18e2b1faa3c447d88e791b5a0894078930a87c7141c2ad8523216e00a400b8a3510aa43444b485a308161cfc3bb86f50382367c3d083e308521062445c03f216d21e612c81f68f433c341128e268eef38bc1128f148deb38941128f0a80bf017c4e4460f82fe1dda0dbc3830c1e1a5437a81b706a91dde44d8f9a8e9f0c5c21d92008e4310b42ae422b92ea08aa1e0c3c115690f2e2c481f8846b151c17b422b8fe20f2c3d0852b05ed08a611482351c0908a611582291c9108d611a82291e5d0c3e187898a845b38ac7888fd31cf23ec41168720861f2a741878ab88e9b45d427941f78a4a07da3a2c7f1011626fc3fa446d88da0fe234cc54705e5160e2838b0c8a5b00bc03a440f805e00d46f6416582ca480218bd0bb1c490c2e41487f4803f451400f885685ff0c2c17f8316875741d481c8489091614b42c14155881e085c3f4821902aa25c218cc69907560c644d646998e9e2ae218bc98b06022a7217fc31705fe26ea18cc3ab0632278a185cb1b135a0c2c549464980ce0ada0c2caf1030918be8f6840b086a103c210c3ab063210821e8c3d1174e0dc45284629822a045c7c843bd9d923b3c7638e570eee0ef21e8c36d26190aee15d83d08b17161409c88b88a7b063c1b588b8895309642a342bba1960aea02bc0890186) (ReplayFast.packedGroup 6 0x11cc3bf835701de32d41ab830a81df11cc3bf810b083a1e640f6826910c60934521832323da0fe2024c10701a6042c20e8d8b196a124c875804909ce03bc150931c81df0cfc2fc80ef145625e42228a6081df0dc45a580ef168d0cfe2fc833f1456220c530433f867e12145b5433f867e2d2c077c9ad01de2c6a19fc4bf089d04b6070833f08e6042c20e8d8b196a08dc17d81ef03da09a41ad809902fe096c12e8363025a41242ef80270792182a1b1c3570d2a236c94c435b846e129442c830d0d3620bc94c4099885a2eac91781e10b961f0404c433f8896124c08580e1083a08dc17d81ef04d20314126842d0fca129442c82550d361a5c1bc83630bc207841508a51067e2dfa174c1971d1107a6136805313dd079e1cf826d00a6079a070c0e1029b0fc408540e1846e0ba419281e903c6041c085841d03c6480c1ae842d01ce07b4130837310c6290c8f684d90bf2175c3ca814d01c21c148138b2683d30ba41c8832503c6041c65a8d8b0eea112c0f185c9085a07b41b9886303d204ba174c7f508e632d4174832911b61dfc42542e98fea11cc6c58cb5046e10b4198856f06ea07bc0f682610cae10f41ad800f05d11fd611b82611996042c17d87f4829b2da44ed814d13751fd6249835d083a1f96216922f25f22eac52887c1139a172c95c47df89fe22aa1e9c3df24120f4a3dac04b100d1e962b485ec8f43139c98e46eb8dd604f21a7c34f200d1e161298e1c8ef3394c1668df48e9f1d3c76b47779c9e089479a474f859a403a2f6c4fd0bd91d36017920f0a591d161478a2888ff140423f474197ba298c87a8bd68e174b043c847058bd21e4237ac487152519ce32088ca8b4f0e0465a87750ce50f5e2d383d683af169c37a81d7128905960e781648e072a9c53f828b11e91bf601f81f28deb169c1eb89d08da3392c1128f308d6f3d5c0498e888d4300cc6ee469f8046110c3cb460b9052182a2dbc20b23650f5e0ef85b687070e0c1eb434ba25618ec13c41c3831a0d2c0e1410f89f6043a342ce35044a3c62311c62313e515ae112856a837b06f4342410f805e043a330c2270cc1199e34686668b7f26dc2df469d86e222821d7c501075d11ee913847a8ad716ac2b54685835e0142087c517021d05de01581768b030bec2c04527805e149a33fc39514d20e4a33cc3031e260a2c817418d8d1a0632311c0330da118765ab8d810c3a188c80e465599922cea169c2d31691017681c8b0b00b90fe61fc8fee8bcb08342f242498492015a317c0190c4f322c2748c908c1f24743428b488697176c24442e985d20d2c03640dd81ba10621c1c38305610f8601380dd07c1183612180568c032aac3a091b3001d17761c187de8b2f00240bf456f87221b122a8c9b5118a0a2c4c84547847e2c321e6c8bb151a2afc1458900874344041d040df91d6037c07183cc89e3202c8aa80da89b725bc1b6894687d30d9c1b883e911c10e861d0897509be43e226bc2251be1125613b867904f1121e55d8ac31569106e20d8b46890b277c5ec8825168d113e41089e2888b1c14532443d9016111406dc0db04ed07460e88365160d0fa614883e88843089c1198e0a883726b45a591dd1635103e4638a9e87f30fe416682c51ef50fe675582c31d990fa650f828314250eae5d38bdf05122bfa1a9c3530756254c147894087c716c44a943db801622aa1ecc29316d90d4e47c8aa905262ada052cb49166a0a4c48e4009807a0294004811f06a50eae148828d17450e8688089751016237c13b43598082496c084434d8a8e0c5e82890db023a0be2187d21b1fc9042613c880b04ee1a6c34b80db02420422185d21906164704533430b86e20d945c5430586e20c1210bc095115501763f482170e06017420d430586ce283217fc8f9156e109455a40e18a721abc35c8c0081bb037407042d3923a10945a3429990a20be213dc27b043507fe34686950d3618320f4c2b3259a08f20e8ca7306ce292a0c6c6950d361a7c30640d1956a2a9455d80d1142105be3da87e482ab15a42b38f4e8133294409a8b9e803b063404c801c8267426c0b7406b80320ada00ec18d0e99001e00e801b000e1afc909864f0b72013e2c7887c803f48b41ac84f0800f007435f842d0aaa001c40b8609106e070404581c8800f00742aa842d026600742aa82ff003a001c2aa81550b4619943bb826704c201ac0274007803a155451790f702aa10b4003863703a210742d983a903d2222c1b0801e83d31afc2aa80070c6e01b41d485a30eee222c85b8269002e15c412f91b3080a154418741d1945e1554216893d039104ce1c383810391007e7388e23104603c400f40878dda000a00ec01d0266092c04387f50fe2128c003408792e606c4043921305ed04ce00e8133036f113c99287f7169504ce4b981b3011606c451783730d860e0400e815506321fec133826102661fc490a834309461a6c0f480a1025904ce21685c30606175c3ca860103f21ebc3c38e1309461b0c8f1879b026610742d981b710060b4c1dd83d50d3a43aa0dbcbc713b20c6c5a041338f4a16f207dce0904da385a037c26d1205013e6f082251cb90116136889c803f23dc6d788fa803b007c00e824b0b7631a400384a30fe210b420e85a3008a07444c58ab51572356454e404591fe230402288fa803f00741258316803b))) (q (q (ReplayFast.packedGroup 6 0xba417b906f029e26dc02f81e5013d017e86d812304ce28bc131803d0b2610a421985bb0b2e190c85f80070a96119c1f6869f00be0b6a17bcb3924950ba686d811f023a1a9413382dd145e098c14c86bf20d6079404f906f167219d216ed16d24950ade41582b685b73e947b58f091f461b3c7ce429987020e1c14c80c312c10a6635186930b720a6401e90b685331a8c34985bd07e60f22060c29905f203046c5427180920cd2137c2e91dad093e93280a7069107fe7e68e771f423f3c75d86f91f8d05ce0ff848880cb0194708824f02e614341218f450472190c7ad8039085a030c7ae85ab04de0fe49028f1284df06e423e82f682e73d740328e110c863d6c2d58f5104de399c080817284df019470886431eb6093c11c8ef90a2e0884240424f80ca015c708406580ca0816061826880cb01a4133810b00ca0fc47a84065840a3d7411080651df2012c073930a840b019477c804b01ce43447a88f5d032b0894985406580ca3d440178205047606547ad4205885a08142c18f5a840b01947a8802f032b149c7ae406580ca3d64286842d032a3d6c0d5c23b16190656034931f07e6399c16c8f5c80cb01a4297806514a60f3a0c8d0f3047e44048a2407b8a064a5a000c00104ce09847cc8e6f1e7e15a403d8e21005603c493686e50dde415c3eb80b91092335c783826b08b23e5a03dc0011f32098479f856904ce39bc03d8f770c863e5c1848cd71e0e1f3c41f9057049d00060008e6f03220fdc7c341919f020004737803f04c606447cb86430a0e222c11d807b1eee3cfc783826d040a06541c58f99075a0f240d58aef0b5a3e3a102c4130cfe0d0c18141ab80020fd473741959c4201ec7bb838b02123ac41639248832306540c88f86832b00041fb8e6e83233e642d58f8100f63ddc1c58191085a27145d14191800239bc7cc82631e7e15a40c88f8b097e3e642d584f7035638820c8c07b1eee08c42d584f70b8d0006000860b1c42064411c8f07044203d47c786431f2e145c0ca8f8707ca3e647c684f70b5615048af871e832b00cc31087168323190c7cb90d122763e647c384f500660644850876b0f8e2aac2d5928f1f1506463218f9700f608c47bb40018c1638843218f9700f63ddc118860b1c42190c7cb8f8100f63ddc68f8d1d0002195c11c86471e0e1cc439b87390a2e40fc37687cd0fae0814103826f04e20b6c16e8f9909ee16ac66b80030a7e15940c881948caf182c02b8e208003182c7108f810016000405a86e70e66191e3218f9700f63ddc1c5829f0c4316ac7cc4195832a188484c460b805601ec7bb8f9901e2182c7c384ff0a4e3e5c3238f0716720dfc75846479f32182c7c3807b1eee08bc07892b28c1703c40158f8100f63ddc86886471f2e08ec78386570dba1ba43054657809608bc078802b107201cc758816708ce3e52323c07b1eee0e2c11780f1005616ac14f87370dda182e94e860a88b308ec432407b8c1a38847cc807b22da3e5c27b86471f0e434422c82211e0e16ac28b804b113a29c413687cb1e7e1b84131927b1cdd191e7cc807b22da3e5c3068e210bbf00bc293407b8c1a38847cc807b1f02099c73785df1f2e091413090d11e7e3e1c04980f10fbd177e7cc84f700f63e041338e6f0c1a3884758802d01e2149c2d58f8708ae1164783407b8c1a38847cc807b007e19147cb84f70bbe3e1c22c8f0704c616ac0228f3e8c8b091485b45df9f3218347108eb1005a149a03dceb10c1a38847cc8e6f032e01ec7c384ff0fce1dcc37785de80f739bc758860d1c423e64868845908be08841228f071f2a3e5c07885ab0a2e058c27b807a8c170fac7c645df81e2000a2eac507048a148c6a045278b5613dc29384cd19ed162e121804888431084668456fa09e31f43cd4531a1421f9c35044d9806a00cc72d44bf80b6411a25ecdd309364aea25bce3f044a3c8a1e4c24507911216361911e88e7387c70d866f1c41113e25e8e0e82bf138c26f815e889716a467b444582fe0de40f08ae8887b192c8854241848246ca21cc42d031e161409d88b9076a203c07441bd80ae042a081c057211103f607e81bd02050bce17985d509e50fe621690e4833310b42c2818f060e0664216883b0b0907a628e81e887a7191c2da855c879308ec123800686c70b1464e435ba07e47fa186c999216623320a6ccf90eed02663428233044e37f2024c04922da030c085814d00920d6c061920505f6107411b9051196a362c231830d06c605fc04c43c7935a2d1c5a6878916850d6e024916d029a4814024931f0856030c65a86a506ea08dc0f790db20a209844258151096e1a5c298434d8d1a29da0a6c14d22da012219fc43917810536061833f021610740f1810701b232d4192804902620bec020864521b60d34861868d0d160d5c231869f23da05343ca85d70e1617e21a6c049067e030c0f18107064a042c20e80d902620bec1ae8373029a1e542eb85f911621e442e6849b10690cfe0248331046e030c085842b1b1632d40f790510d4a0c5c1a683df0e360f4c1e384a3067e05fc7408e331fd63fb416c8fe2867f1a54425414d885a2d2c21a8b1b076a2d1c4d686b5111101261228048825b10b42c540ef885a2fac24d858481c30fc423940498186053407082fb025a078c90183250eea0e64346868b020e042c2158cb50092) (ReplayFast.packedGroup 6 0x26c189830c85670bf4496409b813624720eec1c912c2460c0ee8313050e25840e48aff24421d8c3db86b10aaa16442c7859315ea464c968818f89260c7a0b4ca93158e0a0c48e413b8d661ab45f0412d80920cb2084c18d10ee128a077c16900d2015c306823902121a3434d86071aea1294077410980ae1074306810904720bdc040807f01862a6c456816900d204b40c783cf0f3a13a425280ef11a227141b984430d3e0acc233812e81df10b40778438825b10b420e80570c86183408483b5025a04ec17b80c3115a05a4902846502a2207c29e868b21b60ad44258eb2855b035c42f418f855a123a084c057048605a4061841d1536015c03f8109033201a417c8491079e139c0c7851301a645320c7c057021205a4061841d153601a403f8199092610b40c783b50b0a22e407486bb0d621af45fe42f989261a343038d7508710666246848b0a560f3a084c05702d2190c1218109094211543294109883a030c02b824305ee020403f8a9b02d2190c034810901ae432424e8199091e1a6c467913c8213030c20e844311a204240ccc493087104260cc842d0442030c20e8a9b02120be4077c0ef17550be673c8fb11e223f4c01984ba85ef015c061841d153605a43098a5482d305a402b842d02760ed20b4c60d02d10ba626082f682d310b445c842d0b0a0ba40c7833f0292190c03482f90ec21c040b483b485f310b40c7841d076a37ec29e82f78f522f5a174c42d05d20ed209dc42d0b0a0c4c18d818f240a04ea174c42d00ae481409d833f0b0a14e48f680691172073c40285b10e810b764ef84d111990aae16e86b505550b765ec86bd17490aee5d0842517450a9e823824a8537254c57d8283156d0a061408ef505363bcc16e82e885370a6c3218df7054e088411285831d3d0a9e3218df705ba3b6477a84ff0576396c07882a685770aec1fa8ee68577190c6fb8ef505ba3b642d682ba8357141c0d542dd87e2010c16e8ee708be3bd485b86431bee09142d682f685bb0b74140c2811bed0bde777829b09ca3b0a16ec2dd1cb60be407b82f685f33bcc16e8e5b1dea16ac061829b12a50bde1f98ee685bb3bcc16e8ef485d7042c1f142dd8b5613dc078802b015601a414d881b1dc20f9408589528537168c1408df71dea0b7472d802b01e20a6c77985bb09ee177c76c83e510363b8214dcef505ba396c1408df701e20bac76c84ff05360a9e1ed90d285370bac1e485a31dea0b7472d82811bee00ac0788ed905da3aa4112822f1d3e3b0c29282611da60b7472d8ef509fe0a046fb80f10056168c2988cf711561da43b9876d09aa004408886ef0e724254001857f06e20da41b782a70536000413582e704310bb627f877a85d70a046fb82dd1cb603c40158ef505d6148c1f8843307d6114c22f8ee112320fec8cf89c885d70a046fb8edd009a010c16e8e5b01e200ac1768ee707ca0bac9488ee085db0a046fb8edd05ba396c0788ef50b460ff41f58ee085d7088485b42dd87ee3bd416e8ee10ace0a046fb85a306f63b62174c5df1db10b7677a82811bee168c1f68ed9057713fc0178cf70ad2098c75442819dea0aec76c82811cb60b741308ed305d2190c77985ab09ee088412182391d863a7c1c58c770f9a1f2439c9095053e1c7c07a8ee107ca3b9a174c50d22750b7672d86431de616ac27b8ea9213e1f3c82b8849017209ac41f8e9e8503190c77985ab09ee0a0215dc6431de613ec15d8ee71dea16ac16e84d90202098c754909f0f9e415c81f866122063a7a16ec6431de63bd42d582bb1dce13ec67b856707ce3b8215dcef50c863bcc2d884fb0576396c26c89f319ee1dac26687c70a820b6e11080568577190c77985b109f60a061318ea9213e1f3c82b903f0cc23a7c10fc23900ad08761f38b0a82ab070417a863a82a74514003414f83d64a12084d24f043d017e1fb803d04ce043c08481530e1207bc02f826307de11bc23190db001208741fa815523da053a0aac69f0d2a1a6c2ba818c829f0c2c7ef8fed1fca055433c814f0875054e3d5905102a508761ac867e82a70c94140886a829f16b47f8916d1f510426087810903de017c131896108de0d62091c5df1f4d0426087826300be2584057801f021e017c4b0810908e211a413190db08ba02bc81685ef021e436c08e826304ce165c0f782dd1672202c13b82db09d220648524109821e098c02f896103de099c01e8109220608ec2cb80af2202048c872842f1489048e1fb82dc821f1bf42718123206a137c86890bf00ae44bc02f826304ce0024352821d029e02640a982bb092a242438182e905463c042398f7d021e3de2174c40f11e50aee02b832d21ee0b720a9c057079a125454c872f065a0b720a7c0090b2e12541e6890907d20c12091d0bf00ae44bc02f826304ce053c4208123092a00240a989090d0e0f3418285e90841054e133814f02460c5c34682630dfa137c0a9905107be002417d8841217e017c352829902620fd415d8617148a1d041e3412384c60a64133814f10821bf426f815315da0bb417586a51372440486d812300be0ba423183f506ee185c18742e984c6099c0a788410dfa137c0a98aed0cee0c2a0a9c3950cfe4144346815285bb165c0f2cfa71f363ea42ef8e22829f017c1a9409f8d7e194202fc26705ba28bc82882630532436c352811d023e)) (q (ReplayFast.packedGroup 6 0x1914014807701d5053e03b82450c8a00a444590d122da190c6fa8ed71cb203ae07884ab000501de122888b22da190c0758df51cb203c403b411b848a22f203bd16d01d6091486886431bea1914014811b1d3a012c1128ed7241e01da08dc2450a0e45b48688645002a03ac4458e5903223b440eb8ea71dae32ac1cd809d228a0b5c75782150b82053c76d90f304223ba408d83b10ed2044415483650549084629285db0f7d053e8b680eb03ae3a9c12285070c8a00541cd9145042a027475790d10c8637d44458e591dae00a41dd804d0422101476f8095072e22ac3728501029e0a042e98ee8842308748ef41d7848a222c8b98191848a222c8b680eb1cb2434476b86431bea191400a82611d4e03c428c826b04da451474e415b9ca63a4c80790151ed203c4026832f1e72089434480cc81d703ac32585d5048a128c05b833281db091444582690c96157451a896920de03b419a83730cd103b6122864b0aba0a241db809a81d719140148015048a222c868916d0c8603ac0c882a1060a178c0ad80ed04c2064c71f82c50b8a41e410887690c2a04440eb833283270b1408a81630ffa202437b82d70ede252c3fc82b51eae1adc078819281db03b41a4415b858a056c1374305848a222c18f8305048a1914320802901d60644321888b06924344283910b06890d2688e8e36868b058c1a2819701e23c6c7f0804b0e990d160b181151d06398c160804b044a285a18fc24511160c7c19fc08d1d250c7e13080eb048a190c3228029002a43440468e53201e3da4078831f065f45141358518811b1904283824501190c5e2da85b30bed0646122850703220c5c000864101190c5e07582450c8619140148019002a222c8688627062e098444c8e931ca60c7e0b1900f1e723da402580f1044a1ed403a84c906b61b6218bc899060b3fd40cb8e92832303ac12286450032005444590d122da190c0c8835d032e09bc18b8de90ff2189c3b98e630dc6012c11285ae832303ac12286450032005444590d10c86064418b8e371fc23a0c17c862702c63c6c07887b4832303ac12286450052005444590d10c8609841828e1f1f0a39b479e81630a0203c40498807032601340c88f88860b098407582450c86191400c80151116434431383051c7e37a470b80fb20f20ebc3b48e4720ae1cec1f38e40860b191400a8019048a189c1308029111643443218163056a03c4182809304e50ad67448e630ff2012c112890c84e7058c182819304e60ad473143059eae3bf415ac5010f69064e0b1819304e73c8c25b804b04da01cc36c9057207e094426691fe8327140445540eb848a190c3228019002a222c8688e4b20123a3c07880eb1f26189c79886d10096226481186a921a503ae122888b1d1e065c3218e4b01e2434429982fb01d6408c32088bd085a064c09c88d9085a14cc31e87ff0fda18ac46b419392521fac5a540eb9d1e064c0cb8dc51b92402435482c501d506b62ea8ffa82b7140462d40ed82c61cb2075c39d0b8a00b408a907908f21da43b7815b02221f641b192370be21aac076404789fa171401682b520f20844336866b0ed21dcc3b586fb008d0336026851d044a47fa04bc5ab213e457c538404785c203ac0e7811106c605ec19b85c5022a07ac01a839d0ffa03341a285690e3a011c18285111079011e02380970d8d03362fe837d028e04540f58035073a1d543ab87530e961fb40d687c312ca18b406685110b4a158c139858c81db05ec90b889501da200450e804703590c5e7bf81971cd90c3e2d580f110350c362e286f2861715a410043058e261fcc31642f989fa14047f042f79d0e065c7ee42e98cde13f44994299853213542f642b588fe20ca038c07111c90a6627e85f1222e0eca144c245231d08062d68d9683f313f440d85ad07e23b2a0efc41f1ba50776292880a83af0b5c19b41d5a08208020a7c3a3029d072627f871e833713ec947418f80321a7a0c4c299033503261c480c882cb0624423415187ae075a09ac1d502c9046634d8666813703245d380c9166a026c4e6842d1756076c5d18a5107a21f045cf86b902fa197409a85ad0231032604d842d245e026c21683ab0192054498d8bab15024c820a8c09b085a03241d58bab031e05442f1922f23ca1d7c3ed87630e1e1d843808313085a078431e841d0b5a4c7c53180690d3905460c7809b085a2eac1d586b1019207640a8828903920ba40f0875f0b5a1f6c8e68af68393026c21681c90191054604d842d031e2eac064844d02a20726189922e82a310b46c381e10926125c20e8bcf22ba4c7c0a880ef0c8601fc2af83e0831f026c21683ab06da48ba064c9990512278204dc18f174e25840e490dd03ba124c4a08ba103be2bac155809b019229442f48891111e07e41b889e913f21ecc34086830cb619643f686250a66335c27b85bb0f9e1074214871d1736145456f428783f216245bf41c983ba2e844b081c91282294404d87e1083a124c5d3830d02d603c440e41dd974e063c0ee90dd1742026c1868a8114a107760e489610d7e229c2aa864d0bea17cc197418fa326026c0c790dd062a07744ab85e922ca253a0eec28715fe0a1c18a85e922ca2bda0c7c09b0392258435f88a7031e0774186418f92ae25840e48555114e1afc04d836d0036460c3f0858f083a0ad40c78dae856b) (q (ReplayFast.packedGroup 6 0x15fc26a853b0bd5011611b815f03e5004e04b8ec500260fdc72b4013812e3b141f580971d8a004c76784071bde00ac0228ecb01ee3b4476481f908d60a02009c0131d96011604b83f11d89004e04b8ec50a1a011489d804504863acc08d8e97044e14cc20e85bb1da216ac27b80971d8a14340218c770f8a1f343e49057207e1ce484a866113023a8c76480a70ae622cc00982631cae03d414f893105fa249a022c11b1d2e3b442d584f71bde03dc02284571d4600ac075411b8a6610742dd8ed10b56004c0ae913f1bdd025e04b8def02360576009910282b7420c39d414b8f8a04ce82b903f0cc1046e04b8def1d2e046c76781331d8e00e402d8013010904ce28b8ed10b56089c0ad826d1d46098c2408e568237025c3218dee812f3b4404b85df1d9d025e2838ed109fe323c64987e70ee61b8c37780971cae03c41cb80030236002c048808f1d2e4c2c296823b045e073c759843d1d9a05740a54097812e0fd4765411b80960652075c2631cad025e768802f0402159c76485691d4603dc27f87e70ed61e342d6842707f6029c201401380263b1476880eb1d9e025c2ef8dee812f03340758ecf1da216ac04b828100263b1427f842d0072015c11081ef0b1608e475989c51d2e186c872851705ae14fc3e287c920ae40fc84a866104060724751826b1d92046c93140eb8c8637bc2838ed100263b1427f842d01ce030c72b88ab00164c2c11782251d66151c74b409781d6025c7678721048a3acc4e281b6812f04cc04b8dee826703ac2168ed114723acc4e285ab198d03ae2168ed109de03ac0f681331d9e16ac04b8def1472060403f8eb321ca182443a86ff102e008c05e80d3074a06c4134824f159d04ce07584ef0a1618c4320823b0a9a3acc00f809b07860bca075c50b1da2004c76284ff01ce1bf489d8e571bde025c76786410c7e3acc25a83db1089025e76880130bbe3b12009c0971d9e004c02190b68027033404b8ecf0c8637bc282842d01ce3b44122823b040a030c98f8eb3138a395c6c583e50056104476481f9136e0a042a68012812f030c0758def1da2025c76585a90a6610b4073850d05b604cc11c824304d22a6c75989c521ca2b4411a8573077904ce76880971d9616a42168ab681d7025c034931e812f3b4427b80eb1d8e14540998def0326395c13180971d45064e0758ec7026637bc16c8ed0826703ac7638ed109ee10b402b83e50486088411c8ec91d6627142d58e970ace43942be82d7026503ae2168ed107ca3b241f9842b1cae064c6f7805704863acc4e2822b01d5064e76884f700560c3a0c8c6430215063620e82ea82b7452c0cd414f8712031209ec25509e1045e32e817d03a61d8c3af870f0eb61f6c0ce819f228212b48778117077d046e12e825b1165036e10680da8223190499d40c189de430c199868d018103ee066858b049503b630a8c2081d716ac87240cd870e0e0404d40b183aa212204ec0e7084e0fec077408b86e2000a043c51b13d901de0c6879680eb48a400c83a4801b190c122864521a2222c00a8019005201dc0a7800d1c7e3a2403a82611eae1adc07880b10dca40fc046900f010e3e143138f2304e603340d69008810f0914868800d011a403c4458e890c8638fc03a80f10c8a00a403b82610d6e02c43728111029e005419b819305ae4024325833280eb003412290d11fc2190c0a780770a0e01d444c8f850582190471f813d22163c8a03ac00d048a43447f0888b1d12190c71f814f00ee191400a916d201e1d3c078813d1e460e6c04e82d71f0a0cdc043873c801b190c122888b001a37a403b86450052005403a82611c2e024c91f86230dca132c82b825104d6451407d40758c860034122888b1bd201dc8b68e3700ea394c3bc80eb1416022c07688dd01ea0a0c14682911c8e28545148a330b6616d43e940ed885a035c51982851429022e04588dd085a1c9c3a28a3281170a0c1488a15011628ca075c14f00ee191401480150c860e6c04e82d7061a387a03ac245111600343218e371bd2053c03b86411132387c160811b188e10b446e80f5062e391a006c075113209143228015001a03ac03a80190c4e098407640eb801a175432280150032091403a862705aa222c86880eb1fea3a0c17c8f1b01e2089486940eb848a222c3228015003201d4313800d0c9617540a78077005203aa09ec225141503ae075850120f20b343b48483207e00443118e631d160ccc112843081d70b547498f3901e20894673800280eb01d4006864b048a11245134075801a17540a78077048a19140148015111643442838643027a03ac130815b087a0b54078807481d709144458077029e003409e864b0a0e442c075413d9cda0b8474940eb801a175416a8245029e01dc078807500023ce47fa82c1044a2a4a03ac50105c2434c1128f04801b053c03b8645005203ac03a808d027a03c4006413d9f260b84811407581d6053c03b8645005201d4078800d1132408a03ac64501d601d4321814f00ee00a428080f1001a3cc43688d1881d701d4122814f00ee1914014801911163a3c73182250096058c2d7849f0db21b7c2648501207e1bdc7498207027a0b5c08a902b1cd901d60a780770c8a0054122888b013a03ac73682e1067d00360b1819100ea002c00686eb0161064636f86dd0dee1ba44cb813c81d7) (ReplayFast.packedGroup 6 0x16ec06083ed01663952060cec109ee3aec2d88eb90ace260492c87d11d6e1f1c5558c7704723a52059c0f512a501ee03a8ded1d7e3b0427b8057085a039c75d85b10186395411c8e951692298c63b879f0f9a3a8439c8261053e0dac75940759d7e3aec2d8806901ee16ec98f895280bb01ec04c8a26801b02cc110800d05a22c04420837300e90036059800901820034360813f06e6432a006c00d0166002411090390182166c3608399036610641f3805c818308840598009001a017410c83e7116902ce00686c120d602cc0d591b281670044006822100ae03640f18d3a80e342341ca81b303a90036360822100e2006c00680090b72447c10c858f10fa0b42006c0710442015c00680c1001a01c4360908d036608f4895400d80e2153c11083270a8601c4360800d0b2a096a006c6c10c72192c19380710a9e10b42d1822100ae097486886451116003400a8017003200a407290f304de16cc06783a922ee09a41c78159038621b42b08d970166135c74c40b3844205a4059828324be2332137c5bd0b1e453212ec54f044242d2059c999143604e4563407181660c9c110825d001201c492d86a5097101c611080b304ba002402b81fb064e446c8d7826f085e01c44f0827194c62e1c5b68ee517bd01c61108057059e0a44728807102722332137cb49052224720fdc32709de099c0fd425d8166088486886c100ae068c31c86410c8a45b444581ab0bfe01b400a801921e6096c0088d8b00fa1c6212dc27904c21f4a059c2210d8235d484683950366098412d80b30a0e06ac405801084b700240089061110214a42cc887c842f02642dd4111818610b40888507255d04463218d8b0d1e10b412d864b1aea04440d58817003d044612e825b0c9604441f8864301ce09bc7db8e311cfe13fc1f382171f8909be12e868f04b6192c6ba83f104de39cc1f38e750ace026c21680d708c639542f6866f03560754738426f84ba096c32583f104de0f9c3218e25005610b40738fad253a159c37286e70dde415c36687d7035617fc8298f0b04423e6c02580b908c60984227807284df0974073803304de4a743778773076509be019825d09fa039c8d5842b04b6192c28f8643085a0f9c0328e270ada09d42d08f0d04d6089425887431f71097612d864b02220fc432180e71f6a3f6c73e850104ba02541f38fc284bb38bc73e88ab1f69096e216864302221a9c02485fe822310b4088868f04b616646ba809a84b710b499d851f10f9094e902809a84a308dc3f4424f903e21b2113d1ed0c2e46e40d041f9878622ca04cc3c907ee02641e484070aaa093c113842d0e0e170a04cc3c90772155412781f90d8610cc28d822723da063c04c809a849f0fc41e4423d84c20e52116c39d073e3fe20e1c4ed0385089e22f83c8833b060407f810510d2067210ed0171f923cac7af901906123a32023c4b3008d085625986f0842312cc389420d89661c32104c4b30dad081e25987bc840b10fc435410d8216043406c80ee840713dc44e420189ee002493040658126025403241fba2361dd419641f98a3616f20ebc533001107561308276839f10b432180490ab9072e1b2888c825b04e400940cd819a04b20dfc0cd04e106b6066858a81fb033407e4173819a05ca024c0cd009101860668060833f03343394125819a04920cec0cd0c91066e06682b880cf03340334195819a24520c9c0cd0c210606066878082bf033436d415d819a1a4208cc0cd0231054e0668576829b033413f4141819a08f2095c0cd03f5049e06681ca823703342e4410f819a06fa075c0cd024d033e066812a80a303340284079819a01e2036c0cd00d9030685b90d1002a054a05ec0cd259a072a05ac695019d008e00b8023013102b61908b04814f08dc0f781ed027902662f2887e812f03340df813f04950046110829b05222b6a004c22100ae029c0048033015a00441138097029a16ac0fb82611bf1025e0088227014e13ec05680090066088404c814d0b560ecc6cf87730ede1db470086ef0fb2425404b8421225e37ac48883e71c0500460568009014e02f486b80991c0e00cc055822107661da43b9903f0df61bbc05a8421225e48a46f990ff003228fc001800b00220a0c1488141045a0b042668e1d04120b5c81540b587661db484a876f0fb21dcc3778769207e00cc11082e90182424c82982c31be60a4414284cd1c3a42d405a84e3001640d416b8208817b02b47038009014e05341d9876920ae02e41308e14815b029c0048033046603c411280bd0466089407880ad1d3602640cb8f350d960eca060c2cd0cde0a6205ecf3507661dcc377926d04c23bea056c033044244bc79a842107661dcc3b686ef212a49b494e8efb1e52098404c90930b5a0f9c79640098012029e11080a7046608948688f20814f0884053822721a237fa053c22121a238f2004c221014e03ac04c80ad0012379c6f9912f029a108413190510f0a3852004c0eb01320884118822718d2377c6f5810f20a2098c0a6842d017a03042d58009170103ae075822704ce377a075c2671bcd02b60538221015a379c01f814d24521084131866f0f4a3852056c0a709f6089c5358ddf0eda4254131814d015a37e2053c2211cc208cc112803f04ce3c6479a922904c6108477d866f04a615a478190510bda3a6a04bc66f20a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc40998f331e2e128c3f88f128353002479b8e911ece09b405c80930ad21ca40f4873320260a5402d80e7208d05c60c88f6481db001481085ab1e25022e78989cf0009014e057825703f100ae02b82431fb6190c10f8f390116014c80a805b054e03b4300802b094a09842518f690fe209b418140ed91024814252809a80a73f6c0048f39204a145c22f900f00a63da413082631d2600cc076802b836e021c275802a80a7014c28b91ff04da40fc3be87c508ea374491a408ba046087c321805704863f6c0c6865301150166216805910b604e40b841a3a1ee00120cfc42d13a6295c09c8b3a833710b48424045808a0054317419583b6130c84e81ca832315a466b81330f9d017631f844900b906367ec8581000903661b280d883130dc43c940b58d1602d206dc01501b502b60ec80ac82b7065427941598c96067a0aac51d03cd03f60f185a6807b00f407e415380fa35d20a5c88b0b7504fe48e82b3128104d610887ba819f15b42b880ce825301ec33a40f397be255c1458afe81c31e542eb841b01c203ca093c4a11125043e12a809a80db01b486c819b0ca104368f684a3000903de1328fb6808f0b1402340bf80fa23f203cc0790312213408340bd938a01f60f180c30a6e03dc0818727196a1dd406a80d3021a01f41cc84ef0d160f4c19980bd0012086c17387a0817b030c29b8103196a1dd439380d3021a01f427782fb0816199203ec103196a1dd439380d3021a035407b841d085a0dcc03e84e70ab2086c087407d87220dcc081872701aa1dd46c580f7083a10b405f81fb00fa068c087407d87220dcc20e842d024e01f43f78153017a19a2093c10303f60dcc868842d0dea002432285ff217e00640cf40bf817e09ec087c0090de90436216832b035a028453690cf0ba206541c8931c8207105c02b40f78206090c08540f393862e2c5408b8881cb1074061810c81c343f42fc40d982f6471205fc42d03fa44b40e740b387e211ac22f84070b76241c20384cf0ca629145ee409d81de486a048c00710dd023e29180948117278c5a5830116de1fc48f6405592aa2f741498ba4805f0b2416382808057271420984dd0cf1002e02a87dc800b002c715821f011600ac7e980051e22145c01782631faa3d240a58200805f00ac7e98f110a2e00247e485b11cf200bc2408fb08117022c1fa8e788117022c7ea40059faa001401585ba800b0fc400283e71f8100167d885a303921f3c81f9057085a002c71591031e22190c0028fd30cc23d22002cfd504c639e40058e2b007200140f9821701170fc47d884ff0066002c71590c10ee61dac3b686ef0f1a42540478f4904c23e9404881c90afe3f041f38fc9005616ec07a809d0116249a048c00b1c56190c7b1408f8eda42543b986ef0ed2415c510402f9cf200bc7ea8fc9001638ac01580ef1fa6023c3ea89812145023e1fd86d507ba428a017cfc900563f4c2d880b31cf100ae0058e2b000a091c89d400b81b23f4c0158fb1011e06ac788804b044a3f54269800b04c602fc7ea8f49011e03647e981ab0ee200ac7d884ff005e056a047c02b1f6200bc00585a304c63f540fb8f4880570fdc005cfd51cf201a493e800b1f62023c7a4802b01224a747e0840507ce0fec7e485ad094d024601584ae811f00ac06c8fd305da49b42d186e520ae06ac05c8f10801703647e9800b1f7a148c034927d1cf200ac868823b1e22023c13088731e91023e00280991f4a11441f88fc9032216b426d82d2801701a493e8e7901ca3d241308fa501e6002c1f88fc907fa428a005c04d00d249f473c802b1a6a3ec407084ff261621143f38d970122023c11087690ee61334005905b0dde0f140018149026a065c10a40f3809a01a493e80d91fa600142d185ad1f920fc47d8930b04422c3409440e580d249f473c80d91fa615a404980e121a2088411d81e91e21038673c87df1f6103667ea80d91f9216a429980e1018616ec89f40e181b23f2429980691cf203cc2dd818c81b303641f88fb080173ec400584ff1fa9002e7158005085a039c455800b21a63f540948b0d0bbe3f4a06cc5df1fa9030627384e1012902ee48f8094813f043c04ac55b0132155a03dc64b00c7165435f8675013215242a7809500c601ec30481c50752027c2b8912b20de187c0aa40958cea152404c8595019e02ec193834b0ae245b404a40bb8cea16540678639075224f41fa80990d7e28f42b8886d21a242fc0af40958cea1654320893d0d7e21b409380e080f719d42a78549013216541a5819b0352096430c407580ea3aec03d83f11d6901ee76080751d7601ec1fa8e5480f713fc03a8ebb07ce3ae404a807b1bda03c4455407b80ea3aec1f38eb90ace3154060407581763ad403a83f71ca901d605d8eb5083a01ec03a8ded0176101c75a407580ea3afc20e80ab032203cc76085ad01763ad420e90d1042e254a03ac41d0a6601d205dcec10b5a039472a80bb04c63a8205dc0f71bda3b0427f85690afa1f3c82b80d91d7e365c82a826b04da02ec74a40d99d8215a427f83ad01b2112c82a826b107d03de017830b1d81039601980ab075a107476080f505da3a843a383fb119d036675a85a90a663a5428b80d91caa002424040d99d6a3a542d4853304c6002424c8ea08183190c75f407b80ea37b416d80751bda3afc75d85b100f6) (ReplayFast.packedGroup 6 0xe7c01790b7111645b4046801500523a1c76a900501e2003c4788811044a3c74022839b1f0601a408a873d0da61bb40498f5304c20bdc001400f811a40148b68ed511163a1c80182c5059a3e0c7ee804504c2003c7a94039805e3ebc01d803f1d0e00e471c822f008500e601d8039011642dc03f408b9f5e088c10f8f1c807f3ebc017826304ce00fc02f8fdd0cfe3b541c582c7152208c485b900080ff16ec03bca59156d00ee7d7826b1fee08840f681ef00ee08ec1238f1d00a638e40258d570e4a1c8c370872b0e6a00ec13183ef021d00ee0178e87215603c401d807280ef3ebc03b826304ce085c52c8fdd0cfe0e2c5d140779fee09ac800851504423a1c03b82391e3a355c81f87c50402400a03bd0011fee38e416c900280d30b5c17383371f05019e7fb8e39009a16bc7ff405b80ae38e2021c0f111f100ee14a83070626245a017c02f263d00c652c8233156d00be216810300ae08e43218faf1e3a2964017826304ce3d4c6658fdd138a09b41c58aee805f190c52c900100ae08e478e81ef02063ebc8018e8715360c247a9833904c208d44e283f8805703c42b5400f9e3a15a4049824d015606f4078822503d209b47fb83a111dd002e22f850d0eb200bc002840708d6194c02d800b018603bc48981b68017010c02b821700b614343ac802f000a101c2358653001600ec82385ef01b617bc02b821f0062003c799902102e200aa007c00f203e3bac7b08f2f0b5a0b2c433400f8c36003c4ad405b880e087c017800b202e3d7c7958191203100be02b800b00ce17bc82380db00b600bc4b04067843e00bc203850d0eb211ac329819b23da1fc44db8dfa80b7101c2dd402f805e101c286875908d6194c02183a723da114c245402f880e14343ac846b0ca6010c02d803b074e47b429b80c30332110c468400b80860e9c203850d0eb211ac22f8653043e0984131800b08da116c82890e10f5615cc17889c500ee022a005c26108d6101c286875908be194c05985bb04c60fac229802f000a07fc6fd809d0336002a017c6530b7600bc5a584350c3a25dc04e82d312261952028c1b7021900d6050892b2489000607f8067043e09dc04d8069092600d4321810100ae019c0d6865323da10ac03f8435033609a404080ff020a10b41b9800100a21e6c06782cb057e3ab2034c057006a06b401a80690c8603fc02b80671102418412940cf81fe041402b808100a20fc403a8067006a190c21680f7043e000483c82c50ed23dcc7ba8f3b02663bfa03fc22b00ae01fc414908b02ae11040ce4069819e0aac03480eb1742277c53080e9168d03ae067817501d606dc08682ab00ae10ac20e8069098e1eec3b2815922c247ec0a2818110d205fc443853482b327344d692d312f1033e075842b00ce1074034859d02b2033c5e18a5d13b22f240b58b4082b32b1c4cc8af915fe05ac50d40cf81d61074082839306e604240678155885a27845a4831b0e8104263c78bd8819f0414075839306e610ac06789df0bae2d1c443831b0219033e08280eb07260dcc20e80cf13ca270c4d690fd12f1033e0a9868d020a03ac1c9837300ae019c0408101083a01a406781df105a1ebc3c3918707aa04243ca8b5f21fa2c6a084c1b914a903ae02b80350359019e1f8806680f30ab404d406780ce098405e809a80cf015c01a81ef085601fc04080ff020a096412b82ad004e01e403380eb088e0d340aa85e10d3604240af415582a600d402b80ff0c861a5434b827d038e1c44327808b936e043201ac19714da11241f880570442040407f8643085a11bc22a846102b210ac1f38ca7043e090c28580a104c205cc34c827723da043404583030a8a4a9c314834f254e16ac72f803520223d84797806502a905660cb8449085610b405e86c514da015c040841d036e05641268445043e142c09e815a832f015c07f802104a505660808268824b298c472829314a10066209832b0c9606a40cb86c1073206c42838645002e17fc00c8559024a05620d4d16d0825065e38490d0832b1a348fa41619cee065c7d0413b9746108c4a0412d9c72058476a40d982f60c4c0e9836b028e0a8c171838d0cf619f420a80d8821f3ff42bc8f1c81db083c8d940dd86e204b2007c00f01b9033e30a8bdb085a2f7c09d80bd06e6299c5c5819516990306053817e810b477c007899e806f46dc25480ae802f191400b8099111600dc28390d122da01ec32586bf0a9209a4067825f10da02d40878399035e20bc98e407b81320cd401b807b0a0e026451a88550fc501ee14485210182191400b80991116116428385b504d2027c12f8351066a0e644098332806f02642ca807b010a16d4283893f006d0216364807b01320cd201bc7d3066900c62f78036800300ac01c8643043e015c1218001017a0e4c3848395010a41ec0d8868d00b60e140d090eb01d9000602b82430c86087c0048039071200ac133826106e606a40e1888111fa1b0445b864f010a17bc1c18aaf0d4a000414081eb022a071415e8f171cfe3d347df8093006205520e2c2d30b5610dc5988a33124e2d744389170838700ac1c48643043e015c121826704c206a41b98009007216ac0e18f4d1e261fc425191ed1ec9070e2b485ab0386021483d85ef00b607147898f171cfe3efc04981e8838b0adc1a141c38b560e24073819b053e)) (q (ReplayFast.packedGroup 6 0x74012869b0d2a1a3401a85cf02ba142c01386090c0e05340f981a3002a064c00483fe806f0074012869b0d1a00dc0ae850b0c1211ea01bd051003a009434d868d006a000401d8609019a43dc01b814080770074012869b006a0cd41888045006f01d48a98058803b011c00080250096012401a83f1083a10b401d8037009a01d400e8fb71f663db407b8e251f6a333c2d5904b029e067a023c001004a1a54346804b0092025c07d81ef0bb20bbc08c82ad24e1007600080250d2a1a340258049012e07bc34d8035008e0d740bf801d06aa098c65a4047804a012c0008049007600dc026807500a2099c7d58fa91c46011c7b54051804a1a5401a8001196a212c7d481231c45013601281ed03de012c00086950d1a012404b803b006e00d41f890510286047c42582af02fe079201bc0350002012401b89b6807700940f78603055a00ea025c1ef004a00d42e78078808b00d40bf8375000210b40df8311008900de3098050804f18d4867402587ce013401a841d085a00940178027006e277c04d8b4717ae0954189828f199601d411b816e806f00d420e8027009a0094017814f03c2026c430801f036e095419d4027806a2cd401a8175083a10b401b85cb098a1ec48488027018a29440d28b9e806f00d45d0402f86ea05fc0094027806a2732012c035083a00dc01a809b005e01340618001196a362c1f880d703da07bc42f8819105e0094025812f004e095c054404b8002030c6c580d703de217c40c8455009500de062850f007e21840f0402f8856118401a809b018600046c58035083a016c4ba90eb018a143c01f81e105f6218400f802f03de00da02dc001083a12946658111049a095407d800901a1013623780410286118c0c7804b806a000401481bf00a100a60148035083a10b404d913d094a454c12681ab12161112022c7a700872adc1b08b08807f1f0459a403b813600d605e81e30002030c08380d501a6362c01f80bf00760fc420e80e700fa35d434683730086068437a8109049605540f681f510c603840b682f5040a45a41a78005006a4a9c0c6840906fd010e0f180011b1632d408d803f007610744ba824b0de900fe01d80090442078c000807d017a054c34682671b1632d43ba80fd05ea018426f84e906e601ac0f9403b817e10b42ae8507017a044404a80bb0a46149413381530d1a00046c581a103c6041c1a380bd00fa09840f68863022605b400283030a8a0fc4116800101ce0f9c72f806513ae38ec7aa81771e3d00e62cf915280631e8c0c1402f82222202015c9e512f2273404189de805304442af402581be009200ccfcd1c523f2c7dd82d91ced003e0078029005600648d98507035624f4047402d808210fa00cc029001e0064015852312ba179a00cc02b003209147d7401980560bec11d80290056003c01685230ff607b409e83a1012a09847ee801902fd00b61208cea801f00ac01486431c7200b47d7824522da1754128800f1daa3ffc78e8163044a2612016c0290056190c28382fb005a1fa4048402d8056190c71c822f200608ec78e804b005a00e401d8fff1fba059c13382611d0e42ac7a980f1017236ec039402d805608ec78e80990c8638e40178905005a099c1308e871ea603c4037402d85f6010a015c5bb14b200c4743802b04d64004014802f005a0e8401f8261048608dc7ee8e391e3a03c402592f1053900fe015802920020e8401682611f5e3f741c5803b16761ee42098f128063098c01483a1005500b60148aab156e08cc71c402b94b2400c0188221200200bc0158389005a090c11b832b064a38e478e803f1ea6098c74380f1124e23544b68931102a259a01fc29702661cc2016c02f1f5e00b401f8e3901e23a1c133805f1fba04b401d8550807f3ebc017883f007e010e38483950726065433c402d9f5e00bc493896f11d2259c01d90fd1fba0dcc49d402b806229648019001005e24140168fdd04ce09847438f5300563ebc01f8e3901e2251c18988c28057090c11b8e3900563c72016c031005e2414800900309ee296401d8faf048608dc71c8f1d00863b54016804504c63d4c099856904da1f3c577836d0af5011671c9001200613dc52c8e8701e2115a021ce3914b24004017805f08de3a1c855900501e213e201dc2c9058e40142378ed4806300a43f4800900ed00a60148031007640042dd8a59156e08cc0eb883f1c7100ee01780290062010c008803a808700a404d80431ffe10cc45f803100521f8c1db858f0b26015c71c8045044a00341138f1c808b0ffc127840a8087010c018864b06663fdc02182491c7201343259003006200a416b807b08b2052c1308f1d1d0e3d4c112826d0161010e0188057000e00c40149145002a00c485b403b95ae23e2018c217007600c402182431f5d010e0188029007e0bec0188029005e1c241ca83930cf21a340d88a54807f20fc123826704c23c7480190011d0e0c247a94031805200c404c82451f5e00fc01c802f0aa2118c096403f8062091404c8faf1c7200a40178fff02ce4b6201dc029013500e602e90050596118c76a40318052026c8008e3904423fdc017900305b23c9474387c50f96099c02f905b0dc21c2476a923922b6019a014c26b0072400c0148245048608dc8008a591c72080c78e402980b600a480085bb006100a67fb804d0072) (ReplayFast.packedGroup 6 0x26c00a800b01360d4c10585b700362504092801116fe00240bf803f036e08340a48b9d07be15bc82883a104c2004a008c00b01360d4c12a80a7015d002e00e800b002223e417f828b150646bc37a4011803a0a4400891af126e25444ab88e5004209345738a74804323944ab8951235e24dc880921b21fa247200ec01b114622945d1800b156e00448d78b87003a44045ef8bd724362c5c531401d97be006c5d1800b156e00448d78b87049a22944a988a300461d5c00e80f50041008e8b38a62803b006c5d1800b156e00448d78b87114a228c387801d0043298c58b8bd6803b006c5d1800b156e00448d78b8712a603e40da8a6280370e240048389014a008c0158353003a032400d8255067604fc4ab92210ec61c3c0928189129d006e011802b12a600741c480a506a60884064826b126e0d7c013910106762534496813f0b0e0a8c26080210ec21d8c3ae874b0f161d4497991c70012051c4f882e30efa069c00d402b87120764004402780460e24052824d004e00ac0044021871202940118020805724b449b81d9004300844ab402781920e2400e8353002b0ca400a402185460bf41af834124410076011838901920d4c00e80a707120154052831512ae0db4013932300ea04949698139022e253a00ec01d071202941a980c900420052013c131004e0a4c1c480a511ca0e2402a81d3129e2fdc4ab40278046254a012ce6b01e23862011c29317aa0e24092817d052602945ef871500110086011809b06a6250401080a7126d008e19385c28043254c1c480c906be0d4c2db8329129a015400480ad0ec61edc0ef89508037210c20640198032006c014814707b22d8200dcb7f05262e1a00cc92d1282036449b401583da07bc1058052801f002c04d85950046026433a85bb242616e420e800f16ca082c109850905f6030413c802d049a0954015810906f200bc1918d8f0f81003e005809b0b2a026433a9213119216ec20e89b701360cc40868015001e175a00ad15104aa06ec0e083a1229d003e19889b70bf205fc01281e1166a2d845168ba48017002c007832b0132229c3d6801b009e460a007c00b0132021a005c019002a003c005895116d600845308147060200a45c2401580161ee400a4021a35e005200cc00b168d003e4ef800b8032008400587b9235e003c4f185cd13c9003e010800b235e1ee400c800f2436009c0198b6f16da2dc46e987b10fb61ecc3f6831b09360d9c2f486710b5612f2019c00f24360064010800b0f7246bc0138147060220544aa8a65005304e41b2820c804f2e2440a8b5e80430064007860f135a46bc0ed802106fa051c5a0891d16922c9c5a580cb03be161c35c85fd0f661ebc3a5820704120cf440640218f722c6a00cc019135a0cac2099203039a003c90d800b06e62d0448e8b2714561ee45a680cb02f62c6c09a88b080330cac20983730032278446689c312f229344f2401980161ee4195841306e6003c90d842f003228ec5318a5d1492299c18085870d720a8c32f91bb1ede1e6c52f401980161ee4195841306e6003c90d842f00322dc487e8b5e803304e41958413240606cc360830100ea1a948e48021024e037c038826716720062007c00b0b6e46b40078951168e277c2878b6b170a29840e8814706020832007c00b220209348d981f5235a16dc013800f05ba03841308708804f0b4c191400f8016440412691b303ea46b42db800f125a24dc0a3830105460b7c3a488e512ae1d4c8b3400f801616dc8d691b303ea09c421280e1001616dc8d691b303ea09c488080ed0b3e038c19590c50f661d2c0078b71147629345af400f8d82051c18089f105ca481c151806d09422e0a005c0f3002a002c195860f25b2003c540802680171abc96c81db0c1e003c09c8a81004e104c1b9800b1dca43f444b8137054216b45808b6c804f4a842e1402593862e243318b5e803b24b44aa891d126e28b44ab401597ae05e44a8400f91ca298c1458a1a80172e1c49b828b15c100264e689e105262332001c0c30002042c00080030016003a001c00905b6002432183ad0002015c04080c3074e090c10f800308ee244c05e8153017e234406982610d1a005497a84e7229900560d0816d0439000e0048057043e090c0008081074e030c32180030c2a205c00f80011cee3c3c7e580330a2e13ec850876b0f8e37ec29f40038002015c10f824301020e9c0618643075a039c00e802515a226dc73b8fcb006613ec85087730dde49b40018f4704c2118c00a402581860004042809b119e332a00ec057043e090c0008081074e007404d81b7094a062c002401d843e1804200809a8013030c004401582c201d2004c10b0003009400080090c6e18c40144009804a1a3400080090d2a07bc04f40098e420006012869b0d2a00d400e8037004e0004022803b22a605940208143216a047c08e85dd09c2212c98e4001804e0074012869b0d2a1a3401a80010c12033487b801500121d9c8a983750451005601380350002009430480cd003a43dc34d842d002a454c1ba8042802b00540f884e1004a182401b8695006a011c3d58143023e0474425803d2639011e00e803521ee000401380cd00b201d200ac027006a00040128609019a007487b86050c0600dc34d86950d1a10b40f986fd09e6005465a8193109646740048042804f))) (q (q (ReplayFast.packedGroup 4 0x2ad41468ba08027002400785a300260a344298a1107962a92009c88f050e2942005c09b0012018c2ca80110256153c2a480b500ba124c49e841d07ea002c4a08951257a24da005c009001e02242d180c71abe19bc319828d111e22445d0800b14a10046004800f15762e9c146895680172c5c5bf4009802a006c005801116c2004c02a894106a600245d082bb0cc50056005801300aa006c0088b6106a6026c0528ba7145a029c5bf40138016006c0098b7f00222d844a08009028e0494052801f0051004e00583530136004c10780110036095400a823f0aa6007c01f80750082050c0908186802b0054005809b235a004400e801f085e37ea00ac00b06a608dc009c00b06a6026c00980a70016006c00880a50026002417d801914a1004e00580110036026c8d98b9b02760d4c009824b03de07b409e80a516c22dfc151842f003e17bc1588f6e8027002c04d83c306a61e0c2a9801b236600445b080a50026010409e8b7f23860a8c00a801f0016006c1a9894100be091c01240158036002c0088b61003a2e6c2c382fb174e1ab401040138016029404d83c306a61e0c00d801305f600243e080148043207c32f91bb1739005600e800b00362e9c356809b23662e6c09d881f173a17ec5d040138022002c00d801f007e01d2008c00b06a6) (ReplayFast.packedGroup 3 0x432008c487083a41a41e0400b8012003c002800b145e25cc1308b1c801712140948a3500f60a24283826103b90016004800f013600140948334800b0024002800f00ae4344003400580220024007800b0e7e004c004800f00160c442dd841d000a250404188e4800b002400785bb083a004c005831102a207d400a897500320014205828d0309006618882ab0926131c3d9874b02de043414680b70b7d005600484290b75004e004800f002a2542005c00901361afc88f809b0012018c24981510b2a003c2a4854f025602d4008800b161e006400a86af0986004c3d783a3110a00c444f4019928223e418e88cc802b)) (q (ReplayFast.packedGroup 2 0x4c7a003c00503c6039400140058012003c00286c30016001c0b4800d00260dcc0084013931628443619181002e06bc4648abb002203748288356801b00140068009001e002c0b485c305062bf44cc8af914362a0457f400780160024007800501121b0c517837321a205a400380110fd2446c00680a30632) (q (ReplayFast.packedGroup 1 0x400380bd01360024085821f000500260618004800746cc0014007800a001c04d800b06e9000e0018001085a0022005c003000210b401c8009813a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31017 : (runProg 6 (evenMask 217) (s31017,get4 s31017 0) p31017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,Z7751,(R u1 Z3 1)⟩,⟨Z938,(R (R (R Z5053 u76 76) u112 112) u126 126),Z938,Z938⟩,⟨Z1984,(R Z5872 u126 126),Z1984,Z1984⟩,⟨(R u63 Z3037 63),Z6771,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z179,Z4464,Z179,Z179⟩,⟨(R u24 Z1187 24),Z5211,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2204,Z6106,Z2204,Z2204⟩,⟨(R u63 Z3237 63),Z6987,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z392,(R Z4783 u126 126),Z392,Z392⟩,⟨Z1397,(R Z5484 u112 112),Z1397,Z1397⟩,⟨(R u49 Z2549 49),Z6348,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,Z7321,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5660,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6572,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3663,Z7587,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4076 u76 76),Z7847,(R u65 Z27 65)⟩,⟨Z970,(R Z5100 u78 78),Z970,Z970⟩,⟨Z2039,Z5978,Z2039,Z2039⟩,⟨Z3089,Z6817,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u106 Z2271 106),Z6148,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3260 127),Z7070,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4820 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5518 u90 90),Z1413,Z1413⟩,⟨(R u113 Z2622 113),Z6448,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7359,Z3500,Z3500⟩⟩,⟨⟨(R Z697 u46 46),(R Z4963 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,Z6620,Z2855,Z2855⟩,⟨Z3729,Z7636,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4144 u78 78),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1006,(R (R Z5123 u78 78) u112 112),Z1006,Z1006⟩,⟨(R u106 Z2112 106),Z6012,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3112,(R Z6861 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u86 Z285 86),(R Z4734 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1294,(R Z5418 u90 90),Z1294,Z1294⟩,⟨(R Z2476 u46 46),Z6254,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3297 127),(R Z7116 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4849 u36 36) u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1469,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1469,Z1469⟩,⟨(R Z2670 u36 36),Z6490,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3564,Z7423,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z751 79),(R Z4989 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z5762 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2912,Z6678,Z2912,Z2912⟩,⟨Z3773,Z7662,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6062,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u63 Z3136 63),Z6929,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4756 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1363,(R (R Z5444 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u113 Z2526 113),Z6308,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7151,Z3357,Z3357⟩⟩,⟨⟨Z579,Z4892,Z579,Z579⟩,⟨Z1503,(R (R Z5598 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3616,Z7480,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,Z6719,Z2961,Z2961⟩,⟨Z3845,(R Z7695 u118 118),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7761 u118 118),(R u1 Z7 1)⟩,⟨Z943,(R Z5058 u78 78),Z943,Z943⟩,⟨Z2001,Z5918,Z2001,Z2001⟩,⟨(R u127 Z3051 127),(R Z6777 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4496 u109 109),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1191 24),Z5219,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R Z6999 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z401,(R (R Z4803 u36 36) u100 100),Z401,Z401⟩,⟨Z1401,Z5497,Z1401,Z1401⟩,⟨(R u113 Z2575 113),Z6410,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z7332,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R Z4926 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R (R Z5670 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u63 Z2824 63),Z6582,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3684,(R Z7603 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z4100 u76 76),Z35,Z35⟩,⟨Z978,(R (R Z5104 u78 78) u90 90),Z978,Z978⟩,⟨(R u102 Z2059 102),Z5986,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3094,Z6822,Z3094,Z3094⟩⟩,⟨⟨Z244,(R (R Z4584 u36 36) u100 100),Z244,Z244⟩,⟨Z1261,(R (R Z5258 u36 36) u100 100),Z1261,Z1261⟩,⟨Z2314,Z6160,Z2314,Z2314⟩,⟨Z3264,Z7081,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4825 u90 90) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,(R Z5524 u90 90),Z1429,Z1429⟩,⟨(R u113 Z2633 113),Z6456,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,Z7374,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4967 u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,Z6632,Z2871,Z2871⟩,⟨Z3739,(R Z7641 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4173 u78 78) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1016,Z1016⟩,⟨(R Z2135 u109 109),(R Z6024 u118 118),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3116,Z6875,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z308 15),(R Z4739 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R Z5423 u90 90),Z1301,Z1301⟩,⟨(R u49 Z2509 49),Z6268,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4857,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2678,Z6500,Z2678,Z2678⟩,⟨Z3574,Z7429,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z755 79),(R Z4999 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1811,(R (R (R Z5767 u36 36) u100 100) u126 126),Z1811,Z1811⟩,⟨(R u49 Z2929 49),(R Z6683 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3795,Z7668,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u90 90),Z141,Z141⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5166 u78 78),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u106 Z2178 106),Z6070,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3175 u109 109) u126 126),Z6941,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨Z354,(R Z4765 u78 78),Z354,Z354⟩,⟨Z1371,(R Z5453 u126 126),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z6316,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7161 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4899 u112 112),Z586,Z586⟩,⟨Z1510,(R (R Z5611 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2707 49),Z6540,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7488 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5032 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1954 102),(R (R Z5834 u112 112) u126 126),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2978,(R Z6729 u118 118),Z2978,Z2978⟩,⟨Z3858,(R Z7716 u118 118),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3993 u90 90),Z7788,(R u1 Z12 1)⟩,⟨Z951,(R (R (R Z5063 u36 36) u78 78) u100 100),Z951,Z951⟩,⟨Z2009,Z5942,Z2009,Z2009⟩,⟨(R u127 Z3062 127),Z6785,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4515 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1201 24),(R Z5224 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨(R u127 Z3251 127),Z7035,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4810,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1405,Z5506,Z1405,Z1405⟩,⟨(R u49 Z2595 49),Z6422,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z7338,Z3458,Z3458⟩⟩,⟨⟨Z679,(R (R Z4952 u76 76) u90 90),Z679,Z679⟩,⟨Z1645,(R Z5700 u109 109),Z1645,Z1645⟩,⟨(R u127 Z2837 127),(R Z6594 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,Z7618,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4117 u76 76) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z988 24),(R (R (R Z5111 u78 78) u90 90) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨Z3099,Z6828,Z3099,Z3099⟩⟩,⟨⟨(R Z268 u22 22),Z4685,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5269 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z459,Z4835,Z459,Z459⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5529 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2645,Z6468,Z2645,Z2645⟩,⟨Z3545,(R Z7390 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4973 u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5743 u109 109) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2878 24),(R Z6646 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3759,Z7647,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4188 u78 78) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5138 u36 36) u78 78) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2166 106),Z6032,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3120,Z6882,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4746 u76 76) u109 109),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1310 u18 18),Z5431,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u49 Z2516 49),Z6284,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,(R Z7126 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z5563 u90 90),Z1491,Z1491⟩,⟨Z2686,Z6512,Z2686,Z2686⟩,⟨Z3589,Z7445,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5008 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2943 113),(R Z6702 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3811,(R Z7676 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z158,(R Z4411 u90 90),Z158,Z158⟩,⟨(R u24 Z1136 24),(R (R Z5188 u78 78) u112 112),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2182 106),Z6082,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3199,Z6971,Z3199,Z3199⟩⟩,⟨⟨(R u24 Z365 24),(R Z4770 u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨(R u113 Z2537 113),Z6328,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R Z7170 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z590,(R Z4903 u126 126),Z590,Z590⟩,⟨Z1519,(R (R (R Z5616 u36 36) u100 100) u126 126),Z1519,Z1519⟩,⟨(R u113 Z2744 113),Z6552,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z7573,Z3639,Z3639⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z5044 u76 76),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5857 u112 112),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2990 u42 42),Z6738,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3863,(R Z7730 u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4065 u76 76) u90 90),(R Z7825 u118 118),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),(R Z5091 u78 78),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨Z3085,Z6806,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4560 u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5234 u90 90) u126 126),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2252,Z6132,Z2252,Z2252⟩,⟨(R u127 Z3255 127),Z7058,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4814 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1409,(R Z5510 u90 90),Z1409,Z1409⟩,⟨(R u49 Z2607 49),Z6440,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,Z7350,Z3464,Z3464⟩⟩,⟨⟨Z692,(R (R (R Z4956 u36 36) u76 76) u100 100),Z692,Z692⟩,⟨(R Z1656 u88 88),(R Z5706 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2847 127),Z6608,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R Z7632 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4133 u78 78) u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),(R Z5116 u78 78),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2104 u42 42),Z6002,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3106,Z6841,Z3106,Z3106⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4720 u112 112) u126 126),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),(R (R Z5275 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7110,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z471,(R Z4845 u112 112),Z471,Z471⟩,⟨Z1452,(R (R Z5538 u90 90) u112 112),Z1452,Z1452⟩,⟨Z2656,Z6476,Z2656,Z2656⟩,⟨Z3551,(R Z7397 u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z747 79),(R Z4980 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5749 u112 112) u126 126),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6656,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3763,Z7652,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4332 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R Z5146 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2170 106),Z6052,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3125 63),(R Z6899 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4750 u76 76) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5439 u112 112),Z1343,Z1343⟩,⟨(R u49 Z2521 49),Z6292,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3351,Z7136,Z3351,Z3351⟩⟩,⟨⟨(R Z562 u76 76),Z4880,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R (R Z5581 u90 90) u112 112),Z1497,Z1497⟩,⟨(R Z2696 u100 100),Z6524,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3596,Z7453,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R Z6710 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3820,(R Z7685 u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4432 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1177 u88 88),(R (R Z5192 u78 78) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2192,(R Z6094 u118 118),Z2192,Z2192⟩,⟨(R Z3203 u46 46),Z6977,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u24 Z373 24),(R (R Z4774 u36 36) u100 100),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1393,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6340,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z7299,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5649 u112 112) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u38 38),(R Z6564 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3645,Z7578,Z3645,Z3645⟩⟩,⟨⟨Z934,(R (R Z5049 u76 76) u109 109),Z934,Z934⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5864 u109 109) u112 112),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3018,Z6764,Z3018,Z3018⟩,⟨Z3873,Z7736,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7752 u118 118),(R u1 Z4 1)⟩,⟨Z939,(R Z5054 u76 76),Z939,Z939⟩,⟨Z1989,Z5874,Z1989,Z1989⟩,⟨(R u127 Z3045 127),Z6772,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4468 u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1188 24),(R (R Z5212 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2214,Z6108,Z2214,Z2214⟩,⟨(R u63 Z3238 63),(R Z6990 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z394,(R Z4799 u90 90),Z394,Z394⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨(R u113 Z2569 113),Z6402,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z7329,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R Z4922 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5666 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6574,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3665,Z7590,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7848 u118 118),(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R (R Z5101 u78 78) u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2040,Z5980,Z2040,Z2040⟩,⟨Z3091,Z6818,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4577 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6150,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3261 127),Z7071,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4821 u90 90) u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5519 u90 90),Z1414,Z1414⟩,⟨(R u113 Z2623 113),Z6450,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z7360 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),(R Z4964 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5714 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R Z6622 u118 118),Z2859,Z2859⟩,⟨Z3733,Z7637,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1010 82),(R Z5124 u78 78),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u106 Z2113 106),Z6018,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3113,Z6864,Z3113,Z3113⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4736 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1295,(R Z5419 u90 90),Z1295,Z1295⟩,⟨(R Z2477 u46 46),Z6256,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3299 127),Z7117,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4853,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1470,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1470,Z1470⟩,⟨(R Z2671 u36 36),Z6492,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3566,Z7424,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),Z6680,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3774,(R Z7665 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6064,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3140 63),(R Z6930 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4757 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R Z5450 u112 112),Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z6310,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7155,Z3359,Z3359⟩⟩,⟨⟨Z580,(R (R Z4894 u109 109) u112 112),Z580,Z580⟩,⟨Z1504,Z5605,Z1504,Z1504⟩,⟨(R u49 Z2701 49),Z6534,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3618,(R Z7481 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1923 u109 109),Z5826,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2965,Z6720,Z2965,Z2965⟩,⟨Z3847,Z7700,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3883,Z7762,(R u1 Z8 1)⟩,⟨Z948,(R (R Z5059 u78 78) u90 90),Z948,Z948⟩,⟨Z2002,Z5930,Z2002,Z2002⟩,⟨(R u127 Z3056 127),Z6778,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4508,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),Z5220,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z7007 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4807,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1402,(R (R Z5499 u109 109) u112 112),Z1402,Z1402⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6412,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3452,Z7333,Z3452,Z3452⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R (R Z4927 u36 36) u76 76) u100 100),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u24 Z1617 24),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7604,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4104 u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100),Z979,Z979⟩,⟨(R u102 Z2060 102),Z5988,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3095,Z6824,Z3095,Z3095⟩⟩,⟨⟨Z247,(R (R (R Z4588 u36 36) u100 100) u126 126),Z247,Z247⟩,⟨Z1273,Z5265,Z1273,Z1273⟩,⟨(R Z2317 u46 46),(R Z6162 u118 118),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3265 63),Z7102,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4827,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1438,(R Z5526 u90 90),Z1438,Z1438⟩,⟨(R u113 Z2634 113),Z6458,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,Z7378,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4968 u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2872 24),Z6636,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3741,Z7642,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u78 78) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R (R Z5134 u78 78) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6026,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3117,(R Z6876 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z309 15),(R Z4740 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R (R Z5427 u90 90) u112 112),Z1304,Z1304⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z7121,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z529 15),(R Z4858 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1480,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1480,Z1480⟩,⟨Z2680,Z6504,Z2680,Z2680⟩,⟨Z3575,(R Z7432 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z5000 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5774 u36 36) u100 100) u109 109),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2930 49),(R Z6684 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3799,Z7670,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R Z4397 u90 90),Z146,Z146⟩,⟨Z1129,(R (R Z5168 u78 78) u112 112),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6072,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3182,Z6959,Z3182,Z3182⟩⟩,⟨⟨(R u24 Z356 24),(R Z4766 u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1375,(R (R Z5454 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u113 Z2532 113),Z6322,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,Z7164,Z3376,Z3376⟩⟩,⟨⟨Z587,(R (R Z4900 u112 112) u126 126),Z587,Z587⟩,⟨Z1512,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2719 49),Z6544,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5835,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2986 u42 42),Z6732,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3859,Z7724,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u90 90),Z7795,(R u1 Z18 1)⟩,⟨Z960,(R Z5070 u78 78),Z960,Z960⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u127 Z3063 127),Z6788,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4516 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1202 24),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2242,Z6127,Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R Z7036 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨Z1406,(R Z5507 u126 126),Z1406,Z1406⟩,⟨(R u49 Z2596 49),Z6428,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7340,Z3460,Z3460⟩⟩,⟨⟨Z682,(R Z4953 u76 76),Z682,Z682⟩,⟨(R Z1653 u88 88),(R Z5702 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2840 127),(R Z6596 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7625 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4119 u76 76) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z989 24),(R (R Z5112 u78 78) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2095,Z5996,Z2095,Z2095⟩,⟨Z3100,Z6834,Z3100,Z3100⟩⟩,⟨⟨(R Z269 u38 38),(R Z4704 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5271 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7107,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z460,Z4836,Z460,Z460⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5531 u90 90) u126 126),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2647,Z6472,Z2647,Z2647⟩,⟨Z3546,Z7391,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5745 u109 109),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2891,(R Z6648 u118 118),Z2891,Z2891⟩,⟨Z3760,Z7649,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4213 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R Z5140 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6040,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3121,(R Z6883 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4747 u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1311,Z5432,Z1311,Z1311⟩,⟨(R u49 Z2517 49),(R Z6286 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4865 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R (R Z5573 u90 90) u112 112),Z1494,Z1494⟩,⟨Z2688,Z6514,Z2688,Z2688⟩,⟨Z3591,Z7446,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),(R Z5009 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z6704 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3813,Z7679,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4419 u90 90) u126 126),Z162,Z162⟩,⟨Z1148,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1148,Z1148⟩,⟨(R u106 Z2186 106),Z6084,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3200 u46 46),Z6972,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z366,Z4771,Z366,Z366⟩,⟨Z1389,(R Z5463 u126 126),Z1389,Z1389⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6330,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3412,Z7171,Z3412,Z3412⟩⟩,⟨⟨Z591,(R (R Z4904 u76 76) u78 78),Z591,Z591⟩,⟨(R u86 Z1528 86),(R Z5639 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2745 113),Z6558,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z7575,Z3641,Z3641⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5046 u76 76) u126 126),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1963 102),(R (R Z5859 u112 112) u126 126),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u106 Z2994 106),Z6745,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3864,Z7731,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4067 u76 76) u90 90),Z7826,(R u65 Z23 65)⟩,⟨(R Z966 u81 81),(R (R (R Z5092 u36 36) u78 78) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨Z3086,Z6807,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4565 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5236,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,⟨(R u127 Z3257 127),Z7065,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4815 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1410,Z1410⟩,⟨(R u49 Z2609 49),(R Z6444 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R Z7351 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z693 u46 46),(R Z4958 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1657 u88 88),(R (R Z5709 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2849 127),Z6610,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,Z7633,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4135 u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2105 u42 42),Z6004,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3108,Z6843,Z3108,Z3108⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4721,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,(R (R (R Z5276 u36 36) u100 100) u126 126),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7111,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z476,Z4846,Z476,Z476⟩,⟨Z1465,(R Z5539 u90 90),Z1465,Z1465⟩,⟨Z2665,Z6484,Z2665,Z2665⟩,⟨Z3553,Z7411,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R (R Z2908 u88 88) u118 118),Z6664,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3764,Z7653,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4369 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z5147 u78 78) u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2171 106),Z6054,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3126 63),Z6900,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4753 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,Z5440,Z1349,Z1349⟩,⟨(R u49 Z2522 49),Z6300,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R Z7143 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4881,Z567,Z567⟩,⟨Z1499,(R (R (R Z5583 u90 90) u112 112) u126 126),Z1499,Z1499⟩,⟨(R Z2697 u100 100),(R Z6526 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1891,(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),Z1891,Z1891⟩,⟨(R u113 Z2955 113),(R Z6712 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7687 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4440,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5208 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2193,(R Z6096 u118 118),Z2193,Z2193⟩,⟨(R u63 Z3232 63),Z6979,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z375,(R Z4780 u112 112),Z375,Z375⟩,⟨Z1394,(R (R Z5470 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z6342 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z7304,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5650,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),Z6566,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3647,Z7583,Z3647,Z3647⟩⟩,⟨⟨Z935,(R (R (R Z5050 u76 76) u109 109) u126 126),Z935,Z935⟩,⟨Z1977,(R Z5869 u112 112),Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3874,(R Z7739 u118 118),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7753,(R u1 Z5 1)⟩,⟨Z940,(R (R Z5055 u76 76) u126 126),Z940,Z940⟩,⟨Z1990,Z5890,Z1990,Z1990⟩,⟨(R u127 Z3049 127),Z6774,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4475 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1189 24),Z5216,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨(R u63 Z3239 63),Z6991,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z397,Z4800,Z397,Z397⟩,⟨Z1399,(R Z5495 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2570 113),Z6404,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,(R Z7330 u118 118),Z3439,Z3439⟩⟩,⟨⟨Z643,(R (R Z4923 u76 76) u90 90),Z643,Z643⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,Z6576,Z2806,Z2806⟩,⟨Z3668,(R Z7595 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7852 u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z976 24),(R (R Z5102 u78 78) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨Z3092,Z6819,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4579 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R Z5248 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2312,Z6152,Z2312,Z2312⟩,⟨(R u127 Z3262 127),Z7072,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4822 u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R (R Z5520 u90 90) u126 126),Z1425,Z1425⟩,⟨(R u113 Z2624 113),Z6452,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7365,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4965 u76 76) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2860,(R Z6624 u118 118),Z2860,Z2860⟩,⟨Z3735,Z7638,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u78 78),Z88,Z88⟩,⟨(R u82 Z1011 82),(R (R Z5126 u78 78) u126 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u106 Z2119 106),Z6020,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3114,Z6866,Z3114,Z3114⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4737 u76 76) u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1298,(R Z5420 u90 90),Z1298,Z1298⟩,⟨(R Z2478 u46 46),Z6260,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7118,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z512,(R Z4855 u112 112),Z512,Z512⟩,⟨Z1471,(R (R (R (R Z5546 u36 36) u90 90) u100 100) u109 109),Z1471,Z1471⟩,⟨(R Z2672 u36 36),Z6494,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3569,Z7426,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4997 u76 76) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R (R Z5765 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6681 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3793,Z7666,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4389 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2176 106),Z6066,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3163 127),Z6934,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R (R (R Z4758 u36 36) u78 78) u100 100),Z349,Z349⟩,⟨Z1366,Z5451,Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z6312,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R Z7156 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4895 u109 109),Z581,Z581⟩,⟨Z1506,Z5606,Z1506,Z1506⟩,⟨(R u49 Z2705 49),Z6536,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3619,Z7482,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1951 102),(R (R Z5828 u109 109) u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2972,Z6726,Z2972,Z2972⟩,⟨Z3848,Z7713,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7766 u118 118),(R u1 Z9 1)⟩,⟨Z949,(R Z5061 u78 78),Z949,Z949⟩,⟨Z2003,Z5934,Z2003,Z2003⟩,⟨(R u127 Z3057 127),Z6781,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z194,(R Z4512 u126 126),Z194,Z194⟩,⟨(R u24 Z1199 24),(R Z5221 u126 126),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨(R u127 Z3249 127),Z7017,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4808 u109 109),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1403,(R Z5504 u112 112),Z1403,Z1403⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6416,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3454,Z7335,Z3454,Z3454⟩⟩,⟨⟨Z676,(R Z4934 u76 76),Z676,Z676⟩,⟨Z1629,(R Z5694 u112 112),Z1629,Z1629⟩,⟨Z2829,Z6590,Z2829,Z2829⟩,⟨Z3690,Z7611,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4108 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R Z5107 u78 78) u90 90),Z980,Z980⟩,⟨(R u102 Z2072 102),Z5990,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3096,Z6826,Z3096,Z3096⟩⟩,⟨⟨Z249,Z4637,Z249,Z249⟩,⟨Z1277,Z5266,Z1277,Z1277⟩,⟨(R Z2318 u46 46),(R Z6164 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4828 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5527 u90 90) u109 109),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7380,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨(R u24 Z2875 24),Z6642,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3756,Z7644,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4180 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5135 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2164 106),Z6028,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3118,Z6877,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R Z5428 u90 90),Z1307,Z1307⟩,⟨(R u49 Z2514 49),Z6276,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7123,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4860 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126),Z1482,Z1482⟩,⟨Z2682,Z6508,Z2682,Z2682⟩,⟨Z3578,Z7433,Z3578,Z3578⟩⟩,⟨⟨Z758,(R (R (R Z5002 u36 36) u76 76) u100 100),Z758,Z758⟩,⟨(R Z1813 u100 100),(R (R (R Z5775 u36 36) u100 100) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2932 49),Z6686,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3800,(R Z7671 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4408 u90 90) u112 112),Z149,Z149⟩,⟨(R u24 Z1130 24),(R (R (R Z5186 u78 78) u109 109) u126 126),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6076,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3188,(R Z6969 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4767 u78 78) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨(R u113 Z2534 113),Z6324,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7165 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z588,Z4901,Z588,Z588⟩,⟨Z1513,(R (R Z5614 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2739 113),Z6546,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7568,Z3635,Z3635⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5035 u76 76) u126 126),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1957 102),(R Z5836 u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2987,Z6736,Z2987,Z2987⟩,⟨Z3860,(R Z7725 u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u36 36) u100 100),(R Z7796 u118 118),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5088 u78 78) u90 90),Z961,Z961⟩,⟨Z2025,Z5956,Z2025,Z2025⟩,⟨Z3071,Z6790,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z201 1),Z4545,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5230 u90 90) u109 109),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2248,Z6128,Z2248,Z2248⟩,⟨(R u127 Z3253 127),Z7056,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4812 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5508 u126 126),Z1407,Z1407⟩,⟨(R u49 Z2597 49),Z6430,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7341 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z685,(R Z4954 u76 76),Z685,Z685⟩,⟨(R Z1654 u88 88),(R (R Z5704 u112 112) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,Z7626,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4120 u76 76) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R (R Z5114 u78 78) u90 90) u126 126),Z990,Z990⟩,⟨Z2096,Z5998,Z2096,Z2096⟩,⟨Z3101,Z6836,Z3101,Z3101⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4709 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5273 u36 36) u100 100) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7108,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z462,(R Z4837 u126 126),Z462,Z462⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2652,Z6473,Z2652,Z2652⟩,⟨Z3547,(R Z7395 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4976 u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5747 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2902,Z6652,Z2902,Z2902⟩,⟨Z3761,(R Z7650 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4313 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R (R Z5144 u78 78) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6042,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3122,Z6889,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z331 79),(R Z4748 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),(R (R Z5433 u36 36) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u49 Z2518 49),(R Z6288 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4866 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R (R Z5577 u90 90) u109 109) u112 112),Z1495,Z1495⟩,⟨Z2691,Z6516,Z2691,Z2691⟩,⟨Z3593,Z7448,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z762 15),(R Z5010 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R (R Z5780 u36 36) u100 100) u109 109),Z1871,Z1871⟩,⟨(R u113 Z2947 113),Z6706,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3816,(R Z7680 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4420 u90 90) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1168,(R Z5190 u78 78),Z1168,Z1168⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R Z3201 u46 46),Z6974,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u24 Z369 24),Z4772,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1390,(R (R Z5465 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2541,Z6332,Z2541,Z2541⟩,⟨Z3413,(R Z7172 u118 118),Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z4906 u76 76) u78 78),Z618,Z618⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R Z5643 u109 109) u112 112),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R Z2750 u118 118),Z6560,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3642,(R Z7576 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z917,(R (R (R Z5047 u76 76) u109 109) u112 112),Z917,Z917⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5860,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u106 Z3005 106),(R Z6746 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3866,(R Z7732 u118 118),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4068 u76 76) u90 90),Z7831,(R u65 Z24 65)⟩,⟨(R Z967 u81 81),(R (R Z5098 u78 78) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨Z3087,Z6815,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4568 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1207 24),(R (R Z5237 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6140,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3258 127),(R Z7066 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5513 u90 90),Z1411,Z1411⟩,⟨(R u49 Z2610 49),Z6445,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7355,Z3467,Z3467⟩⟩,⟨⟨(R Z694 u46 46),(R Z4960 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),Z6612,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,Z7634,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4136 u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R Z5119 u78 78),Z1004,Z1004⟩,⟨(R Z2107 u42 42),Z6008,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3109,Z6845,Z3109,Z3109⟩⟩,⟨⟨(R u86 Z276 86),(R Z4728 u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1291,Z5310,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7113,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4847,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1466,(R Z5540 u90 90),Z1466,Z1466⟩,⟨(R Z2668 u36 36),(R Z6486 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,(R Z7421 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4987 u76 76) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,(R Z5751 u126 126),Z1782,Z1782⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6668 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3765,Z7655,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4372 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2172 106),Z6056,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),Z6920,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4754 u78 78) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1350,Z5441,Z1350,Z1350⟩,⟨(R u49 Z2524 49),Z6304,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7144,Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4890 u112 112),Z574,Z574⟩,⟨Z1500,(R (R Z5585 u90 90) u126 126),Z1500,Z1500⟩,⟨(R Z2698 u100 100),(R Z6528 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3614,(R Z7466 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R (R Z5786 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),Z6713,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3830,Z7690,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4448,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1180 u88 88),Z5209,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,Z6098,Z2198,Z2198⟩,⟨(R u63 Z3233 63),(R Z6980 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z383,Z4781,Z383,Z383⟩,⟨Z1395,(R (R Z5471 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R Z6344 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7305 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4918 u76 76) u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5651 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6568,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩,⟨⟨Z936,(R (R Z5051 u76 76) u112 112),Z936,Z936⟩,⟨Z1978,(R (R Z5870 u112 112) u126 126),Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z6768,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3875,Z7741,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7760,(R u1 Z6 1)⟩,⟨Z941,(R (R Z5056 u76 76) u126 126),Z941,Z941⟩,⟨Z1993,Z5910,Z1993,Z1993⟩,⟨(R u127 Z3050 127),Z6776,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4484,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),(R Z5218 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2230,Z6112,Z2230,Z2230⟩,⟨(R u63 Z3242 63),Z6994,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4802,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,Z5496,Z1400,Z1400⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6408,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3449,Z7331,Z3449,Z3449⟩⟩,⟨⟨(R u79 Z656 79),(R Z4924 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7596,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4092 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z977 24),(R (R Z5103 u78 78) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5984,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3093,Z6821,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4580 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,Z5255,Z1260,Z1260⟩,⟨Z2313,Z6158,Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R Z7080 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4823 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7368 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4966 u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,Z6628,Z2870,Z2870⟩,⟨Z3737,Z7640,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1012 82),(R Z5127 u78 78),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2125,(R Z6022 u118 118),Z2125,Z2125⟩,⟨Z3115,(R Z6867 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z300,(R Z4738 u76 76),Z300,Z300⟩,⟨Z1300,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1300,Z1300⟩,⟨Z2479,Z6264,Z2479,Z2479⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4856,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z1478,Z1478⟩,⟨(R Z2673 u36 36),Z6496,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,Z7427,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4998 u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R (R Z5766 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2926 49),(R Z6682 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3794,Z7667,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R Z4391 u90 90),Z139,Z139⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u106 Z2177 106),Z6068,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3165 127),Z6938,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R (R Z4764 u78 78) u112 112),Z353,Z353⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R u113 Z2530 113),Z6314,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,Z7157,Z3373,Z3373⟩⟩,⟨⟨Z585,(R Z4898 u112 112),Z585,Z585⟩,⟨Z1507,(R (R Z5609 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2706 49),Z6538,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7487,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5031 u76 76) u109 109),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5833 u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2976,Z6728,Z2976,Z2976⟩,⟨Z3854,Z7715,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R Z7768 u118 118),(R u1 Z10 1)⟩,⟨Z950,(R Z5062 u78 78),Z950,Z950⟩,⟨Z2004,Z5935,Z2004,Z2004⟩,⟨(R u127 Z3061 127),Z6783,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4513 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1200 24),(R Z5222 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2240,Z6125,Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z7029 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4809 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1404,(R (R Z5505 u112 112) u126 126),Z1404,Z1404⟩,⟨Z2594,Z6420,Z2594,Z2594⟩,⟨Z3456,Z7336,Z3456,Z3456⟩⟩,⟨⟨Z677,(R Z4935 u76 76),Z677,Z677⟩,⟨Z1644,(R (R Z5698 u109 109) u112 112),Z1644,Z1644⟩,⟨(R u127 Z2834 127),Z6592,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3691,Z7617,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z987 24),(R (R Z5109 u78 78) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5992,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3097,(R Z6827 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z258,(R Z4648 u126 126),Z258,Z258⟩,⟨Z1280,(R Z5267 u126 126),Z1280,Z1280⟩,⟨(R Z2319 u46 46),Z6166,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3267 63),(R Z7105 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z455,(R Z4834 u112 112),Z455,Z455⟩,⟨(R Z1442 u90 90),(R (R Z5528 u90 90) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2636 113),Z6464,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7389,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4971 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5741,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2877 24),Z6644,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3758,Z7645,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4184 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1045 u22 22),(R (R Z5137 u78 78) u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2165 106),Z6030,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3119,(R Z6881 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z318 15),(R Z4745 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1309 u18 18),(R (R Z5430 u90 90) u126 126),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u49 Z2515 49),Z6282,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,Z7125,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4863 u36 36) u100 100) u109 109),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z5562 u90 90) u112 112),Z1490,Z1490⟩,⟨Z2684,Z6510,Z2684,Z2684⟩,⟨Z3579,Z7436,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z759 15),(R Z5006 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),(R (R Z5776 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2940 113),Z6688,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3810,Z7672,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,(R Z4409 u90 90),Z152,Z152⟩,⟨(R u24 Z1135 24),(R (R Z5187 u78 78) u112 112),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6080,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3195,Z6970,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z363 24),Z4769,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨(R u113 Z2535 113),Z6326,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩,⟨⟨Z589,(R Z4902 u126 126),Z589,Z589⟩,⟨Z1516,(R (R Z5615 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z7571,Z3637,Z3637⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5043 u76 76) u112 112),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5853 u109 109) u112 112),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2989 u42 42),Z6737,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3861,Z7726,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4052 u76 76) u78 78),Z7824,(R u65 Z20 65)⟩,⟨(R Z964 u81 81),(R Z5089 u78 78),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2027,Z5960,Z2027,Z2027⟩,⟨Z3082,(R Z6791 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z206 1),Z4547,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5232 u90 90),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨(R u127 Z3254 127),Z7057,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4813 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z5509 u90 90),Z1408,Z1408⟩,⟨(R u49 Z2598 49),Z6432,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z7342,Z3463,Z3463⟩⟩,⟨⟨Z688,(R Z4955 u76 76),Z688,Z688⟩,⟨Z1655,Z5705,Z1655,Z1655⟩,⟨(R u127 Z2846 127),Z6602,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4121 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z998 82),(R Z5115 u78 78),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2102,Z6000,Z2102,Z2102⟩,⟨Z3105,(R Z6837 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4716 u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5274 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7109,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z465,(R (R Z4839 u36 36) u100 100),Z465,Z465⟩,⟨Z1447,(R Z5534 u90 90),Z1447,Z1447⟩,⟨Z2654,Z6474,Z2654,Z2654⟩,⟨Z3550,Z7396,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4977 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5748 u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2906 u118 118),Z6654,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3762,Z7651,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4315 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R Z5145 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6044,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3123,Z6890,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z334 79),(R Z4749 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R Z5438 u109 109),Z1341,Z1341⟩,⟨(R u49 Z2519 49),Z6290,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3327,(R Z7135 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5578 u90 90) u109 109),Z1496,Z1496⟩,⟨(R Z2694 u100 100),Z6522,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,(R Z7451 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5011 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2952 113),Z6708,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,Z7681,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4424,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1176 u88 88),(R (R Z5191 u78 78) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,Z6092,Z2191,Z2191⟩,⟨(R Z3202 u46 46),Z6975,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u24 Z372 24),Z4773,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1392,(R (R (R Z5468 u36 36) u100 100) u109 109),Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6338,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4910 u76 76) u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,(R Z5647 u112 112),Z1553,Z1553⟩,⟨Z2755,(R Z6562 u118 118),Z2755,Z2755⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨Z922,(R (R Z5048 u76 76) u109 109),Z922,Z922⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5863 u109 109) u112 112),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6747,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3868,Z7734,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4072 u76 76),(R Z7846 u118 118),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R Z5099 u78 78),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z5972,Z2038,Z2038⟩,⟨Z3088,(R Z6816 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4571 u36 36) u100 100) u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5244,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6144,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3259 127),Z7067,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4818 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R (R Z5517 u90 90) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2621 113),Z6447,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7357,Z3498,Z3498⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4962 u76 76) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5712 u36 36) u100 100) u109 109),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),Z6618,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,Z7635,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4140 u78 78),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1005,(R Z5121 u78 78),Z1005,Z1005⟩,⟨(R Z2108 u42 42),Z6010,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3111,(R Z6846 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4733 u76 76) u78 78),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1292,(R Z5311 u126 126),Z1292,Z1292⟩,⟨(R Z2475 u46 46),Z6252,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3295 127),Z7115,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4848 u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1468,(R (R Z5541 u90 90) u126 126),Z1468,Z1468⟩,⟨Z2669,(R Z6488 u118 118),Z2669,Z2669⟩,⟨Z3563,Z7422,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z750 79),(R Z4988 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z5752 u126 126),Z1783,Z1783⟩,⟨(R (R Z2911 u88 88) u118 118),Z6672,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3767,Z7659,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4376 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z5151 u36 36) u78 78) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6060,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u63 Z3128 63),Z6927,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4755 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,(R Z5442 u126 126),Z1362,Z1362⟩,⟨(R u113 Z2525 113),Z6306,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z7150 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z576,Z4891,Z576,Z576⟩,⟨Z1501,(R (R Z5588 u36 36) u100 100),Z1501,Z1501⟩,⟨(R Z2699 u100 100),Z6530,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3615,Z7469,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5787 u36 36) u100 100) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),Z6715,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3842,Z7692,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z173,(R Z4456 u112 112),Z173,Z173⟩,⟨Z1181,Z5210,Z1181,Z1181⟩,⟨Z2203,Z6100,Z2203,Z2203⟩,⟨(R u63 Z3234 63),Z6981,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z386,Z4782,Z386,Z386⟩,⟨Z1396,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1396,Z1396⟩,⟨(R u49 Z2547 49),Z6346,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z7320,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4919 u76 76) u78 78),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5653 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6570,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3661,(R Z7586 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z937,(R (R Z5052 u76 76) u112 112),Z937,Z937⟩,⟨Z1983,(R (R Z5871 u112 112) u126 126),Z1983,Z1983⟩,⟨(R u63 Z3036 63),Z6769,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3876,Z7749,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31017 ok31017)
