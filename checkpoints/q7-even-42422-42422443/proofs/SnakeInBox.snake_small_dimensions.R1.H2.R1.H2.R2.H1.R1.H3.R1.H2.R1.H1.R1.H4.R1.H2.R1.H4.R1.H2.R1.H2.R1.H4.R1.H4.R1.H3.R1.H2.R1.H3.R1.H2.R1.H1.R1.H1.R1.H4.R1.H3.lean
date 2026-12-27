import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050865) (lf 8117396136133673811988) (lf 57349)) (node (lf 1319055) (lf 16913031292) (lf 8560280157574954451026) (lf 1319055)) (node (lf 1564855) (lf 8855337974269622157364) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 1062957277017636932) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 7305793449980110340134) (lf 79791760533807327459983364)) (node (lf 102815948431499) (lf 1080949679992307736) (lf 102815948431499) (lf 102815948431499)) (node (lf 15638012101) (lf 117661166649416) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784712) (lf 3539285) (lf 1098976173398392882) (lf 1224996691971784712)) (node (lf 133602945179827) (lf 7084324429206577840156) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544308438262509879316) (lf 860280996711710732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205941) (lf 8560172030501967134728) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 878287698908119056) (lf 1062957271447273532) (lf 13745439023113)) (node (lf 8120639541) (lf 9297978762848117375020) (lf 8120639541) (lf 8120639541)) (node (lf 2105561) (lf 891817740988891178) (lf 2105561) (lf 2105561)) (node (lf 16980598971) (lf 118756651532300) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8117450179329202356244) (lf 1597575)) (node (lf 12953329821) (lf 7379400270195359711248) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 7084387493895012302902) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 118760813355082) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3522871) (lf 7453286339975785627690) (lf 10403029131)) (node (lf 1417387) (lf 1135002771930857496) (lf 1417387) (lf 1417387)) (node (lf 981897982089117834) (lf 16107044948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 6789149491433807593480) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 3514795) (lf 9002920932959310135346) (lf 1543675923)) (node (lf 33538930286613) (lf 7084369465202851627036) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 990896930777956364) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 1062968268442927112) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 1597464) (lf 1044956066809086012) (lf 10537361555)) (node (lf 33539064487979) (lf 131952938975276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 909832140035276850) (lf 1990887) (lf 1990887)) (node (lf 68726792364093) (lf 990910674673303564) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1155205) (lf 3522833) (lf 9002956945263654748180) (lf 1155205)) (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9298276005921082507318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792478765) (lf 120960776134748) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 7453367404769078444074) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 1116992771199516696) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 107764958093380) (lf 1695889) (lf 1695889)) (node (lf 8255332403) (lf 6789203534629336137736) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 3457393) (lf 1062950674377441336) (lf 1220629)) (node (lf 31339772796967) (lf 900805693018800156) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 882810540257738772) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259417144) (lf 8707529812508821061644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51129237020685) (lf 927848737165393964) (lf 8117513256112264724548) (lf 51129237020685)) (node (lf 35738222026805) (lf 100067235512366) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908965) (lf 945860937456959544) (lf 1908965) (lf 1908965)) (node (lf 1153060609606975708) (lf 972868788909555732) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 9002776811174164250662) (lf 11208351879)) (node (lf 7046897703) (lf 136349106503696) (lf 7046897703) (lf 7046897703)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399415980) (lf 1099005860212703327) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5301985295) (lf 3195211) (lf 1062968270724628522) (lf 5301985295)) (node (lf 131954281660588) (lf 688152) (lf 131954281660588) (lf 131954281660588)) (node (lf 133605361344659) (lf 945860934235734024) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 8560117987306438590472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516703378) (lf 3187075) (lf 990910677626093624) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 9150666010240467468316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 860280998456541222) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956054201) (lf 8560054939110678544396) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489084564) (lf 13087801408) (lf 8117513257211776352326) (lf 990879889489084564)) (node (lf 33538661785629) (lf 6863008549512073887796) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 127556167467068) (lf 6912794663) (lf 6912794663)) (node (lf 2105583) (lf 801722101559345172) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 548869) (lf 2105593) (lf 882786895388966932) (lf 548869)) (node (lf 1564827) (lf 131954482479188) (lf 9003074072938827055186) (lf 1564827)) (node (lf 70922862567481) (lf 117659824472116) (lf 70922862567481) (lf 70922862567481)) (node (lf 136905372803303) (lf 909835982755938374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3457327) (lf 8560172046994641551398) (lf 109960357789828)) (node (lf 837765199746654346) (lf 819749693805658136) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564270217) (lf 138551887888456) (lf 14564270217) (lf 14564270217)) (node (lf 8855513644349823500462) (lf 6567707497755597504520) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 3490135) (lf 8117450195821876772914) (lf 9731956873)) (node (lf 837769598330101906) (lf 9150359765465805717532) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12618104422856248672278) (lf 828739303625916428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863540) (lf 972886380290555912) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330320810210796666888) (lf 927848735286345744) (lf 990900775847247932) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 9150422824656682041388) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 118760074985514) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 7305793435686459179020) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 873778601320824964) (lf 3211529) (lf 972886381095862292) (lf 873778601320824964)) (node (lf 1581217) (lf 9297861653864642740240) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1044946171204460618) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3506491) (lf 828755793951522858) (lf 13624270987)) (node (lf 15906218155) (lf 900818886352863256) (lf 15906218155) (lf 15906218155)) (node (lf 61028197556295) (lf 131955757547606) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 8560036922513145774088) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422740499) (lf 3309923) (lf 1044953872751984690) (lf 3422740499)) (node (lf 12416622771) (lf 7084387479601361141788) (lf 12416622771) (lf 12416622771)) (node (lf 136903762043081) (lf 1062954524816015372) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880247) (lf 8707908112678497615880) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 136352529055768) (lf 1099005860212703292) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9150512896649229615148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 990889780932476978) (lf 1990851) (lf 1990851)) (node (lf 114852675792889672121417788) (lf 8560280119092047478796) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1613957) (lf 3326229) (lf 1098997066267262996) (lf 1613957)) (node (lf 56628540203047) (lf 7379535378184181071888) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 9150449853951027707962) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429734148749317144620) (lf 129756869156972) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293049477) (lf 3260741) (lf 8560172049193664806954) (lf 95118293049477)) (node (lf 16040452263) (lf 12482723864) (lf 16040452263) (lf 16040452263)) (node (lf 16174882961) (lf 860268901815189512) (lf 16174882961) (lf 16174882961)) (node (lf 16443662547) (lf 7748434226463977652232) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 3178869) (lf 972885284000137272) (lf 46732801155093)) (node (lf 101717107957911) (lf 113260167282716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820241098) (lf 909808494965243924) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905775554745) (lf 747674507984289804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 900827139535339566) (lf 990910678431400004) (lf 85837127537679366701088780)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547845) (lf 990893079467360312) (lf 16443547845) (lf 16443547845)) (node (lf 1056891) (lf 9002758786880050085908) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 828753594928267302) (lf 13356032135)) (node (lf 1333122668064718856) (lf 1134986279256752144) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 40136939708425) (lf 9298059838636526469184) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 6124949611188743929864) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3342667) (lf 9003056036550084984874) (lf 13892722831)) (node (lf 131954281644176) (lf 16643981336) (lf 131954281644176) (lf 131954281644176)) (node (lf 1089990970752647314) (lf 990866691188293640) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 891787497708158984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 3416479) (lf 8560280143281303289912) (lf 1237015)) (node (lf 31339772813337) (lf 95669054717996) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 882810541465698342) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812229816) (lf 7305712370893166362636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270359) (lf 109964249694280) (lf 1062968272603676742) (lf 270359)) (node (lf 95507501207548606221221916) (lf 8855256909476329340980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257831) (lf 134153237332028) (lf 15638257831) (lf 15638257831)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 548875) (lf 2105537) (lf 118757188403220) (lf 548875)) (node (lf 855771900466610318) (lf 810727101253746704) (lf 1099008065946943596) (lf 855771900466610318)) (node (lf 11806492703664705601568) (lf 138550545711156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803273) (lf 990900776048754758) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3227955) (lf 8560181054193896308774) (lf 1006739467)) (node (lf 1053944579064422538) (lf 927836086473162776) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 9298276015816687157320) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 7305577260705321746440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 3490139) (lf 7453376416366379712562) (lf 9731940489)) (node (lf 1089973376620322962) (lf 9297942725255005323292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748119) (lf 882810539720867852) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 8560199052099731406856) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345582600) (lf 107212852920344) (lf 118760812396604) (lf 10330428900450345582600)) (node (lf 136902151184567) (lf 109962706092076) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187)) (node (lf 68727732084845) (lf 8117450174931155845132) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 972888580119150612) (lf 1409392645)) (node (lf 12148121733) (lf 6641611572038928285712) (lf 12148121733) (lf 12148121733)) (node (lf 46734143692805) (lf 109963377180726) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906726059) (lf 118761350226002) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3326269) (lf 8707691958588081111082) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 1116991671687872536) (lf 15906218125) (lf 15906218125)) (node (lf 16040714443) (lf 136355548954736) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 765686707470549000) (lf 1974505) (lf 1974505))) (node (node (lf 10403094675) (lf 3260781) (lf 9003001997752602951730) (lf 10403094675)) (node (lf 16443154611) (lf 9150422815860589019164) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278219) (lf 860278798225293332) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 6272559594774731063308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 900827138327379996) (lf 972886384317087812) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 1135001672419541036) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 1062947375842844722) (lf 7852597349) (lf 7852597349)) (node (lf 139105067245789) (lf 9003074034455920082956) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 113262180548666) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 134154915053663) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907479523466) (lf 3211591) (lf 8560181056392919564330) (lf 774704907479523466)) (node (lf 16174669997) (lf 105558753935384) (lf 16174669997) (lf 16174669997)) (node (lf 50033618231379) (lf 860288693024784392) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 9002812823478508863496) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371656237074) (lf 3342709) (lf 9002893914660080746552) (lf 83418980840616371656237074)) (node (lf 135802102669463) (lf 131951865233436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 118757188689940) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283625) (lf 8707610877302113878028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 13087719478) (lf 8560280149878373056580) (lf 121506572230805)) (node (lf 68723570860077) (lf 900815588623450158) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449944167) (lf 107764957872188) (lf 7449944167) (lf 7449944167)) (node (lf 1007735) (lf 7231889370199221420052) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1140924423) (lf 3424553) (lf 8707691956389057855526) (lf 1140924423)) (node (lf 58827831894059) (lf 9298275985030361579536) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512069) (lf 119859653066816) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 630578718649188360) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 9002839868166017318962) (lf 7600842263877932630150)) (node (lf 63225610002451) (lf 136347495596056) (lf 63225610002451) (lf 63225610002451)) (node (lf 51132995624981) (lf 1062924286098661384) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434528969722038816768052) (lf 990866690986704904) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838675991) (lf 3359103) (lf 9003056044246666379320) (lf 5838675991)) (node (lf 66524816023607) (lf 7600869300864496861228) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1044940128051331110) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 828739301277106188) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 1117002671837872200) (lf 9003056051943247773766) (lf 221199)) (node (lf 95509714830349899516968988) (lf 7379535397975390371892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16577781927) (lf 909834889686761540) (lf 16577781927) (lf 16577781927)) (node (lf 1153058960071049406) (lf 8707664924895688933396) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1098959680723976212) (lf 1204357)) (node (lf 2214797329) (lf 1134986279256260624) (lf 9003074085033454960744) (lf 2214797329)) (node (lf 1153027620231119008) (lf 1080962874132299828) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425608) (lf 1062958370959122502) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885804043) (lf 3359031) (lf 9003001991155533185062) (lf 2885804043)) (node (lf 59926403964941) (lf 1135001672419213336) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175328513094792527882) (lf 131955220676686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723048) (lf 8117233999950018412552) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715081) (lf 3277149) (lf 8560181060790966075442) (lf 10805715081)) (node (lf 64325255864371) (lf 98966515908636) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 945860934504169484) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 8117513223126915891208) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107144219) (lf 107215269134360) (lf 120960775323708) (lf 6107144219)) (node (lf 136351858475188) (lf 9298059827641410191404) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925349) (lf 97862910705714) (lf 1925349) (lf 1925349)) (node (lf 70926889558077) (lf 7748524300655548481548) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 972892978165727252) (lf 10000343173)) (node (lf 15302295724) (lf 7379508356586416799760) (lf 15302295724) (lf 15302295724)) (node (lf 97926681115941660810297348) (lf 131953610063926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 1044950569250971730) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 1044928579018129450) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 900819985864507416) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071970524325265550) (lf 1135020364117213262) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255348851) (lf 972870987127537672) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 3285391) (lf 891813885987225656) (lf 14161207443)) (node (lf 134702591025301) (lf 864776895999770652) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 860288693830090772) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 7231790286609372577804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888187405) (lf 107212853379100) (lf 972888583340376132) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 7600869301964008489006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 882810542673657912) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653533) (lf 747678906030800916) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 765703200144965670) (lf 9597689991)) (node (lf 126455515504774) (lf 9664364560) (lf 126455515504774) (lf 126455515504774)) (node (lf 127008023060679) (lf 131953878499386) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 1098999268176199772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301739535) (lf 3342663) (lf 8560199070791429079082) (lf 5301739535)) (node (lf 12953428113) (lf 109956800512024) (lf 12953428113) (lf 12953428113)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 7453313342881852227592) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626131) (lf 3424633) (lf 8560199078488010473528) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1080949679992766492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 765688906493804556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 9003056050843736145988) (lf 121506840682637)) (node (lf 68723839311925) (lf 136351119769646) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927751) (lf 14497079356) (lf 7449927751) (lf 7449927751)) (node (lf 909407) (lf 8560054943508725055508) (lf 909407) (lf 909407)))) (node (node (node (lf 1677860873) (lf 3244331) (lf 118758396362790) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 864776894657298456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906183) (lf 1116998268757901376) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194343) (lf 7748263089678137262088) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 118759201669170) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 1135043453861691416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 7453367386077380771848) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 3506559) (lf 945863679390810172) (lf 12282159239)) (node (lf 4362543157) (lf 6863008545114027376684) (lf 4362543157) (lf 4362543157)) (node (lf 17248788697) (lf 860288695306485802) (lf 17248788697) (lf 17248788697)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 778255) (lf 14631329882) (lf 8707908148962381332554) (lf 778255)) (node (lf 516151) (lf 864790090139303988) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 118760409915460) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034801) (lf 7305739396888977145876) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90117) (lf 2105597) (lf 8560117993903508357140) (lf 90117)) (node (lf 1564833) (lf 963883583041880142) (lf 9003002015344788996178) (lf 1564833)) (node (lf 1564847) (lf 9298059832039456702516) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 1062957271447494724) (lf 8121098345) (lf 8121098345))) (node (node (lf 79174032212100) (lf 3359023) (lf 7453367402570055188518) (lf 79174032212100)) (node (lf 129205167038635) (lf 1116978477548142616) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 119860189937736) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 9002641686692668473352) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971768328) (lf 3359063) (lf 7305793456577180106802) (lf 1224996691971768328)) (node (lf 102816485367955) (lf 7379472334386467536924) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619751945) (lf 878301992559493136) (lf 1098986069003108412) (lf 18143619751945)) (node (lf 66524279119897) (lf 7084387488397454164012) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777825) (lf 909820588183773226) (lf 1777825) (lf 1777825)) (node (lf 16846315739) (lf 1044912086343712780) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3293443) (lf 8560172037099036901396) (lf 1204363)) (node (lf 1319069) (lf 85771570872336) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 102266795671606) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 118760812568650) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3359035) (lf 972875387455815722) (lf 11476770955)) (node (lf 11611234445) (lf 819754091852234776) (lf 11611234445) (lf 11611234445)) (node (lf 1053955576127045770) (lf 16643981396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974511) (lf 747672308961034248) (lf 1974511) (lf 1974511))) (node (node (lf 1812111379) (lf 3162467) (lf 972892980178993202) (lf 1812111379)) (node (lf 64325524332597) (lf 100066027552796) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108003719927611542) (lf 990868890211549196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130775) (lf 1098997065461956616) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 113262784528408) (lf 1062970465587003452) (lf 10537361547)) (node (lf 67624059232307) (lf 136350985551916) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 909824987639660594) (lf 1892547) (lf 1892547)) (node (lf 114852675792889672658419804) (lf 1044953870201847820) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 990910675210174484) (lf 13221601413)) (node (lf 3691372583) (lf 9297969740255699828752) (lf 3691372583) (lf 3691372583)) (node (lf 1026930679425286276) (lf 7379562422871689527354) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 120960775348316) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605188) (lf 3178821) (lf 7748515309948968140842) (lf 9887652997286160605188)) (node (lf 11745452175) (lf 1135007169977434136) (lf 11745452175) (lf 11745452175)) (node (lf 16174932113) (lf 14497079391) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 801715504489578504) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465171) (lf 3482023) (lf 1098979471933276216) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 882786897200971796) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 9002677717688710758412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569877) (lf 963877534184423468) (lf 8560235113882099269700) (lf 51131384569877)) (node (lf 35738222026797) (lf 9297978763947629002798) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 118760075100216) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606910172) (lf 8117315071340380995604) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 801731997163995174) (lf 13355835527)) (node (lf 7046750217) (lf 138548129792016) (lf 7046750217) (lf 7046750217)) (node (lf 8486466157489704943750) (lf 9150666026733141884986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598572) (lf 1099008064269221996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956875) (lf 3244363) (lf 1098997067743658026) (lf 9731956875)) (node (lf 131953073684624) (lf 14362001432) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970954113218) (lf 945830694914506760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 8707691939896383438856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966046916740) (lf 3219847) (lf 1044953873154637880) (lf 98966046916740)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716380) (lf 860285396503117862) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136904835801273) (lf 9002776796880513089548) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990879889489084556) (lf 1116999922857476160) (lf 8707809067571555745862) (lf 990879889489084556)) (node (lf 68723570810925) (lf 7084369478396991160372) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 129749620351036) (lf 16040927463) (lf 16040927463)) (node (lf 2105535) (lf 7231925398996240449556) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 90119) (lf 17249018049) (lf 891794094777925652) (lf 90119)) (node (lf 1237135) (lf 1080981571400237142) (lf 1098999269853921372) (lf 1237135)) (node (lf 11806208975238779568160) (lf 119858847760436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 945864779774967878) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109960827576454) (lf 3506479) (lf 8707745999584586399782) (lf 109960827576454)) (node (lf 1053944579064430763) (lf 864785690750451736) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15638012041) (lf 1080973869248577608) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 6789068426640514777096) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3359067) (lf 8560172053591711318066) (lf 1187983)) (node (lf 1089973376620331187) (lf 9297933718055750565916) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104422856248573974) (lf 105012756185100) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1117027414004498612) (lf 8117459179931387346952) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330428900450345598996) (lf 79170474631184) (lf 1044943972181000252) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 7379562415175108132908) (lf 8120639513) (lf 8120639513)) (node (lf 942181) (lf 118758665084970) (lf 942181) (lf 942181)) (node (lf 16846119099) (lf 7453367388276404027404) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 3260681) (lf 8117459186528457113620) (lf 872488965)) (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 864791189650931766) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3522875) (lf 7453313361573549899818) (lf 11476885643)) (node (lf 130303739125901) (lf 12080021528) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 138552827412566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974509) (lf 8707610875103090622472) (lf 1974509) (lf 1974509))) (node (node (lf 3422773267) (lf 3342691) (lf 1062968271261499442) (lf 3422773267)) (node (lf 101716973740181) (lf 7379535384781250838556) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885001) (lf 1062926485121916940) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 9003056017858387312648) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 878297595318222876) (lf 1099008059235991612) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 963864884029325356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1089999768121016514) (lf 1044940128856637490) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 114852565098911132447113276) (lf 9003001976861882023948) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3375385) (lf 8560280123490093989908) (lf 1105927)) (node (lf 56628003266567) (lf 102264245534736) (lf 56628003266567) (lf 56628003266567)) (node (lf 47834057990151) (lf 9298023806540972556346) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 129756868477023) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 8707746001783609655338) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 1135009369000722456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974417) (lf 666607518017028104) (lf 1974417) (lf 1974417)) (node (lf 16443662515) (lf 972875385174114312) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 3228021) (lf 8117450199120411656248) (lf 46732801187861)) (node (lf 135802102669491) (lf 10469670940) (lf 135802102669491) (lf 135802102669491)) (node (lf 990912328639266970) (lf 945860935041040404) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 136905775456473) (lf 7231871351402665394188) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280084) (lf 13087653934) (lf 1044953873959944260) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 105564793733166) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 1044940129259290680) (lf 2007269) (lf 2007269)) (node (lf 1056887) (lf 6567806583544469602324) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 162734700691464) (lf 8855401004873196158992) (lf 162734700691464) (lf 162734700691464)) (node (lf 57729259986953) (lf 113262583201856) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 6272523563778688778248) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3359055) (lf 9003074050948594499626) (lf 11745222795)) (node (lf 1466419) (lf 16912449560) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1044940126038065160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 909801896486076424) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910035) (lf 3441021) (lf 8707854095871248138296) (lf 1677910035)) (node (lf 66524279136309) (lf 6715425585324827770924) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 882796792805621798) (lf 139103053766813) (lf 139103053766813)) (node (lf 9187586568371679461560) (lf 972875385442549772) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270351) (lf 963880284506996808) (lf 1098997069622706246) (lf 270351)) (node (lf 95509714830349899919687724) (lf 9150404814656219037748) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040911047) (lf 134148203995196) (lf 16040911047) (lf 16040911047)) (node (lf 2023663) (lf 972875385979420692) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 990873288056471572) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 864770297587499024) (lf 8707908158857985982556) (lf 2214830105)) (node (lf 11806492703664705568800) (lf 7896134304032744914996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150666052579048063176) (lf 1044943978019749958) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812045835) (lf 3277107) (lf 9002956955159259398182) (lf 1812045835)) (node (lf 1417261) (lf 94563637493784) (lf 1417261) (lf 1417261)) (node (lf 58829174300683) (lf 13825114190) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 7453151213295266594824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3539291) (lf 7748524321546269409330) (lf 10805715085)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 882782499154460684) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 8707773004689676255240) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 107213926793240) (lf 118761349333052) (lf 1269787)) (node (lf 136902151184565) (lf 900814489111822380) (lf 136902151184565) (lf 136902151184565)) (node (lf 942147) (lf 1098971775352168490) (lf 942147) (lf 942147)) (node (lf 68727732084797) (lf 8560172032700990390284) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 8560199058696801173524) (lf 4630618117)) (node (lf 15369412781) (lf 95667175669776) (lf 15369412781) (lf 15369412781)) (node (lf 11953940565910847266882) (lf 7896107283534492270646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040943819) (lf 118761349439570) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3350935) (lf 882798990016872490) (lf 1155085)) (node (lf 15906218125) (lf 1135006070465789976) (lf 15906218125) (lf 15906218125)) (node (lf 13893197967) (lf 138554572243056) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 7231889363602151653384) (lf 2105585) (lf 2105585))) (node (node (lf 12013707411) (lf 3309933) (lf 9003056040948131495986) (lf 12013707411)) (node (lf 134702322573461) (lf 9297996768450533867548) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694859) (lf 747678908379611156) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 6567707499954620760076) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 10469269532) (lf 8117459212916736180292) (lf 1286173)) (node (lf 138001260109979) (lf 9150666019036560490540) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 1098983324385181746) (lf 7047258181) (lf 7047258181)) (node (lf 139105067180253) (lf 6272640663966070390804) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 127005338427527) (lf 109960827043856) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 12482936890) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 1044956066809110620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 3227975) (lf 8707755008982864412714) (lf 774704907278172292)) (node (lf 12953444497) (lf 1116998268757737496) (lf 12953444497) (lf 12953444497)) (node (lf 50033618214931) (lf 74771019038728) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 828737102253850632) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 972886383511781432) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 990896931314827284) (lf 1810525) (lf 1810525)) (node (lf 141303956283609) (lf 9002758782482003574796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506572230797) (lf 107214598209590) (lf 8707854102468317904964) (lf 121506572230797)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 107758515421244) (lf 7986815079) (lf 7986815079)) (node (lf 1007727) (lf 7453250299084138692628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1677795335) (lf 3457321) (lf 9002839861568947552294) (lf 1677795335)) (node (lf 90067113590792198824411146) (lf 774704900767711256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270279) (lf 131954281152576) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 7231754255613330292744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3162451) (lf 882803388063383602) (lf 1187857)) (node (lf 63225878437907) (lf 138546787287064) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 1098953083654234120) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676543674628493180980) (lf 1044909887320457224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 3383707) (lf 9003074058645175894072) (lf 5838921751)) (node (lf 3825655833) (lf 810742496564248620) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1062954526560845862) (lf 778327) (lf 778327)) (node (lf 8389615731) (lf 7231952416195958210572) (lf 8389615731) (lf 8389615731))) (node (node (lf 778267) (lf 13826023502) (lf 1044953874362597450) (lf 778267)) (node (lf 1564735) (lf 102266661453876) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 909834883244310596) (lf 15503777959) (lf 15503777959)) (node (lf 8658067577) (lf 9002812830075578630164) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 7305793440084505690132) (lf 1597573)) (node (lf 4362346521) (lf 6641530507245635469328) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 1135006070466052148) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465800) (lf 1098987173548294214) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885902347) (lf 3424567) (lf 8707908129171172032550) (lf 2885902347)) (node (lf 59927477723149) (lf 810743593928343576) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519691862294538) (lf 138552290541646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706664) (lf 8559955857719852957704) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187977) (lf 3293533) (lf 8707755013380910923826) (lf 1187977)) (node (lf 33538661834773) (lf 810733700471226396) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108004270019068102) (lf 945832893937762316) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798647) (lf 8560235080896750436360) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644179) (lf 109964249595928) (lf 127557845188668) (lf 3959644179)) (node (lf 136352328261814) (lf 113261241024556) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 68727329366109) (lf 8560181039900245147660) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1122437) (lf 3440913) (lf 8117513229723985657876) (lf 1122437)) (node (lf 15302230148) (lf 98965710602256) (lf 15302230148) (lf 15302230148)) (node (lf 11953940565910645915652) (lf 138550679928886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 1062964973599031378) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3473729) (lf 1062942977796046890) (lf 9887580933094851559428)) (node (lf 61026049777679) (lf 12214255640) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695945) (lf 1135024762163740756) (lf 1695945) (lf 1695945)) (node (lf 7852679251) (lf 8560054936911655288840) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3375473) (lf 118759604322360) (lf 12013756563)) (node (lf 16443154581) (lf 9150449837458353291292) (lf 16443154581) (lf 16443154581)) (node (lf 138003542139091) (lf 81368088805396) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 7748299120674179547148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477269) (lf 963877533110681628) (lf 8560199085085080240196) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 8855247898978539700270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906709733) (lf 882806688410271800) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527069) (lf 7231871355800711905300) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 7231889380094826070054) (lf 10134560903)) (node (lf 126456052375686) (lf 117657408552976) (lf 126456052375686) (lf 126456052375686)) (node (lf 8486466157489772093634) (lf 136351925076026) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 1062977068226936936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3375433) (lf 8707773023381373927466) (lf 5301723147)) (node (lf 16174817453) (lf 1080973869248479256) (lf 16174817453) (lf 16174817453)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 7748461248061741924360) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626117) (lf 3449251) (lf 972892980581646392) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 1062954525352886292) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641107641) (lf 7231889365801174908940) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506572181645) (lf 13087752250) (lf 9003074065242245660740) (lf 121506572181645)) (node (lf 35738221912093) (lf 927837186387722286) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927719) (lf 14496292924) (lf 7449927719) (lf 7449927719)) (node (lf 115457138689183988937637950) (lf 8707628896098669903892) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133852274697) (lf 3260715) (lf 1044926379994873894) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 900805692213133336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 1135012667535818816) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194319) (lf 972854494452875272) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 3342675) (lf 990889780730888242) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 6641602571436743295004) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 7748515291257270468616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 3539327) (lf 118760409694268) (lf 14429642887)) (node (lf 35737953542169) (lf 7084369473998944649260) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832836769) (lf 105014769451050) (lf 14832836769) (lf 14832836769)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 1044953874899468370) (lf 86441664369572614215221262)) (node (lf 516143) (lf 9150449850652492824628) (lf 516143) (lf 516143)) (node (lf 7584161895) (lf 990899676537126980) (lf 7584161895) (lf 7584161895)) (node (lf 8658034753) (lf 7453313349478921994260) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155653) (lf 17249050817) (lf 8707691946493453205524) (lf 155653)) (node (lf 1269911) (lf 1080977173353726030) (lf 8707908153360427843666) (lf 1269911)) (node (lf 1581121) (lf 113261777895476) (lf 1581121) (lf 1581121)) (node (lf 7584161865) (lf 1098986074036666436) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 3408175) (lf 7748515307749944885286) (lf 900799099506311300)) (node (lf 102816082649227) (lf 1134992876326060056) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107668906181) (lf 131954818023496) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 6124985639985762959368) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 3408215) (lf 7453367409167124955186) (lf 9731956877)) (node (lf 133603213615283) (lf 94568469331996) (lf 133603213615283) (lf 133603213615283)) (node (lf 47834326425623) (lf 801717705861644300) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 9002893888271801679880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31337759285257) (lf 900827137522073616) (lf 945864778902454332) (lf 31337759285257)) (node (lf 4362543129) (lf 7379535393577343860780) (lf 4362543129) (lf 4362543129)) (node (lf 140752254075040) (lf 909832139498405930) (lf 140752254075040) (lf 140752254075040)) (node (lf 16846315707) (lf 1062926485121630220) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8707745989688981749780) (lf 1597579)) (node (lf 12953329809) (lf 702640712344371216) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 9297996782744185028662) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3391803) (lf 8707664936990316838954) (lf 13624254603)) (node (lf 15906218155) (lf 837768490630152216) (lf 15906218155) (lf 15906218155)) (node (lf 1053962173196812426) (lf 16912449620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 7231871349203642138632) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 3195235) (lf 8707809056576439468082) (lf 3422724115)) (node (lf 64325255864341) (lf 7896026204447548293148) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384969) (lf 1044940126306500620) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 8560280116893024223240) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 117660831105048) (lf 1098999263142838332) (lf 12550643867)) (node (lf 32439015923739) (lf 138550008840236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 945860937054306354) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672658419772) (lf 1062968268711362572) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1044953870738718740) (lf 1220741)) (node (lf 6912598055) (lf 100065222246416) (lf 6912598055) (lf 6912598055)) (node (lf 125357547602052) (lf 105565599039546) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 127557845901416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293049483) (lf 3195205) (lf 972885283060613162) (lf 95118293049483)) (node (lf 16040452267) (lf 864793387331960856) (lf 16040452267) (lf 16040452267)) (node (lf 1974473) (lf 860264503768612872) (lf 1974473) (lf 1974473)) (node (lf 16577896691) (lf 7231925392399170682888) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 3506545) (lf 7305793459875714990136) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9150485866255372320796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 891794096455729172) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 6272640659568023879692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 8707809066472044118084) (lf 51131384569869)) (node (lf 35738222026781) (lf 7084387489496965791790) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 118759604609080) (lf 15906676933) (lf 15906676933)) (node (lf 1139548161054703836) (lf 8560036929110215540756) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 972875387187380262) (lf 11208417415)) (node (lf 7046897673) (lf 963849490866536464) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366828) (lf 1099008059235991647) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9731956871) (lf 3260747) (lf 9003001993354556440618) (lf 9731956871)) (node (lf 1080969475363537040) (lf 14630469656) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 981902380672499858) (lf 118760074706952) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306045013) (lf 9002839845076273135624) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 810733704834072708) (lf 3375485) (lf 1062968271664152632) (lf 810733704834072708)) (node (lf 35737953558581) (lf 9298275991627431346204) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287667228) (lf 860288695038050342) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 9445854497302812360920) (lf 801717703512834060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990878240020267148) (lf 13423370312) (lf 9002956972751445442630) (lf 990878240020267148)) (node (lf 68723570810909) (lf 100067638165556) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 129755190755388) (lf 16577798375) (lf 16577798375)) (node (lf 2056439) (lf 7305712375291212873748) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155655) (lf 2105585) (lf 909808493555843092) (lf 155655)) (node (lf 1564823) (lf 702640708586242064) (lf 1062977069904658536) (lf 1564823)) (node (lf 11806492703664705601592) (lf 131953475846196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803301) (lf 118760544919622) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109960827576452) (lf 3522863) (lf 9002893904764476096550) (lf 109960827576452)) (node (lf 1053937981860438154) (lf 900814488306286616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906121) (lf 1117002666804412488) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856946281) (lf 666607515668217864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3391835) (lf 8707746006181656166450) (lf 88520417976457)) (node (lf 1089971177462849682) (lf 6862972507520915324956) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441748167) (lf 76972189777932) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 8707754990291166740488) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428896601853558792) (lf 107212048072720) (lf 1062958370958917692) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 7748515293456293724172) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1098989372571549770) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3178813) (lf 972878685990748202) (lf 13624369291)) (node (lf 1417357) (lf 98961684070424) (lf 1417357) (lf 1417357)) (node (lf 12322920488879339913230) (lf 131956025983066) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 6567806576947399835656) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570453523) (lf 3178861) (lf 1098997068280528946) (lf 5570453523)) (node (lf 134702591025331) (lf 102265050841116) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354006221000) (lf 1098983321835044876) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577781943) (lf 9003074032256896827400) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 878300893853155356) (lf 7453376426261984362564) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1080958476085788716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1062947375842582578) (lf 1876069) (lf 1876069)) (node (lf 114852675792886373586534460) (lf 8707908114877520871436) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 8707854076080038838292) (lf 1006706695)) (node (lf 56628540137479) (lf 9297996761853464100880) (lf 56628540137479) (lf 56628540137479)) (node (lf 98531217821735768226848834) (lf 109963645616186) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590572) (lf 134154915053631) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 702640716170477700) (lf 3342661) (lf 9002893906963499352106) (lf 702640716170477700)) (node (lf 12953444525) (lf 900825483422728216) (lf 12953444525) (lf 12953444525)) (node (lf 131955221397648) (lf 860280996443275272) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 8560090965708674318344) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 3277173) (lf 8560172056890246201400) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 945837291984273428) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905775456441) (lf 972868788372684812) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 878307492667850806) (lf 1062968272469459012) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 9298023799943902789678) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876165) (lf 1062954527768805432) (lf 1876165) (lf 1876165)) (node (lf 1056879) (lf 6789167512429386874900) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1122313) (lf 3522847) (lf 7453313359374526644262) (lf 1122313)) (node (lf 1400875) (lf 9298122862643030704144) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 12885590080) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 6567671468958578475016) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3440975) (lf 828760191998033970) (lf 11745222791)) (node (lf 32439284441139) (lf 113255335444504) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 1044909887320743944) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389300) (lf 945830694041911304) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1677910023) (lf 3473789) (lf 9003002001051137835064) (lf 1677910023)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 118758396649510) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302006923448) (lf 8707664920497642422284) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 778273) (lf 981894683016511560) (lf 9003002008747719229510) (lf 778273)) (node (lf 95509714830349899919687708) (lf 9297978767246163886132) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16040911015) (lf 891820491177246788) (lf 16040911015) (lf 16040911015)) (node (lf 2023615) (lf 8117369114535909539860) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1044916484390223892) (lf 1106053)) (node (lf 2214830097) (lf 9663873040) (lf 9003056064037875679324) (lf 2214830097)) (node (lf 12953526433) (lf 8855364995867386429492) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 1044943972181205062) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3309875) (lf 1044953871946678310) (lf 2885787659)) (node (lf 33538124898317) (lf 963864884028997656) (lf 33538124898317) (lf 33538124898317)) (node (lf 12175328519692063694914) (lf 117661569302606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171752) (lf 7748299118475156291592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715085) (lf 3178845) (lf 972886383109128242) (lf 10805715085)) (node (lf 33538930286643) (lf 7084360458003596869660) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 891789698409218060) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 9002920909869565952008) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 107214061027352) (lf 1044950569250865212) (lf 1946378259)) (node (lf 105565532897460) (lf 8855337969871575646252) (lf 105565532897460) (lf 105565532897460)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732019261) (lf 8707745985290935238668) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 8707773011286746021908) (lf 4630683653)) (node (lf 15369412741) (lf 6715425569931664982032) (lf 15369412741) (lf 15369412741)) (node (lf 11953868501719538221060) (lf 113261912113206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943787) (lf 990907373118521426) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3375425) (lf 909820588183748650) (lf 15944059559947)) (node (lf 1433647) (lf 837769590141796376) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 138555109113976) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 7305676339897124077576) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 3342701) (lf 9003074055346641010738) (lf 14161191059)) (node (lf 12416622741) (lf 7379562406379015110684) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357961242) (lf 860280997248581652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 6789068428839538032652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944730714125) (lf 10469531676) (lf 8707755023276515573828) (lf 15944730714125)) (node (lf 138001260044443) (lf 9298276000423524368428) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 105015708975160) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719085) (lf 6567788569145960087572) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 9003074038853966594068) (lf 2617368583)) (node (lf 100067236438150) (lf 900799095949033488) (lf 100067236438150) (lf 100067236438150)) (node (lf 98531217821735768159698950) (lf 117660227125306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 1062970465587028060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774704907479523460) (lf 3260743) (lf 972888581595545642) (lf 774704907479523460)) (node (lf 16174817455) (lf 1135012667535654936) (lf 16174817455) (lf 16174817455)) (node (lf 63227757748243) (lf 105012487749640) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 8560181064089500958776) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 990873288258060308) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283577) (lf 6567806579146423091212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 9003002007648207601732) (lf 88521223348365)) (node (lf 35738221977645) (lf 11677630510) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274567) (lf 108864469516348) (lf 7047274567) (lf 7047274567)) (node (lf 1007711) (lf 972870987932844052) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133852209159) (lf 3522857) (lf 882796790993616934) (lf 40133852209159)) (node (lf 90068884532267570048622626) (lf 819740897712504856) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15638012103) (lf 136352327729216) (lf 15638012103) (lf 15638012103)) (node (lf 110620845065368920025317422) (lf 7305541231908302716936) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9346855575561) (lf 3195219) (lf 891810587452342322) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 1117024657037197336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 1098983321566609416) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187076642734132) (lf 1062924286098374664) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 3408255) (lf 891820483057057852) (lf 12282159251)) (node (lf 8120639543) (lf 7896017206044386557996) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 972878683977482252) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 1597524) (lf 1098997069891141706) (lf 188431)) (node (lf 532543) (lf 7379562419573154644020) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 945863686705791044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067569) (lf 828743699323617300) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 7748515297854340235284) (lf 1138823)) (node (lf 4362346513) (lf 6862891436130552741904) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 8855401024664405458996) (lf 565315) (lf 565315)) (node (lf 1117024664621449416) (lf 1098987168514957382) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5033517067) (lf 3473719) (lf 801734196187250730) (lf 5033517067)) (node (lf 1351139265865949226) (lf 11677319192) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 99740291233317385788735498) (lf 14362001492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 8707529810309797806088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319057) (lf 3342685) (lf 9002902918560800620594) (lf 1319057)) (node (lf 64325524299827) (lf 8855247889082935050268) (lf 64325524299827) (lf 64325524299827)) (node (lf 972895731106496662) (lf 118760074739724) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986667575) (lf 9002956938666584981512) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 286744) (lf 129756868476988) (lf 6107127827)) (node (lf 136352328261812) (lf 11543412780) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876163) (lf 882803389875388466) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 972888579582279692) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 8560235087493820203028) (lf 13221568645)) (node (lf 15302295684) (lf 7600869285471334072336) (lf 15302295684) (lf 15302295684)) (node (lf 125357748953282) (lf 1116992771199762486) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444023324234301610) (lf 1062964968028889170) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 3506497) (lf 1098971775351881770) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 100061195714584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893181585) (lf 1117024657037197396) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 8707628889501600137224) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3408241) (lf 990893079265771576) (lf 14161240211)) (node (lf 1098979476296319124) (lf 9298023790048298139676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439131) (lf 105013293056020) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515448) (lf 972858892767887372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537319477261) (lf 900827139401121836) (lf 8707773037675025088580) (lf 33537319477261)) (node (lf 1126004372998013082) (lf 9297969756748374245422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443580645) (lf 891817741928415288) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131228) (lf 7453232284685629177876) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 7453250308979743342630) (lf 11208302727)) (node (lf 1035927981531652230) (lf 119856431841296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 138550948364346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368016167084) (lf 1062977062656868447) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154239495) (lf 3424585) (lf 9002920928561263624234) (lf 3154239495)) (node (lf 16174653585) (lf 1117002666804314136) (lf 16174653585) (lf 16174653585)) (node (lf 102158438020455122562727954) (lf 891817738707189768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 972878683709046792) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 3506553) (lf 8117513249515194957880) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716436) (lf 1062930883168428052) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141303956185305) (lf 7453250294686092181516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 720662262378037388) (lf 12885426211) (lf 7748542346939895201862) (lf 720662262378037388)) (node (lf 68723839311917) (lf 1080959575597416494) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986798663) (lf 120952655151164) (lf 7986798663) (lf 7986798663)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4899086345) (lf 3309867) (lf 1062940778772791334) (lf 4899086345)) (node (lf 102816082665643) (lf 10469212184) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147913) (lf 113263120072776) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 8117197971152999383048) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224988445433233416) (lf 3375445) (lf 1044932977064640562) (lf 1224988445433233416)) (node (lf 102816619602099) (lf 6715389547731715719196) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045589) (lf 860278797688422412) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 972885280778911752) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 109964249595939) (lf 990899676335603772) (lf 14429905047)) (node (lf 66524816023605) (lf 7600878308063751618604) (lf 66524816023605) (lf 66524816023605)) (node (lf 2105565) (lf 882810541734133802) (lf 2105565) (lf 2105565)) (node (lf 16980599019) (lf 882782497342455820) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 16643981347) (lf 1062968273408983122) (lf 1319067)) (node (lf 1581247) (lf 109963242962996) (lf 1581247) (lf 1581247)) (node (lf 8121032807) (lf 1044942878508122180) (lf 8121032807) (lf 8121032807)) (node (lf 8657969217) (lf 7748461254658811691028) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 286725) (lf 17249018097) (lf 9002839851673342902292) (lf 286725)) (node (lf 1269903) (lf 117660831105108) (lf 9003056058540317540434) (lf 1269903)) (node (lf 35738222010401) (lf 12080283700) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032777) (lf 1098986069003329604) (lf 8121032777) (lf 8121032777))) (node (node (lf 900799099506311300) (lf 3440943) (lf 972885282792177702) (lf 900799099506311300)) (node (lf 129205167055019) (lf 810742494416699416) (lf 129205167055019) (lf 129205167055019)) (node (lf 15638143177) (lf 136352864600136) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 6272559592575707807752) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3424599) (lf 972885283597484082) (lf 9731956877)) (node (lf 133603213598867) (lf 774704903452196892) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003799) (lf 860288693293219852) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618513076) (lf 7748524298456525225992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84626873552489231146975240) (lf 13087408144) (lf 118760543928380) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 102266124582956) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 909820589593149482) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 1098955282677465100) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597587) (lf 3326211) (lf 9002893894868871446548) (lf 1597587)) (node (lf 1319057) (lf 8855139796094808195088) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 7379562420672666271798) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 1044946177043005514) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3440955) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 11611234445) (lf 864790088797028376) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 119861129461846) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 972868788104249352) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 3260771) (lf 9002956961756329164850) (lf 5570207763)) (node (lf 64325524299797) (lf 9297978754052024352796) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885015) (lf 1044912086343999500) (lf 16711885015) (lf 16711885015)) (node (lf 16577880279) (lf 9003001974662858768392) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 131954482479128) (lf 1062977062656868412) (lf 14698127515)) (node (lf 67623924949035) (lf 927836086876094508) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 118760075051058) (lf 1925315) (lf 1925315)) (node (lf 114852675792889672658288700) (lf 1098997065730392076) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 1062968269248233492) (lf 13221666949)) (node (lf 6912663591) (lf 7084387473004291375120) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 864793388674187322) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 127557845188703) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293082253) (lf 3227973) (lf 8117450191423830261802) (lf 95118293082253)) (node (lf 11745419407) (lf 900822184887795736) (lf 11745419407) (lf 11745419407)) (node (lf 1646737) (lf 630578720997998600) (lf 1646737) (lf 1646737)) (node (lf 16846332147) (lf 7305712368694143107080) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 3539313) (lf 7748515317645549535288) (lf 46731190542357)) (node (lf 101717107957927) (lf 9298059818845317169180) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 909832138022010900) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554777) (lf 6789149493632830849036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85835946946058649289785356) (lf 837765192699297838) (lf 9002956971651933814852) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 102266258800686) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941733) (lf 990896933730746424) (lf 1941733) (lf 1941733)) (node (lf 1153060609204256988) (lf 8707610881700160389140) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 9002812839971183280166) (lf 13355901063)) (node (lf 162734700691494) (lf 1116971880478834704) (lf 162734700691494) (lf 162734700691494)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3293515) (lf 8707908131370195288106) (lf 11745239183)) (node (lf 131954281660560) (lf 16107044888) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 118756383383560) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 882780298319200264) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966516703364) (lf 3391869) (lf 1098997068683182136) (lf 98966516703364)) (node (lf 3825655861) (lf 6641611587432091074604) (lf 3825655861) (lf 3825655861)) (node (lf 16980353243) (lf 105014501015590) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 7231925394598193938444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489035404) (lf 927851487487967304) (lf 1044953874094161990) (lf 990879889489035404)) (node (lf 68723570745373) (lf 819754093865517108) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 129749620613180) (lf 15638257863) (lf 15638257863)) (node (lf 2056431) (lf 7453286327881157722132) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155659) (lf 17248952513) (lf 945837291111677972) (lf 155659)) (node (lf 1564815) (lf 774698303697911824) (lf 1099005866923688040) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 136351522422836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899593) (lf 118760544133190) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3162419) (lf 972886382303821862) (lf 1138699)) (node (lf 1053944578930204810) (lf 11543085080) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262138234951729288) (lf 1135017065582329928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 70926084186217) (lf 7231790284410349322248) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940489) (lf 3440987) (lf 9002893911361545863218) (lf 9731940489)) (node (lf 1089973376486105234) (lf 95667980976156) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804250415315) (lf 882782497342480396) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982748852) (lf 9002902895471056437256) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10330428900450345598984) (lf 1080971122617221136) (lf 1098987168514752572) (lf 10330428900450345598984)) (node (lf 136901614297269) (lf 9150449846254446313516) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 1062942977796333610) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 972885281047347212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 9002902902068126203924) (lf 4630585349)) (node (lf 417827) (lf 774698306382430224) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 9298023804341949300790) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726091) (lf 1098989367538212938) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3277117) (lf 8560118005998136262698) (lf 13624500363)) (node (lf 1941677) (lf 1080962874132037656) (lf 1941677) (lf 1941677)) (node (lf 13893198023) (lf 138553095848026) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 6789167505832317108232) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 3244397) (lf 8707854092572713254962) (lf 10134659219)) (node (lf 12148170901) (lf 837755298235498524) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 1098955282677751820) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 6124985642184786214924) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 7748524331441874059332) (lf 14698373275)) (node (lf 102816351084699) (lf 1116987273641623596) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 1062954527366152242) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245805) (lf 9003056020057410568204) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 9003001981259928535060) (lf 1543577607)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 9298059835337991585850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314358828) (lf 134154915668084) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 774698310208405636) (lf 3162439) (lf 7453376411968333201450) (lf 774698310208405636)) (node (lf 11745468561) (lf 12885426200) (lf 11745468561) (lf 11745468561)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8707664918298619166728) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 3309941) (lf 8707746009480191049784) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 119857237147676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820175514) (lf 118760074805268) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 136905775325369) (lf 8560036924712169029644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 1098997069488488516) (lf 86322065875085)) (node (lf 33539064438813) (lf 109962840309806) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 1098983324787834936) (lf 1892455) (lf 1892455)) (node (lf 1056863) (lf 765693304540315668) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13745036271623) (lf 3375401) (lf 972878685722312742) (lf 13745036271623)) (node (lf 32438747504683) (lf 9298239956233342550032) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477237857281687560) (lf 117660629778496) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584210991) (lf 6789032397843495747592) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3490127) (lf 972878686527619122) (lf 13892968591)) (node (lf 63225878454323) (lf 131948912214040) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045651) (lf 1062954524547579912) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582258228) (lf 118756383096840) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3691192343) (lf 3539325) (lf 8707908139066776682552) (lf 3691192343)) (node (lf 35737953558553) (lf 98967589650476) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 990883183862710310) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445854496202495295672) (lf 9002812825677532119052) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 221207) (lf 1080973874818842696) (lf 8707908146763358076998) (lf 221207)) (node (lf 95509714816837451367415836) (lf 7084387492795500675124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959)) (node (lf 1958079) (lf 8560090972305744085012) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1062930883168141332) (lf 1138821)) (node (lf 4362346525) (lf 79170474541072) (lf 9003074078436385194076) (lf 4362346525)) (node (lf 17248559289) (lf 9298086853637220974644) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 1062958376529264710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033271307) (lf 3326259) (lf 1098997067475222566) (lf 5033271307)) (node (lf 59927477723179) (lf 1116987273641295896) (lf 59927477723179) (lf 59927477723179)) (node (lf 12175256455500754599946) (lf 119860592590926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 972858892499451912) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187981) (lf 3244381) (lf 8117459203021131530290) (lf 1187981)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 972892977360420872) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 107214597963800) (lf 1098993765584617532) (lf 3959660571)) (node (lf 1116998273120780468) (lf 9150485875051465343020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 97860763222066) (lf 1892581) (lf 1892581)) (node (lf 70926889558125) (lf 9002893890470824935436) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 12081004676) (lf 7084360451406527102992) (lf 12081004676) (lf 12081004676)) (node (lf 11953940559313576148996) (lf 12214501430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 1044950575089516626) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3408193) (lf 118758664798250) (lf 24740957921293)) (node (lf 25841409253391) (lf 864791188308672536) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 981897974504915022) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 7453250292487068925960) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 3211631) (lf 882806686598266936) (lf 12013723795)) (node (lf 16443187381) (lf 105563585773596) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 666609714691473420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 13087506460) (lf 9002902928456405270596) (lf 33537051025429)) (node (lf 855786745484361882) (lf 98967723868206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 101161445589048) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719069) (lf 6789149498030877360148) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 6789167522324991524902) (lf 4765048839)) (node (lf 126456052433063) (lf 9150485859658302554128) (lf 126456052433063) (lf 126456052433063)) (node (lf 118211393167559) (lf 119859250413626) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091565) (lf 1098999263142838335) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154255887) (lf 3293511) (lf 8117477213021594533930) (lf 3154255887)) (node (lf 16174669969) (lf 13422362648) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 74773166522376) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 7305739390291907379208) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 3408249) (lf 972888582535069752) (lf 83418980840616371656237060)) (node (lf 135801968320663) (lf 9298086840443081441308) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 1044940126843371540) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238745) (lf 6789167508031340363788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682645) (lf 1116999922186387510) (lf 8707908145663846449220) (lf 121506840682645)) (node (lf 35738221977629) (lf 131953073193006) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 111057050353724) (lf 7047274535) (lf 7047274535)) (node (lf 974959) (lf 8117333085738890510356) (lf 974959) (lf 974959)))) (node (node (node (lf 1140924421) (lf 3162411) (lf 891803990382575654) (lf 1140924421)) (node (lf 90068884478223274941366282) (lf 837755296490422296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 138551351017536) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 7453115184498247565320) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3227987) (lf 945853783786094642) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 1135039055815114776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158293) (lf 1098953083654496264) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1098953083654209544) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 3441023) (lf 909834881834975292) (lf 14429642899)) (node (lf 66524279136281) (lf 9297969755648862617644) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810649) (lf 860285396771553322) (lf 1810649) (lf 1810649)) (node (lf 8389615675) (lf 8117396131735627300876) (lf 8389615675) (lf 8389615675))) (node (node (lf 778263) (lf 14362894422) (lf 9003002010946742485066) (lf 778263)) (node (lf 516155) (lf 105565196386356) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841)) (node (lf 8658067521) (lf 7231952420594004721684) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 972885281584218132) (lf 1204359)) (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3506487) (lf 7231925411090868355114) (lf 9597722763)) (node (lf 1351139265865949196) (lf 95663149137944) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1053962173398212802) (lf 14630469716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 9002677715489687502856) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 3318163) (lf 8707773027779420438578) (lf 1204243)) (node (lf 64324987412501) (lf 6863008536317934354460) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270019068054) (lf 118756651819020) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130803) (lf 1044953869933412360) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 548888) (lf 134154915053628) (lf 6107389979)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 891817741525762098) (lf 1925351) (lf 1925351)) (node (lf 68727329235005) (lf 9002956940865608237068) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000375941) (lf 3490065) (lf 8707809040083765051412) (lf 10000375941)) (node (lf 125356406571140) (lf 810727103401459728) (lf 125356406571140) (lf 125356406571140)) (node (lf 109964384813188) (lf 9298122883533751631926) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941613) (lf 1098993770618060882) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605194) (lf 3522881) (lf 7305793452179133595690) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 981884780365135896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974479) (lf 9298276037806919712880) (lf 1974479) (lf 1974479)) (node (lf 7986896947) (lf 9002776794681489833992) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 3441009) (lf 1044936275599523896) (lf 14161436819)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 81370236289044) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872496543863466164280) (lf 8559955859918876213260) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 13087637548) (lf 972892981386952772) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 909832140437930040) (lf 15638241477) (lf 15638241477)) (node (lf 1153060609606975724) (lf 7748380189865518874644) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8707628905994274553894) (lf 13355786375)) (node (lf 3825524745) (lf 131951059927056) (lf 3825524745) (lf 3825524745)) (node (lf 8486430125394151096454) (lf 1135009369000935482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152620) (lf 1099005865245966440) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5301723143) (lf 3162443) (lf 1044953872215113770) (lf 5301723143)) (node (lf 105564794618000) (lf 13825064984) (lf 105564794618000) (lf 105564794618000)) (node (lf 120410953375891) (lf 909801897895477256) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 8117396129536604045320) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85771907383428) (lf 3539321) (lf 9002956965054864048184) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567303803656110108) (lf 1098983322371915796) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141303956185273) (lf 972870987395973132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117288054694580748428) (lf 12885450816) (lf 972892981521170502) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 9298276001523035996206) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 127550328660028) (lf 7986798631) (lf 7986798631)) (node (lf 2105591) (lf 6789203541226405904404) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4899151881) (lf 3326251) (lf 1098969576328626214) (lf 4899151881)) (node (lf 96218878664843) (lf 85767544340504) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270277) (lf 13422461000) (lf 14564270277) (lf 14564270277)) (node (lf 16040943823) (lf 8559919828922833928200) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 3424597) (lf 1062947375842558002) (lf 1224996691971784716)) (node (lf 100617462112403) (lf 6862963500321660567580) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 747674510333100044) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 8117450172732132589576) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870385950048390) (lf 107212047581200) (lf 1044942872669356092) (lf 963870385950048390)) (node (lf 3825639449) (lf 9150404810258172526636) (lf 3825639449) (lf 3825639449)) (node (lf 1810593) (lf 882798991828877354) (lf 1810593) (lf 1810593)) (node (lf 16980599003) (lf 891789696731414540) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 16644595832) (lf 1098997070428012626) (lf 1319063)) (node (lf 1564859) (lf 900818887158333492) (lf 1564859) (lf 1564859)) (node (lf 7584161893) (lf 1044942872669577284) (lf 7584161893) (lf 7584161893)) (node (lf 17249050873) (lf 972878684514353172) (lf 17249050873) (lf 17249050873)))))))
set_option maxRecDepth 524288 in
private def p36358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45942e691490c4611b42d684371186205446f8235011e1264253849b0a5e008c00e88f30bee172c3b591670b3a166c2cb8c87091e118c92f85ad021a3b74467859322ae10842e6914908da171c8b28623086e230c40a88df011e126c29780230b96459c2ce859b252508d60868edd0b9a452423688cf0b26455c21085ad0b8e459421b88c7103a24bc46188151246188c2fb85cb0ed6459c2ce859b0b2e370c131906f25124a54322860313fa321c65a92cb091e1af496480690e1243bc0148235100609641aa830f05924a3e3c087f08edf190c5d1476b8ede1f7c3b55289821a3b742e6914908da233c2c99157084216b42e39165086e231c40e892f0c46172c8b385fb252a19128b0c5c722ca172c94a9166919f00bc8b045938b2616742cc88cf083e454c25784a2919f233c8b0c5cd2291233e2e591670b26043476e846d22c2230c40a88cf0b3a166495751618b5a16742cc843909f213cc95684a48b27043476e85cb22ce16b42e6914908da4a2495388c7103a24bc0528f75015e42b495485cb22ce189494b443f8f361932086c10d0b2610fc8a445938b96459c94786bb22b6164c2c8810d011e008c2d6859d0b364a448b084f9254a10cc461881511be4a647ba80a5253e455a948c5cb22ce4a3c35d915b021a008c2ce859b257a455c05292910a723dd427580330a06172c8b386bb22b614e42c9858f0b5a16742cc849f094e12bc8a9846708721134969d25711854af608685cb22ce4a3c35d915b0b26164404780230b5a16742cd92a52512230c40a88df253f126c29784e8a52f16b494b52998b96459c94785930b22043495285c722ca00cc95e9298a52316742cd84f3253d4a3e953810d011e172c8b385ad0b9a452420e92a52512230c4638815103a248c947882f22ae02bc05290ad1eea08b43128033053202f42ca80f30baa4a4423b9152a51f188c08685cd22921074047801d0b96459c2d688df1246126425392d122a617542338595251e08b4856913b0f3a028c326829b1ee94b462ce859708ee117a92fc4e90a0617348a4841d0b36456c94184f309b604b409390ef24be3ffa947c41d011e008c2d6859d0b3624b44978815103a237c463849b086614bc279928e887f120c21f52cf8b2a4b36496896112454b2e21086230b294b2635d86bd22b604fc87752c78f3613f437952c58c46192295bc037256d4b0e0d98154a583189414c8648821b043495fc03b2577046c04152b98222020a086c10d00b6016400a8dc30b9a452401980351eea3ffc156810f0196073c0ea8210821b016c02c80150b32370c95c90ad25763dd4153828f021a08440d2810f0119043600a810d019d4aee2e691490b8e459402f915308ce175420f804b0b5a10dc4618815119e114425392bb257b0a6c89d52bb8b8e45942e591670b3a166494c86230946455a94cc5ad0b8e4a648b252b98b9a45242e391650c4a017c8a98467083e172c8b385ad22760a5c3ce92b4a56f044406752b5886e1934959c8c72563254c497529b8f3a1bca43bd29b10ed4a9623292a4a55f128c25384af22a617540298450a51700dc94552ada2c214e48ad48219042253437952ab8e5e05f41ae52a985324a9e2e39164a54b4a8400e801708da3b74951c11b010d4a862e09162a53f456c29c84e8a53b237c94dc96111854a4600e80170b82458c2e69149253611b4948529b8b8e459431285cd229210742e59167253310dc463881d125e4a5e32692958f3a44ea949c6bb251d4a460438edca51f13a48ad443f804a005c21f528d803a005c043528b82220212944c41d250e3ffc0118017086610dc27c803322c23dd40ed815ea50f16e401a84ff08754a1627b812702a94a0e397817d0a3d4a063d3810112ce25a441c48459272211293fc8df12c220b293ec7450ea21fc2220c043088149ee0e080c2a4f305c438a818f24ef1d0493ac85312422572939c48d011549c61fc816f0e2e0d143a0889912e625520b3c5c1047105860b3801902c1023605180ca8117023400a808aa4df121c309926d8e961d743f852678852499a935c34d0c9f019412d464b8c9e16243255269a4c20572933c63b015e128a932d019066e3fd291cc2ad2471498e3c483b8a4c304c409782108f8f1a1c25c47c58f8a1f743e348d7923e235a92fc32f061949462129250a47748ec43b525d8fb61a644b8925b92e624ea92cc96111bd495e40a88cea49304cc0b14007800e001418e9248a4ab10942e68444a4a7258443b525188fe10fa47cc82111f1493e2ea8450a49b04d40af524b8046057a924c3a10d7a0bea468c6a50c2d224e4108892903320644685247884a10fa922c335046d490e2e0823aa4831094221523f884a111291ec64d11be48ee4b0892ca4730abc7ca5237855e3e1291ac7f50d3148ce2df842509021102918c4250b921112473c6b10c2d209641288e6a45f224443cc95310f120f64a1883c8ccb05dc0bd80288cc319942cc8660a45b05e40ba80288e1f035c080470980d2096a208c3f508210dae099830c81f302dc07c43698e1e166c384436586ca0da41c1836b156d0da61b28c2d06d22b4a1b2c37d06ca0dec560522b8d960c32914c1ff040a078a913c1a3034e1292912c201040e078a911c4f909da457a910c46708da3c2290fc4d113ed48763f187dd034a0eea90dc03f02c9) (ReplayFast.packedGroup 6 0x24a64bb87da924f25c43ed4675926e19d22cac9270b29249649285949247248c2ca486d92561652435c9290b2907ee43581fa90d321a40fd486790da07ea431c86703f5209e43181fa8027209c00948239046004a40fc81f0025206e40d8012902f205c00948139026004a9c4c047247d0eb61fb83ac87530fdc1d443ab87ee0eaa29ac5710a6914262b985088a1715cc28544ad8aea12b224bc421092d126e210849a892b108424a44dd884613729a7c3ff269d110e212844288330ff420c4445884a1112992c3ff26494cd62159334a60f18a498352ad88524ab2949c42925254a1e20e9286a5a3017c96850ef87ee43ba952c4292549207620f881c88831094220526387fe498a922c0452489494602392508597100c165443d884a10f2250c4290941127e214849e86b710041ad435f88020d7a1b0c40106c1138e21584e2877f0ffc1df43b987fe0ee21dbc3ff076d13ae21584ea89cb10ac2724461884e11821acc40106b10d76200835c88c7109c231445f884e117a22dc42708b51176213845c894710a425144a588521292274c42b09d1489e2149226a6c3109c9b0533b8b8e4cea972c5cb25c94aae20092aaa467010c9195387808e48c29c2c12505f24b7c0aa484f92b6213a0e3c215016e03e40f881c6a7071c2412d85e9091d4b262f992c890cb21940fd5381806a10e29bfc15526fb4bec21c487192b621c2484c9211211226e4ad889aa6f709f41db5379834a07729bbc25504ae4dd600a859704794dce378937188724dbe465894ea12704945694fbf9f7e424a9b6c0a705194dae954886ea6d3211c4a753678be217a43b353658ca219542d5536380ba01a4247536180d217cc23140ed81da03ac0144439883a10e29afc01b0b3a08ea8dfc5a300420962613cc2709ee13cc80f4c27a07213fc8df4ab9984e0e1455c535d870a0db453a4c27959a0dcc61344e78856139a9add08709fe3f027dfd35b1f7e13fc842535b89ee13cc7dd535980764cb42cb823aa6af17a4921801504b54d5610b83c5032e072a8e0c4f723814d4e27f84f7238521864608860a6a3067c3bc84d10a694d3e3c083b8850f0a1c1dc4443807a110a9a6c5e90c314d2e33c86770b5525664ad8958a6930e2c1ba8387156d4d1e06381e4a68b3bcc73f81bf1d354d069a093450386071473353459d3206fc73e53438bd218529a0ce8d1ce2070477852f98b8e0abc11d4b3b8b9a4be2598d04f23aa13d49014ad3883a00d40a992fb0871139e36a84e695832b4c5604b0997122cec59883c316114cfe0d180c503b94cf640086570f7d424e7e4909309ea4232624d019232e13d48c144e7827e139a52bcadd00f2295a5c4cc49171e0f145c4533b80820acc11d53398b46008412d43bb87fe0eea99bc03b00ba020a616c625012a165413b892b10ff22cc43f4ad3870a0dcc616444580921112560cac106da2b4a99ac13509d14cce00d802101054cc601c815f265f007c0414285862200a414281ad07794cb602e825aa65717c42f687f0a65309f41dc42f9845e0be2624c3cf07b63122993c42b026a139a992c7810775316e63a8b53078a316a4fec80113f910664028418a64710ac2734ab995720db456653218b8e08ec32985aaa63f26841c289e0a63b00e4044531ba11a00cc7a9525b8bd2095a441d25b11054c6606b82be877b0ffc1de531787fe1e041de5315834a078a989c63b015e0a3a139c22d012a09ca988c6850d0216aa21ac41d08694c3e116809504f14c0e5298b3f016e2e425f5cbeb239611ac8d84bfb85324c0a5f5c46d08d2479a558c46d0b6610e21b2c36515622fec5f1838917d52fee1b7837717f52ac61b28ab115460dc4553415d808a0572986c7e50fba1db2985c03326094c261ff86c70d960ee2983c22d013a09e2982c5b708754c0e2db8625083a08b404a803304f221dc21d48cb923e232a980c5cd009208f2383c5cb0e0d211e48f88468d5f1abc35087f0a5ff010411b52fd883a070494388cf25f72334424c8b310914be6024823aa5ef3c6479384f31dfd4bd697a84fd09e23c7297acf1909ee3c9a979c59f0b421e32384c5f30e114bc60a581caa5df16ec2f480d4a5db1fa43f387e504a20d8410582caa5d70ff4408822908314ba633783fb01ae0af2973c7f7081d4b9619d92d6a5c70ab47be52e18b6a1e7432652df911e210a96ec0d50ffe1fc23a6c74d0ebe1fc296dc09d04ed223e4b0888ea5b30cd496bc04504794b562d586f70cb50d0e1fc8342902b00bc21b8081102a2312966c02f086d4b2e213806301de118a964c0690592096295ec5c1255f0a9c92f52ad814a1282954c973110521664b48858a2c31c5c8b052a7a4b623aa06ac77d0ef616aa068c0d1002e0352952c0a509454a8631b849f0f0616aa94fc3fd08314a660f880fea52f19bc34c52958cde090c15f5293814a1292948c5c125130ab492fc041047545861fc82430cde0afc0fa8344a1df1de40cf83a893fb19dc3f8492f87fe1e2c3f841e78daa04fc18641e583ca07f40f348df8b2a4b3432648cf863e13fc092815490530e141b98c28903b178402b8452902b258c414410d821a4a822c9c39f080a0faa11ac117019d04368b0810d1dba233c2c991570842171c8b285cd2292188c23685ad086e231c40e892f0c8a180c0868edd119e164c8ab84210b8e)) (q (ReplayFast.packedGroup 6 0x204c4218152a8d317dca34848ea95718c432d44ab81c212aa2a6c1af0f161532072c8090ed1038e07180e5005152a640494a2a7734ee420954a7832e1ddc1d454a58e5a0d82a51c2230b09528638e81730689527e1f3826f281152760b887150a114f761e993dca93748b401482ff06b952663368696a92f1f4c348549586ee05bca49c717068952064aa819707a61ddca4054918386071479e539b8c064e6aa47c6430f5952360be852292031c5439e413d8342077209cc13d0272084201ec483007923f628088fd1202242c42a853503de0622a45c3ff034a0842a44c1a50779521e03d9434a90b0cbca0c54838c620a32a40c8a307554f663bc93d8a8ff0694992547d8d961c2a978c56d04464c5230ec1990aae4bc230dc61b0b2e1872a05c66f01ae215c42e92a9107a2504a055299842a20fc42f9298a8f701ec0c7489f90a6227aa3cd467039551de01c8084a8eb04cc184547382fa1482450c8a10fb551c621584290a9551be0d281e0a8db218c0c7546b8fea085432180b725a94fee9fd88eca8d301b40805399a7320402a33c85f11514f760cb877727ba0732431c84f10c5219643281caa8cb01442eb92e690c321843d35463807e032aa30c1990a69517e423887ca8bb02f4a2dc83511990656411887c8287050c0ca54598fd21f0aa2bd3f1082551563c482830779514e8cf901109fe45eaa28d2fd010500f601e9246a89f213c45c8412a89b069c2b481e2a89716642d2870aa893172c11c5447846e08e400b94458b320a32a21c77d051d51062de870a8393051c0e4543f843201e4080543d88220734a1dc85f117950e634582e682db170430c416b82da05ac17c94379126207aa03c197280d068e0d081a30051501e1e99406a86b05bc0c75433834e078aa17c171285d50c6302807d272150be0c7942da7ea0402a15c1a5262d50a614a91a6a84f1f7c3f287c2a84b1934a11c8351269508609a8162a83f1c9c3f844ab8ce612aa367c6cf0fe1507633982bca837088498a5419808a08fa412c499104a21aaa0bc0330181505695492e8a8271dfc2b387c2a823181413553cd87be4f32a07c8dd08dd50363f582caa8174a5c4b48263020150260cb94078eee0eaaa02c6310515500e2e49240a8031fdc20887a927ff253445b53fd916614d29fdc9070a154fe603d8100a7ef010c92353e18ffa4f829fac84f10754fce9548836a7e34e8c0c753efa45a0d7a9f6c0e109594fae3c58550a7d3051c0c54195832a072a9dac66d27694f9e06c84ad08d61a629f2c03f01994f8e20893b901fd4f869de93dfa74e1a5a432c85910c94f763d4886190c225ba9edc19f0ef20eaa9ecc19f0a6d4f5e02e8258a7ab17a412c53d38b8a10f29e8d3b908214f3e0b8818ea79b1fdc20853cb8b8e08e29e4c1a70a9d4f1e33684aaa78b01f408053c38be611829e0c1af0f16153a9dfc14703951a6e0c4885512251a5634d87cd0d294ef610b93bb8ffa10429dcc83f11794ede01d823ca76b036425553b3907a04029d8c5bd0c314ebe4a08698a75b10cc9b786f4a757029406953a98cda112425653a7917e251a9d2c03b26514e8e42988bca7431124237539f89a214d29cec605273719b434c52cda59a04029ccc8eb106d4e5e08d808aa72b19cc15f539391d612b29c8c101259a1a629c7c8f911914e363ba8534a7170064991537b919621aa9a8c87f10d94d2602293298b8208f298cc17103154c1603c80b702054bf602c805b04214b9e411886aa5334a640e652db83f624aa96ac0ff0d2e4b364208946a58f007404152b58b724dca950c0d9020149ee01d8236a4e304fc36a830ea49f005400f8164985b08b461651618b864b52560c41d2569205620e881495630dd48b049fd806249ea4bdc37724e125e62da92c6887f16d421f40f9842a03e24bbc3ff26f525d62b89350850f100c1434973805e2ac24b8c77d13f925a61fd931892cf100c9944963a6922b024b0c3f525cd256e20e930492a710749664943806a4bf2490c62925b5247e20f924e922310a495048cf806a233a17ac22f05e9104e1fa8412857b0fec15e4275845a09d213cc22d04f109ee116827a84ef08b413b449d88421272460c21d0e1d113620f844c88a7107c229434587f20d1215fc3fb057d1266210849885f708bc17d42f7845e0bda207c3f5081d10361fa840c88170fd42054437883a10da219c41d086510ee20e843a89b7108c26d444f883e113a228c41f08a1115620f845489af108c26b44d98846136229bc5710a6d12ae2ba84aa90cf230443348bf918222fa455c8c11155228646088a0911b23044464875918221d242ac8c110a92106460884083f724840fd485f9242217a477c92111dd22ce4908910907f248441f48539242214a009c8b3002522c645988b0906b22cc41a48979166225a411c91f1045246e48f891a9067247c419494192862502444c943111121ce4a1887291ff256c47f490792b6241a46ec95b11b925364b48966921b25a448648a592d22292440c9691101249e4b98926904f25cc413490b92e6242a481c973120523ae4b988ea914725cc451489992e6226249cc9391299246649c8918915f24e4457491792a6245a471c95311c520be4a9882e8ceb258c33a492392c2248a409c961102523ce4b088f28fb725ec3ed493792ea1f6a495c9790fb5) (q (ReplayFast.packedGroup 6 0xa44189840107fa1af49a8839b0e664dcc27f84f909e634f46a98d4b09d214e46a38d35074236829a8c6d70679247e117841d07fe100c1488313066a4b946de8d791b9e36d435e83a11b4236fc25184a5094e247c46c9257112e230c17d8439025a13e46e08da58a72371a6d0c62926a24c1a6bbc02f29ea52c41788cdd083a0ffc201840104ae167c12a801d0522173c2d08597003e012ca879523154a367c6ca8d7725b254341168d371b6613fc21c88c324ae114422984a70a06128c6d08629013a248c40984d51b49548ea7882f1154a52c4a7a84010806548c12a82572a1e00742cf952704ca333aa93c3ff08060a4466e8265052633341568cc500660abc6778cd529ae549643b8436aa470bc4a58826519b153c6200840329e13376233846d19b9540e2e5833b047d0bc6200840305e253c6a8194f0aa43167c33154f18802100c12a8e13802a08ea178c2f1055e396a178caa51bfa53c46c694f51c2652c4675846900a600bc200840304aa095ca87801d0b3e173c6d582f11c4e128c253845124ae230c21b54f185420ffc2008403051653c41444aa5aa4237f42dc85b71cbe396ca868aa51b1a2cf61548b3caa1b1004201833726ed2a96a908dfd0b72397ca588dcb2a4654346d58aa51bc1548e6e58ceb07fe10041fe8331067636ac6f08d570742061455acac506da2ad2a90d4b107fe080c1048401080616bc2d985b11c02381466c825504ae4ddc972950f267600742cf83371a82366c68881dd052236e46e88185037e35f41d08a76954b0c54552551f8b3e196aa8ec12d1025546e2e187050b4a196aa8cc03909120212a8bc1711202545693a818a987b0db461e55138b861eec382509392721bc25f7c53909c52f8627f9092954b0ffc20083fd07422fbc5f0836f1549544600a801f02c50e5e20083fd072d542e46b950b0945543e1ff84010806095400f83110b42095aa86c3ff0802100c18583090b42007c12e54db87fe100470294db1b35542e253845085e7025405e42f18c4a107411783ff0802027421b88c31246204c17982f1184554261ff84032a0f18ec0578290aa0b2424495523f952e1004201923f2a07165c12b55018c4a248aa7fc40107fa258aa7ec629093153ee1898394a9f3167c251523fa47e2a5aa7bc57501c207ea40bc819102d36969918da4a47f1004201923f002a0952a7ac401080617cc034825ca9e71004201925aa9e3167c00e825ca9df0214a76c01d019953aea1d81caa9d312bc93354e78baa1132a72c5392525538e23f843ca9c31434a67c05f08c152ee04e86290935501604b80c098bf0f141ef8c5e890b121430d4d758d4e19826b9c5c90887120c2214d71890210f26b4c55b18ed359e2428d658b7e10f26b1c3ff0802358609f86d5062134c6317865a99fb1a9c1704b8f8006001413c922f05f52dfe29c856e965324ec34c488d911a1f6a434c88910d12a5ea028a969603172c11d4aff821e0b7a57ec3ff0806533a54bccfd1ac6359459494bb07fe080c104840107fa359c5c78a97067634c40ee81bf15fa2bfc5808371078e2c2437f8b0a952f2ca467e8d67171e358c6b28203041210041fe8a971a6207740df8afd06da2c0254bcd75165233f45c78d631aca1f8c3f6804516fe35c43b38737152d2dfe5949242952f2dfc54b4b8f85360a546b04b7f88020ff45c7836f16fd358e59494bb066e0ca419a8d671aea358c698940519fa35cc59d8d689ae706fc35e812529760c4c20e84ff119e210c422888f11920bec98583a11ac335cc59e8d60a80b2ca420183fd1897045c16f4b3d87fe100ca024b29a97608cc9448b2896670dc41b7815326d21bc2594cc4b1a6233f4a5d82310fd20ffc3f1820304124be41508d731ace07746b081bf165253846b28337065235d43df8d630f3a0e845994b299ace35cca5d87e907fe1f8c1fe8b290742358c1988d750f7e1e7459e54e186da359ca5d87e907fe1f8c2008b1f07420f1c6b18b2729bf0cc43df4c4ba97608c43f483ff0fc610041fe833b066a0cbc6ba8d651ac6359c97c82a11ae61efc6b0879d074230941b68c4aa9bb30bc1b98ad4a9b71b2c18554d9812a0302a6bc3a10c4a4c3aa6ac3a105f5486e0ed921aa99f028c14454c388d61754a60c05308a552fe2869326a97b1b0c09684daa97752fc1ff8401296a358ca5d85cb297a08e45f082a11ace0e846b054bba96a358c9808d6929aa52fc20083fd1aea530469894cf006a13fca618be30d7a0be444a888f108e25240a986f1071252eaa61d4b5063e358aa60cd7507fe10041fe9475008a530c6b1823d063217046b28397a9820e5aa6ac5ad260208e46b485b7055e35caa5fc40107fa0e54a5f54d38d7a1bc2a68c11b05bd533e1ff8401023e04941848d62a98f1ac417054bfa97e0ff4a638d64a99b0db45fc54cb88060ff408d86b105cd53263649334a98f0db41b98aa6a98b10041fe8394a98735d420083fd008a08f42e08d712982303c1cb87371ac953063f184010fda0ff41ca8766a97f52d46b1840107fa52f46ba8319297552f6a5a8d6308020ff49728d31062e52ee1ca8d64a97300eca5bc5cb047952d61ff840106160c242cd94b3803208f2a58c4010806017412a54af87ee1ddc49353e3843a4f8a5f8cb1718060f4c5f846cf8da61b3a3d4c7770f511ce638a8738a95b) (ReplayFast.packedGroup 6 0xe2c93c55878b320a3aac2c821119154862cb9520ab0717149c44de9853237a2a93d52711995606365830e81bf11c492040db81b6037c409557f82a655f69b486f2a83b0384a0e5503808a540aabdc2ad248955e63fe866d043a55de9d78412aaeb1ff420653afa75e22eaab9d3ff0f4d55c64658436aadf04cc0ae54198b8e0abca0c556d826a1392a78c6bd024a10e446188cd1192223c42494f0aad7171c1578238aad3171c9db556780764be2ab2c62f093d558e02f845caac3200c2b694a2aabf1c540b887fb0712104c45c884f120e25640c7850b08d61d02aaec78b035e0ef2562c3df07a62b1272cc5b71cb1556e360877705f54f0e03493c2aab3201c3b6528f90024a3a96fd2df05f5555e09c9322aaab0e7c14755538ec618626e3c0971b8d554617d922f2a65553e2c884dcaa9b179c22f554b864e06fc94255498efe1522aa3c6310cbd5516355865eaa8718bc25155418c76129205cc06f017154fe2539538aa7b025c05e553b91420d12a9cc0970c461262a9bc5d508d6014c2285535864e2e0c0df894f108e4a12a99c62505324c3aa98c34704b554be3c087beaa5b130422f552b8aee485aa94c3470619549e4248152aa471f943ef950f8e061efaa46c72f291954362cc8597095e117ca85c01d094548f604b8623247a1262a7ac281035a0edaa3ec33328f953ce29c9334a9e324e4a77c2fb119e536e1e986f2a9ab008c0674cc5a9963312a1ec217287938fe08b80d09c77256442d4e37a9ee24aa6e7c6230c99370600782fa9b6b121c30c4da58eb61c2a6a5c75b06d1348645f895e84930bc411587e90fc6100420186d70f3a1efc5de88df04922fb268cc939126133e617d889710d922b644788ac963f090c58f4c47917e104a611c7fb08250156115809900aa004a5e6c5a50e092f0e1ff840107fa308461283df163d2e065918c29078a308a599c48901152c261e98c46954b204c4214271a96a2c2467e94db1ac60c4c1948aa504e236e469c8dc11b6a2e0c4a788cb250d09c6552832906262c245c48cfd29b6358c178822b04e234446fa8d411ba22bf421186bb170635f44a486251246175c9488dfc84e30c4c178822b083a09c46a58cf91a7a1aec2798afd0f3a34d437986251292248c94885d71aad09c620e87e30c7e1fa43df831308021fb401a84ff15fe346435d812717862bf494887671b1a378414b879d17060ab45998949176a09c41b88b80978700d46858b83129e211c94281c31a4215dc68e4b338802100c1fe8bcd16662f0a68cce372522346257fc26105e12a961948313171233f4a6d8d6308060ff4a6a8d5f1a5a38fc6e78aa509ea4a441568e5f1b4a2bfc67a4da5830a53c2584cb89161234b499d8e6297130ffc20094ee961333f4a6d8d6307fe1f8c3f683fd0dae36945848d5b1a5238ec01a84ff024e1aeca3a8dcd064a379494882ad0ece2e2472d4b0999fa4cec5848d0728eb0ca4a5a4cfd87fe100419794749613080c1048d0b03ba0abc1b186d707fe1f8c3f683fd19fa34943b38737161133f620183fd19f953c62368ad297131cdc5c486f126d205526d2cda51a21536ea6d85b10b7237f49488d10a9b70ffc20094d50b66536ca77c6cb06620c2aa6dcd2d2522397aa6ac2eb29b60cc470254b18c4a19229b9c01d019d4d462d0859b0c314a4e01b94eea47f006401180cc9cb310ec9598648954b047c5524e2d8c4a19341e99306970713dc35d929a84e30bc411583ff08020ff45bd8b83049209c44914e2785ba185a70dc4f30de137c602f808495fb0a8c57e4ded822e03326f4c625087d371e298849a9b7f18943118d8d2a12389a5c7c3a1171d36f62e692889b4b4cec7004da199b211ac6f64d77a9ae21f441994d89aa706fca6c4a97874235f2178ca9729e60bc26a3c6c90b550a462d28290999f1d5c3094aa5824e0ffc2008d6306221b2c71f491f812a025c6be95091be10bc691f8a972a4653c41788aa5296253d4200840304aa095c9bb950f0096007400f85970b3e16842e7891f19b233446678cdd25b254346648cf5006a351a48fc3ff0806100412b859f04aa007414893770626173c2cb804b2a1e548ca78829305e22a94a7a891f1bda36e46cd8d7d083e11ac96c950d045e35047028dd1024a1af41d08da105f637c4a858894923f0ffc201840104ae167c12a801d0522173c2d0801f0096543c9bb952329e20a4c1788aa5296253d466e802f1aee247c6a38d530b221b0c6f48dbd1af234e46e08db50742371c46c925710fe230c98793070872341c6df84fb1b4a4a4a6f4c3ff0806100412b859f04aa007414885cf0b42007c02594f52a1a357c70d8d911bd238fc1d08dc711b2495c43f88c3261e4c1c21c8d2d1c5a13ec94985391cb1371e22985032645354e117841d07fe100c20082570b3e095400e829126ee0c4c2e7804b29ea354c21c88c324ae223c4918dc72a1a357c6c88de9024a53526e3c3ff08060a446de8d7908a218a425384a31b7d354e117841d07fe100c20082570b3e095400e82910b9e168400f804b29ea354c6de8d791a7213ec27a8dc71b824c8c27485390a0636fc229862910d7235c4354d53845e10741ff84030802095c2cf8255003a0a442e785a1003e54346af8d911bd213ec27a83a11cb238fc6d084e90a7238b26a3c293123e08bc20e83ff0806)))) (q (q (ReplayFast.packedGroup 6 0xddc4e656a987ae1872b53c24329415a9647788bcad47178c30b56a184863aa2b4fc199104d5a76262852cad3715b43e156998b42169434441ef842607bc2074961828e086c1ef855b12c207be45c88bd109e217c0f7566582de1c5cb32569786f6303a456c8ad07dd5a562158427291a270ab49c35d06b605e412c56918a4e51cab47c5a70d115986b30818aad1b18ac32e41ef83de062ab45c7e70fc21efab44d4af0eee0f4c4b287a6ad0f178c30a56858ab651e6a5383d3032e51e2b41d1670aee45b2b40c5e30c251a0e315865e8cff1a0c33f567f8fe61b8439e5029a03e40a42348e96acfb0cdc3df567b878e0eaab3cc03f02bd59de21584270a3559d621586d50b5559ce0e980d295f70c041ae4a87a5060e52539c90312aa1d020c8c1490c061fe437381908e872bec5438a93029629ca39fc7430f961cfab38c3c70eee1b843d3566f84863efab2bc5212cae146a647cc91191e1b9c601566d996a1b9c60853fb81c205cc9fd566b8dc21b8c55656698dd2303a9fdc4490e3a4fea844d0912111590e3709642accf15dc3b2456b8ad64f22b32d5150e7903ee07d93f5290d598e41f88a8ac2f008c00f80f098330bf49554b5982fa0d82284c1730a112c7660c8b59163930660a2814718312d660a48b5895f7598cb0b8afaacc705140a38b72acc3214c4ae80c291430fe438e88a12941597e0a28a82a7f74fec256565d89a21422b2dc16f06ee49d406156598a4a51ca348c7f90d21595e0bb84e8acab407c8148467208957960b795e48a93153c2a481ab2645594e38a850aac7358e442556518ace153a910c1f509592fae5f59220ac9f1c5c1bb874090c7218c0c5564d8276084293ad275031d592e3d0879d22d959263c88926ac8f178422a5645835e06a42745643831e49d439e564182fa0d7ab1fc5270ed958f600f8084ac771b843a151ef9e52475c23491eeac7322641a25637842e0f7c4b05635921a22dab19c13909d147a679091cd08d247a2b18c7630c35543e0a2818683d31f9c3f0950e83231d0c4ae8853031b06440f4818c83df07bc0e5514fa2de3b8c236914eac5f49c41b0562d9942190c652562b8c863222b14c1af077d589e0348258a4ef1c5c93b9486a4433c7c9108efc9e1f3c3c79584671e09589681195d720a5503e38b816f25b523b6a0788ecac471c74b10c4490a15587e9298920ac3b11ac23691b497632dcc5d886e3175d586e01180caac33098c7e3561782922c1a061c7170e8102fe0618003017d58569bd928688fb11f402f954cac27122c0455611834a0eeab07d4090e811a4634887412c1b256449f560b92821a42b04c0a3019d581e5d28b87078e2e32552caa502a9581637486e71769580e09b830cac03087c0ee55ff89624a92afec03509fe1af495a55fb80be117aafcc6bd024a0beaafbc329077557d609295c2abe7007414655ad884656b26bbc29b1aed4c1610a9304985b0a646164ac18b6e2b02489c4f1122556ae04a95aa8dd716d437555b9806a56e25c1c327170554d62da9534a91f1fd4a4754878432521aaf8c5b7086557062d995c0a51f0ffc947554b8062552aa7bc0330875373e2db8dcea9af0feca7b4da1852e535a66eccdd1b414a561fd9294abd70a64af54397866a0e5aaf7c3db2779529e1e994a6a79b085c9e6544d84465132143c789050d4c2e20e930a92e710744b94921845a2482af6c03b2485565e2d99596abd702543128276abd314e425240b98842025c05c8812a8e71cbca39448d8b7a1d5c246934cabcf178c2f287f0abcb1c5c1a155e384fa5572af0c023003204540ec80ccabbf168c2ce8612abbb019c22e55db8bd6117aaecc0630421575e27c84ff20954246236846921210e5e97292d90b820e5aaeac6cf061d574e10d818a96b7109c2f980d4934b26942d54b15842e087410d8a0c91ef245c47b4a83950605245ad4ad1962a574c5fc814515a1574e0a58147154d2c5653c8b1502922ce29f3c66d01b222f445d883f11de25049f381008cff19fc2d555d18c861fd434b55cf81b219b425655cd845220442c255cb81460a3aae4c7e10fce1ef2ae3c7ff0ec95716110929eab871af417c55c188ce4e02155c2ab019d56fe97d8154ab7b172c19b8238aa9f240c4aa54cd8b9656f26e3c5cb25112f9ea668be68a6314c4aa78dc69b4b172c19b8da492270c9c48954e38b9a538a222c5cd088956f619b823cab77046c99b55b989ea10eaaaac88f045e248c17d861f2aa956de19b94b8ab6b017401b92b8ab670d1c186801f2a61244e0e1879f1225563e01d958ea92b00d421c88c3111e049417c949515a556c6051828caa0308b42d79500ab5f04cc197830f0b3608f2ad6c12d0d8633e2ad5c2952b53071406046eb8f361baaad3c41d09f237a4959930aab4b172c96c55a3919a20d417955a1825a0beaa6dc3cb29b5567e21d945b0181567608d959b80724cbc0b155998bf6248aacbc46d12a549560229254ab2b0a4c59d5593808a4be2ac8d45b086d037e2e6804901bd134e24493968897134c2258812ab1f017404443338d9604cc199830eab1b0a84a81558ba9b2516c4ad540992b224a2489c6bb2afa4a12455c0f30105015635e88490b72107418f88cf024a1bcc37882130332556c17d82f90ab214d41e9816f121e244c44d88ab10ce525402a9408ab13) (ReplayFast.packedGroup 6 0x1a62bbcc64b284602fabbbc6f72b8d1546391852089c313842a857758b72233c35e957caee719bc06b9430aee3116cb6a976f8bde1fc2bb6d5e70c255ba68e796e91e45481e27684f9240d5dae10e93baad631804b5893dea81b50341b0576980c61172bb3c66f27bd583610e84108e731804337960d0e715c1633782bf11064f7e3fc9704895719cc25593df057d5d962aa84d1240522362ba83fb0ce6223415f57618cda1fe43008699127e2514483976081ff4ee407f5763a3a213c48e1576191de48825e6c5c3179a1972bafc5a10c25537ea6f91d8aebb19b49dd53d1a7a2040abadc9bd00515d662cb859f0cb95d5e97582e8ac1b583434c5275870e49d2071c201040e031cb0096df02b6038a023c047248d127e31b849e92f7181c4bd562f82fa51cc94196272c5d5d5637f87c4aea7183430480d4a7bf23bc44541578ffa4f7c206415182ae00140a857518b76167c316874d0c295d3e1529546999f178c667574d8c0a1a525c1c5b5170554d60189534ae47076cb9156f784325bdab62c3312d8955be197956eaca31dfcb2856cd8d3a5b3257dc72915f557961bb95e4a7db19cc9f649cd8f0a27322b5c77f0ad559063979640ac4f17ccb1355ff8c6657fa124c5b5049102e601580b88897107c2254cf9845e33e26dac7631b6938b614b8e2c82d705bc0b5574b870a2e32aedc4b52bb55c7e34e971e95e30e141c38af0ae935d2cba48c74ae970e1c1c58aceab47568c21b5749870a2ba2ba3c03b13ad5d161348871117131666398c59078a2d42ba0c633093d5c365c6970d160959d6b3a9282ae7f178c344571190e62142b79c43b2d97157448bc917118d17b608d85ecad1f13dc7c6567d98da0f6c5a554dfa40e13d482953718b7200d427f93710de9275e2e3823a8bdb1a8c4eb96f30982131c16796992d965a8cb3e97112d1e17b416c82af29bd5bce3f387e12e7e5d122f6c5ed2de65d02ba2c5770f855d063f387e10f7e0b3cba054df8fd6537c1ad89632e315d06b93974300ca5d02b3ed73f2cf95d0e2f68256ae831fac198835c8d271a4c4cc573f855e275ab9ec1bf1aed1a5e34b8998988f1ff410d8c47128d5cb617e934e93af5cb4b3e972926be275ab9dc5e32e73170430b4e699cfe098473441ef828e07ba4ebc9d705c13aaeb9c8f2904c23aaab9cc26504be426ab9bc5c12d0d537e3f387e129bd59f63f387e12cf95cd6769906904c644fab99c5eb096a1a229d3c5c70cbd1a4e9d38692a7771a5c9dd4f739cde11b47b9573180fe063ab97ce7508ce39fa8f8c46d08d247c265ec6070c0a32f257ac6070c0a2bd2aafc21b2abd1a5e9d38696a9fb0274a7e572d8b8e1a0ab95c4f909da3c72b94c2250831015e02b92e69ffb3fdc80384f31ff95c9e2f68258a56b00bc95a515fae4e13fc27a915eae4f454427b91469d931aec35e8ec8ae4b5c947478e9509e63a7ab92d72509fe13d478e57259e0a13dc77d5723807e4932b90c6bb0de549d63019274ae3f178cb8ec5bb0c2d07a63f387e10f7e07a437d934aa87b0f14a1e571b98ca0e1456b5719a0de458c1318edcae2f1bfcae357158c0e181465857138b5e16dc8e557118fc21faca3356ef806a13fc95a54258daa5bba9d7c62505320254a1280bc96572cac59a8b8b079e310a5c2c7fd275e4ef2595cb2b07b60f145c24b2b96060f0c595543d832e50f2b87c14715c959960a3821306ee5992b86c3c507b62e1a93ac7fb24ea104ab85c3cf18895c2609c84e4ae0f09bca0e57058c021a624d4c37113515c0e81d84f3204126663fe841286e30dc41c489988d2f1ff434b4f9b88d23e6a0e4c21303911a4e3fe8692ae031bfc3b354678dfe1da2877c7fd0d264e9c9dd49d78fce1f843df81e90df64c424d4c9d7135118761e590ef28ce1872528ca4714a15bfe3f085852dfb159cb7cc6330962127a93acd210e7d28de52883e5146d24060b8927512014efe2ad93be948f5be450f83d3148d22760ff85849113222444e56fb8aee3a62b7cc3c707be2872a95d52b24215bde10d8213143d5bd6315865aade718acb78c6590b555b3e3f396cf0cae07a49a556ef827e13a2b5cc2fd2d720eeab23c0572c8d5bb601b808481f701ec07d56ebadd60f641ef8a1aadd728a41eb8a42add311a48f556e78c46237aa76c01529d95b9604a862525cd5b8e1e68b2aadc307fc1af55a18d7a5682b6fc15903b90dc64cc8371132d278e8a9916308ce45224ebc9e306de275ab4dc7e70fc25a6a140c28101615b762248c6eadb70f1c59656d9878e2caab2fc5eb08c52a0eb2f8a8294e729cca4e56d7a33645ec2368eeead0316f4b4056d58bd6116ab69c2270b095b2e2cb96caada30c6c87850eda2863fd418f90ecacbf597c0a58af0986705c40b78c32ad9f1bec99e508f8bae423ab66c5bb2d015b2e2cc8688a6134c243834c618332065c630568f8b465a3ab64c3d707b22d8ab63d1d5242a119c8f656c58d961c1ab61c0a1013e0842b60c015002e03c2910c7150892488428556bf81560842b44c7152d115af617590eead770bf499296b9840a0d72b5bc633254959d60be967506c15ad62368e7aad67005c146569fad3e212ab58d60d0e7d5abe31a828aad5b0f6c0a3855703dd545638a81712a2a1d028d1d19d0aee468ab55c64318215846020808c939b0c14b0849999332)) (q (ReplayFast.packedGroup 6 0x22e445d895912825dec3a0486787f205bc433539981b24e64ae757ab9016089494f56bf9016603ab4bc5970b421c32af9c25704aa167caf9566d90165712b19d1ab053242f2a68c80b3009531e07794adaf5a58caa3ac93f28b721c4135544f8512029cb5f53f38486035c337896927e604028f5c38d2c810bde35e83a105ed46c61c8915f8e4a1db27fec53b09c538168af8ffc92f7090c4bd4e018b3e169418796929bfb0dfc1c58c0e9beb5eacb34966c9ba3278401449a1934200a21bec37d2d2e2ba21bec37d07122aaa6dcc4d12939366e0c68d7d8436513a65ac7f70ff632d217cc12d05f1350631784a48e7b086c39e4d119a222e941e38b869a230f741e18c5c99b3516c05f4cc18b6e16cc2dc92189897167c2cc8614978b47ac8d84bbf8b46167430a4a97971a2e8c1c48a8e923f167c2cc861288134a0c3844397a8e6589cb2043158806203433e87f085eb1c941ae42b983460772139c91f1b3609cc66082f107fe0fcc200840307fa0e5c6dc8341162634445df82af05422a5c6e88e011afa308418a8da1080e102415c82b710f6224c17a82f7025604a436086bf25b52efe1cb8df51b712c4e1568c4a872f247c6cd840307fa0e5c6a08125298a0c4c19b8e050d7a2c4c16f8117123e366c1cb8d41024a531418983371c0a1af45898dd104e61fa43f18203041234440ee81bf163e0e846be8b3d1c021efc3ce829b17492c7e17883ff08022c7a589c91f1b360abc15082ad152e38046be95511a21271e18d81bf1625247e5e294751b7109ce5df827328ea366a139c40307fa09cc66c94d1177e37441cb8d4107fe080c1048403055a2a5cc138d1084e72efc1cb8d41024a0bc411583ff08060ff4028802d295a271c1318dfd2522344448f882310fa531c14982a104e635f2a56c2f108060ff454b82e10d62098c6fe4bbf9b722efc5e28d9b152e37d6178825f04c23364af68dfc952f0a8454b8dd0978b0bc41ff84011ac209c45c48cfd1bea247c7028d410846049c27b8031064a2f1466c95671c0260ac6e84bc5845601440c294ac977f36e41ff840108060ff45df836d178960b601881bf018160ae1ff84011ac22e2467e8df51c0a54d46a0582987a63112c13c1dd037e2c329d8c757276147f682391cd09ea47f29fdc67327f56096312864cb04701149215821845a0254409581f8092491a02bc22b00ad6076a2e8952b037046c17151eba3d613cc8ef5819824e13dc26ec6bb09b9449e8938ff309e63fa2893c4ff09ea449ac0bc22103c1525ea4b87a4b02b069c111856903c1604e2aa8974a8c3155ca3058118e46146a486c90d1209603e1c9929ead3f5a7c0c5580d88061a143f8580b843e031c0f158098bce116abeac0372fa9601e6ee8dd309f634fac02c3912b89600e1b192eab0030e3497557ff835e1e2c1dd57fd92de22fc208486187be2182bfdcd210e754efe49694b090c3156c43093be8b93172421e57f98b7a1c12a1dd7ed1c8549de1bb9276881f50ec2074039807249329f5c1af27d51e1e3c187870b554e3e2dc938eafef15d42b88cb6a497005c92557f58a1a14e4af485a509c55fce02080caafe313e472157ef9232157abf6c4fd1aa15fae01997cd253a10daa42d4851a915f6e68d97db1a2a331c2d08d1f29c311eca7057e9865e4922bf3c5750ae20274314849cafcb167c32f419baf9e066cbe957e38e461d92bf0d25729ce383abefc01f02bd5f7628684e2af9b15d42b897ccafb7346c67d8d15297e347abecc4f92fa715c4be9538f89e610e49c784d78ae215cc35d84d6afaf00ec04448f78ae215cc35d84ef2fae23dc26b57d78ae21e6c277855cafab029401457d18ae215cc27986bb2fa2256abe9c79b0ab95f469c784d6af9f15d42b886230929539e2ba857329cd5f3604b8496af9700d427a8435271e1362be4c1c10abd13662b88573024e1362be3c4970337496448a409ba4a6026c13c819b10250be636182f8a9070aa4a4157c58c46126a11fc0490b9a08fabe1c79d0b6a191a255c0e109555f069db859727ad5efe01d805d010d5ef612180c304ce21d44af57b78dee1bf433f558988021c943f85541843201e4ac4460d815e5502034c0692f6d182630686090b555eee3918766a9ab0064a6a57b9a17e43242358eb294732aa403c8a38af6f17cc22f57b580fe01f450857b38d9e0c2a647cc8f2cd22ffc3718c8caf6301e453d57af80f22b1ab34c6e12cd15eb636886cd0fe15eae6528c070dc6328abd4c5e904b50bb6176861caf4f084c10a8a14af4b2b5c03c8a52af471b1c36287f0af43172c38643bf8f020efa3d1c7750aaa1e8abcfc21d07ba10429e2c21d27895e760ac815b01d94e5607093949b87370c108579b8ce6090c4b457998fae1d02bcbc5bb0c255e5642c88b708155e4e390871f0b555e4620981f51172213ca3d578f843a0dbca279486ade3194cb78578d90160e4cae25365900e4d9438f86f70ecd4ee610e93b8af17456c8b384f322915e2638a8740af0f1c94293817d2c82147c1b0838f24e15e16a9e927f2a715e0e10e807927734ee4080473d82e21c543fd84131172213c48389592ba6527427b873caca705c4b29547b843251ea9d1d3a313311f2e3e58412aeff182cbbf5781808a08dabbfc60f01a91ef63ff87bcaefb180c3fc80d7252e220c94a577b8fae) (q (ReplayFast.packedGroup 6 0x10a433d84b88bbf26442328021084a006c4c0808500f6177c4d48eff09ea3a624d4c4f109da3a3a2efc42508563a5478c84fb1df503ee265802100361314042801b004a132c2ef80cf05b602cc262880d294612fc0138021084e10ac4c389f313ca278406c821d230a27dc293948d134227444d480faa30b37444fc80270042009400d8427085613442248f0700f626826e8c1a728e1177e262880d294612fc11184cb004248a40f2944d262a54642ef8dd09f3311ac8d94dd1804e0084012801b13f228044f289db0aaa3e641e383d11ba20b6c4df4f99884a109c8be918908d23bc22efc68b084e10a4215878f0d56509c4fc89f313ca148c4fb84d1089246148f08f9923c64774783802b0536192ca1185de93a7109c215816f02e2274a3e3c0ef0f8d281e17e82f493a7274ca468a06a6cf1c941ad93672d25541e9fb804703bd30661c78c188a871fc42a18d1caa0b1ee43d987f0a8bb12bcaa14d4785fa0e72476c8ed27d90a060d682808f530f1c3d44459884e11646a38e20a86b18ac31687f0a7fb11643979674a7a32c74540814b155d4ef636484e8814f029c054863ca6fb1fac3f0876ca4831bdc37e85aaa363202c8d8523b8e461cbc1cc4e4f900a54ba724d04709fe4842386c5cb06761c32722c5ef0e46118a720d30b00665172718c59105f53886391851e9c1b3834710920f066e458a710c4ff2089383619a91629bdb00d421b4dd98d7a0bea6e1c2a72b6106de0db812302a937061d08dc104f12a360198095017a20b441a9253119a09dc2c48436945700d427d937e82a34df40a84a0f945601f403f8a0e945728ac03c8a8c96b31cbc5ac4da78a72509226ac0530846495c40984d52985102620493609b13170496c4d63856a57aa6a7c4af00d13476bd684e8896702a425984a099cb15dc8834cc38b42166c3094c418a7e127a617c5e9178717044734b798d62186a59ec5e911cd2c9ea8684af24822c7e00a801729f2117a589c4af08bd2c463648b0d8a7213a257ed1a509fe45f253ac21d07b602dc9e849c7878a4ef22dfc2970c9a48ec983444b832e0f4c0e643418b321694386420d86de50d2101c5bf1ae1001e1018007260209ca101c44b0682369c106820f0fc6080c10484010fda0ff4589444b88960d06003827305e208343f4820f0fc6080c10484010fda0ff46ec89c706760cd47278dc30ed20d04ac18e490f7e1e746208387185d271e1f98d4f1bb2001c1398203041234740ee81bf138e2cec1578e4f1bb20bc43f487e30802100c72487bf0f3a2c9c1218b10938f353c6ec8d1d037e080c10481dd05e20834107840107fa0cdc6e1834114ea0e1459045df812e56a2003c9c71b4e2bf46a785df0166001c7248b3d1b120ffc1018209080637640ee81bf07422c7c58649c7938e083410787e30406082420087ed07fa2e24589c3291b861da44b149c795fa353c2ef80b3085a080c1048dd903ba271c0df8da71712358c7278c27064e2c6a4e3c0071c92376459e8d8907422bf46a785df01660ffc10182091bb207744e34afd800e3924a0c85df000e392459e8d891bb20a5467e8da707420bc410683ff041e080c1048401066a370c1a082af16f1177e0038e4926763472299c11f09d111f62dd86a50cb5067627c94f6800f001c727819d08972e246d3419d833a0fce20183fd162509260528dec833b3474019819d1b12001c72782491bb206fc9728d4e849335dc6ec419d833a00cc57e8d1c833b001c727958d1bb2100c1ff95071c42353c0928afd0b6e1074178822b1a3a0a6c04b81bf018220b441a8813119a012c028843719ca1194beb4007800e13cc7188d631b4e13fc6a7813509f2390436b863f05e208343f4820f0fc6080c10487bf1bb2067468e8afd2436076c6c483350742370c1a08bc2833b001c2798e311bb21e746b18da70b6e0a6c0ce8e212a123624c12923b1b41067600384ff1a9e13cc7188dd9053600cc3ce87e90c7e1f8c36b87bf1ac6369c0ce86bd0b6e1074178822b041a083c10182090802188c04b8dcf247a092446f8ac11266129c19a85cf0bc211944198dc31c1a57ec05e834119ca01ec561419d863a3762003c5b7083a0ffc20180071b12541c710862315fa3474019930b012e230c46688c924b2212449c849b2a72129c0ce8d4f07e60c9c6ec43f391e6188c178822b19860fcc1268da71ac638c435d812709b65c84299844b12461bc40a987152ca61e5c2ed9504849b223c11586bd024a248c409824d2b850676178822b19860fcc0228cfd1b4e1af449185e10bae177c2ed8e0d1c8a11f46728051002604b40ce824b0de21bcc3f987910f364ff4495424b8b820c4c11e4007800e092c71854cf8b4a13a2003cd631b4e1af431285b7083a0bc411594cf1a3a4a4472285d72a02165446188930876001c6ec54cf9ac6369c5fd83a11bb1092ec078da70d7a133c09694cf04964c2c9448d1c849718942db841d05e208ac46192531246175c72292911a3a0254af5824b0066204ac07c6250b6e10b420e82f1045633f46b182711a9e38c401980952616049c35d88c31026494c491824b2bd5533e71886bb09e608343f6851f0b2e533c2e08e44a99f16dc20e82f10bae54044619597086633942328467299e3832c02c6cf0621146616382588207146423140fd81fa07ac081577b8ff2) (ReplayFast.packedGroup 6 0x1fcc4d585750b5216743828427085615543ba87a312120dc43ca8965095226ba12ec25d13ea15544d6425d84ba26e43ba89ac937316a42ce870513ea27fc3708795121226ac1b884a90fe615d4213842b0f4e25944d7d84f124d1e5672685771cad0dc6212842708562f142bb91ec84bb1e544fa89ff0dc214144d780210b460dc4ad489e104ba4bac2d4859d0e0a2424311857713ea16a42ce870501f6009c212801b084e10ac8ea91ed24062cc484c85b702c60cac11585e1062656b48984371935e27d44ff86e10b521674382840506e20e6cb4149af884e10aca4689af300227841fa89ab094e27d44ff852d098a131c6dc89ac935f10ac4fa89ff0dc216a42ce8705004e109400d81630aee2cc24d6c0fb085210ac4ed93eb13f126ae4d5846513ea16a42ce870501f627fc2128427085210ac4ed8a0113e64fac37084bf13f227ecaef85550c02483c2bb96c6935727cc25d89e493231b7c36c961492df109c215896f09f213cc8f0496f884e10ac8f284ed23d92426214890923ed255e3f287c0921315dc8fa40fb93fe25bc2d4859d01f61c14213842b121237444fa89f90dc2255ca4689f72eca13442bb91fe92af27d44b7890913fe37444fc89d10e2e15542b887f30eee0fdc99c83772cfe25544ab8927129a610cb38984d13f524264c880fb084a25bc4ff890913721b844f083c70b521674382842b210e31224c8c0270036057c48484052b5226ac4dc85a90b3a03ec3828021084a168c2158991135e0974b374991921226442d4859d01f61c144dc89ad13fe1094215838d071638124d6c96f13fe24244dc86e10b52167407d8705004e109400d842b02ca26b41e68c4892df03ec500492b8aea38da484c0fb12121ddc500490981f62424500855b13e9242607d89ff084e10ac50089f50fe60f4c37087a712ca25bc95488a3117e4f34ad489e11396527c4df82d905b6261c4fd94eb30864a54c0780fb13fe28044fa89f70fe61b842b9968881f754bc1fb89ff13f215c43bc9853121203ec0cf87790ae20fdc4ff8427085627d44c38557042a53ac91084c513f624ac45981fb12ea05a44fb85250a3948864fa855713ca261c4fa81b3004e0084012801b010a26840af84d5028e01ecb7d4909804e0084012801b084e10ac26584c713f627943fc98431256180448488ef244227dca4689d113421c5ca04964e81f7614c25389f90ef20fdc07d58558ff2180493b40fb93fe27d44db856d2ac203ec6dcc571004e0084012801b13f613344958525121226846dc89f6b0a727e43bc857107ee27fc213842b13e6477425f84bb139627ec4f2866f0ff21804c27925cb0a3086c4cc41ef8ff60e240f7492b8ff2109c21598431256613e38a8717301e27dac26c9e105b64d7a284c4d10a11612e2bb8504b0933bfc78584671e4961062d995c10baa4dea074c427085203a24c0c21304322602c1bc80f2b89280e4d1817114055c4e17e833cad4f23eca5e4e378ce638dab3bc8090b0912e61b396a681d303a425c561f8fee4ee2b06c44927d953ae06c80d73081515e10c807927e54ece06c93b2a77f53acb065339804e0084012801b13414b663928768a45f1fdc20651f3842e06640e5515b8eea1fdc3d35087804e006c0af506f8d560ba270dc5b90d7a0be444b89511c353c86392835a9e130e3c9a14e2787420bec9179306977f06941db49f19242494c9df497da30e119c8cd45058a0a046c26a4505a66613565df859d084a168c21384d511ce2faa26ad0872cee2efc2ce85a309aa4ce428288e712fa425412f961e92fb099413192d920dd14165df897d1d4e3c7c13092d91db91356843859d00361354282897d1e3e16cc1308ea7237e4a2497c82b5058239ec7908eb900665494af5497d977e16742d188e68a0b109c7848bbf085652344f58f170a0a59dc76e838d071e27844cd89f104361feca2b44d5977e421cb3b802f12fa167420d801b084e10ac94492f926be0a4c1508e2723e6587c96c915b22a63dd48b290ad0baa0254acb88c309aa540296cc59d25b20cdcc1b89e8ac3f38344f451f3884a10a4132825f21be47cc90690952e26254c8df88c3056a587a843d677177e109477e9087229209948e58e2726bd421e2ce84250b46266c03c8985210e0e3c4f886192396180cc23c9ef30570b749af5087884a273c99c9087048660ac4e44e278b3a168c713898500f2266ac22c5b712a5610e337866d3083272c8ee89f2b07f16dc14c86492566254ac1dc7e50fba1da2a33c7ff28cd2efe2138425091e1ac4c1d89e1177e60f62ce801b2b0608f2c1dd83b098e12ec2138425091e17dc98f89892af227ca4c4c7fd131225fc336821b2aed4c7e202931eb077109c212848f0d6227eab70d6e1253d60e610d8385133160de212842b306b309c8e7904909ea47fac19d50303c960c63f287beb05f0b649af552f8ace54bac15c2cf26bd4e463fc80d90cda180c9c85827869e096ac07d48d13a15c860fe929eacef167400d823caceb14acae655a9ab52278220cc221083156a6166935eab1b20fc080558387264baaaa0c7f90c065502a97c429085655222efc9b90bbe26c26e8c5691ba151c639185272ced477634391dca3c70b449af51dd884e10a407784b8a31308140ff81e0a30b08041655169a40213d48254f19a2d211b476f467b884e))))) (q (q (q (ReplayFast.packedGroup 6 0x19124d6c17128d926ae4019412935300cca6c49a7844250ca134c243252a4dac13449a58c061a624d1c7f72f3d268606c93b89337086c1c28026884b08743fe84248ea703643a94997843a26624cacb590a59264e1c38603004d263e10582ca931b0874bae4975870a5e0a486c90d12e926260a2898580f206324c1c77f0f8125fe03c8ed292df1fd432187a48f5b086403c81868f571ac430a47958d020b2a3a9c7fb27711bc63d687c90f5519ee1c695c48bbf1f943ef9721077516a622488eb120612b43eb96208b4f051c0a48b188b4714349e1459d87760edc31c95b08a135e24aa796528a0b0b0417044d5955e190c55944c98e8e1d4c3f844c383b602949f2442b89f613d48ae44298fd61f843b244278fee55cc20642d7803213a20c5c3d916a9057e7648ed10d863c7202bc5e100ad02260178ac0810b02141ec83d716b9021660d83df1635009e3fe9576804b16ec32d402180423b9c235917e804311a42338ef280370b5c2ef815f135614140448795010a009c0108025003610a4bad947113d6266c4f481710436266445c884f031605040a38427136110a60138021004a006c4d080890f2a177c10d89991172213c4d58505010a51c416b87fd00fe366c0c7814102e2274c4e181471376109e2bb9346883722e4427973085af02242ef87fd02be1e5416b91dd083626144f380d909924ee2212d3e71331106e16b91dd0bbe02243ca841b0c0a262220dc08528e202242ef87fd0f2a08744cc88b927ce213c501947b13450b5e2ef84052872022212ec5b90871091e2359144811310ac262808882bf131c042933308510226215815f0112008412e8085084a006c21382d70996260c04384d50cf61d6c3b18f0f083615dc123896f13190b5e3ca8085139e261426182d713ce2724070867304860afc443889b294251c44f5442b885627bc0af898f04ba27540448795010a269c0b7850913c2086c0c794710982212c5058a051206588a284c15f305e263a215c15f098e263a0afc0f32666057c04284298a5613520afc0f30112008412e80850b3a006c04384d502be273c4ea867b0d56478c21589c501ae1e54042840527721fdc2bb89d92eaa0e5216ec83d05b9057e00d802101e6021c044825d0b46096c3ca842913de057c750824323c627220afc01b004203cc04384d5010a16743ad815f085727841c9823c82bf006c01080f3010e1e540428027084a10ac10e9471133627ac4f48c33031e1c74b92884b02be240c6e8850913d910a600d802101e6021c26a8089010a167421284270856169c3ad87631e1e106c1238f07251208f497c83351cea3ba478695351d21106e2ce8425003610ac77d9289047a4be419a8e731dce3c0ca9a8e8e848f0224010825d0b46096c21584671d523c6c115824709e6106c79486ab1411106e2158f1b09e61aec2148f110b72021439980270836188c49188c312924a1ca7b86f10dd63a6c73f831324363c922d3c0890036008407980870b461e542ce8425084e3b5476b846711ce3b82044c06d09aa021429584c90b4e60ac04445a78992611c03684d5010a1d8c010825d0b46096c21284270b4e0b5c2d4807f132a090c4cb45a9a112424423590808b4f01fc4d344c9935e25fc4cd425d810a09742ce801b071e08f216ec8bb08150976042850504ba14ac044c9a70f2a00842ce84250b46006c21389ef0112185c03f89871da9097612e82dd010a169c07d91bf23ba4ccc213842b291a13242d4867b00fe25fe03e897e8cf71e5421284271daa264c76b45a9933627ac0b889ac8b4f4ccc213842b291a1e542d4859d0b4e168c0b4820b0cf613244d689a512fe268c4cd807d135126b610d89ad135f01fc03c8984935b1e5421284271daa3b5c0c78851107a264c4f392a11309264e23386b11dc1132604286110e4a201c3b391e3010a1c942ce85a300365a4c198823c85bb26ac21384c30f2a008400d82dd13265a544e084c9011226f403f89a893570a4c9af49a988923b5a4c3ced708ce3b824c0c46908da455212ec08504ba2782484c71d0a111e5698f85de8e733c0478d84ed1e49177e4f0983d010912a63dd866286e31ffcb80425d901656a412e434383fe4a7a155c46d21a1097694f81ff237e03ee392835e81d315c42544085804e0084012801b13420aac07480850a4a1412074c42708560aaca46825d01f627fc2ce89db13ea26b44e8878106e215c41fc871702de0ddc4db8213028e06640c58863109622641a182eb269e0eec10285230fd603a44f980e1139656a413e87fb2d5a26fa042c42708560aaca46825d13fe02142b689f5135a27444c38981136e15c41fc816f06ee53ac254c1472d3d02164f2802100360214254825d01f6009c2ce842513b627d44c3837100f6057c2ef89a9028e3a622efc0270036057c2ef44a984ba03ec2ce89db06e212a44db43718f02200c2b6947f044606943e0947d03c10aae4ff842508560aac1b889f513e627dc8ee84bf0976272c4fd95df13ca1fe43008739238647ec27c857724010aae155837193ea487c4d642ab84ba200c07d802500360dc44ed89e50f02131c25489b70ada4bc4a1582ab0f8512a6c2589f5135a155c0d980270042009400d842b1342057c0a3903a86e30dc422489f686e31194213842b0a5a477a12eca01135a09744fa89ff0dc2) (ReplayFast.packedGroup 6 0x4c8a577cb1d27a22bba383d7a30e0d5ad601180f0ad3f019412a4f9bad3e5cbc2368f9aad5b374422e56a98e4a0e3c1b8558b846e08e400a958aad474cac12d569f9f123e4c2358e728e4f079c393569580a61754973568989f64072a0fd01d09fe2cc2395d41f0e5616aab41c5a5051d46ce27f8fa6a35f11b423591af236e13bc8d9567f80825822331c59b0cc559ce00d8c1aace34144812846d1d393e7e27a84ff1f3d59bebd695569e773ce47a184f31e75594eb2984fb09fa4542b29d14b09fe45b2b1dc4f9200158de27f84fd239158d62f5845e9d233a448118e9b08d240b2748d63508da119c74856359d1e11ac80d502ba05640842348e98ac571cb439485aaac4718dc3f85621a4621daab0ece49239958562cc95caac271d243aa87f0a3a713fc27e91d29b87370c2cc925eaae75e5c937862d2ae555f62f6968ca3df55f40aa4eb5a3de587478184671e190aaebdc961305563ad2b09c46708d23aeaafac6630ef616aaa59c9ff0ecd008601094b322e9577e7d196b51f1d3dce7b98f78abb350d4a828662ab7354bc3f28370ab63028c2ce8288ab5b02b4aa155a98e4a1d9aac5c59704b555de2f89826aae7527c32e55599dde0614808554f814259caa97c6ff2a4f1ffc3df54eb84b6068c4f28210a98f1f943ee8766a8fb531ca3e8b34a98f0f741ed8b468dab07640e98210850b1b5409f82848953170c25454b3a31611b47744307860e16aaa4fc9ff13d1526e3da97a2a90f5e8c2d5547d87ce31a228ac51508b928fe00c942a944b5b0c0674a1b814a033a508d5590ed6170c4ff4105822604141084a0d944a286c508814b1419286e0a381491435289650b8a3f028a2892a36d581061605d4a3644eb803e13aaa38c2830c7951b607d835f0bca184aa1cc3130619249630f8924a8670bccc10882ca8571b3c18654138d425a8a2a3c54713a50ed61da828e8b7f18942df540fae8a104a2a7c7870a9d50263bf81b08a63049c0e080310a62210c0aa41ad835a00a60d48028a7ff3bbc2349186a7df5574a12434385fa0d0a9f3c5170a7614f43f88dd12bb54f9607682ca815f0a8416080aea7c711cc2d1406580ca018410844db8d76136a9e2c31326014e06b2084e6a6e700ec580536b8b724e029b2c31f2be94d7e27f88cf25f60972827c02302c541060e78210a03b413c9af904109f240729afc4ed09de409a827d703209d4d5606c866d28614d2e1109378a6732e44b158c848a4311dc24485208d8f1c1499986c50d8e1aba999d75f0e09103e10b83c5081e4d524d7c21707ae5e544d7532193fe1da298fcdd108bd4c46007800501794bc640485272fc54bbe09181b502a94b762d0859b0c2d4b562f08922a59b1b0c17d52c78b3618525f0c5b917c1490615692fea45f170435382af1896197a916c4870c3548862dc846917c1487e2d0870aa43716ccadc5203a3ee08f28ffc7590b7a51042d087aaa3f70c4c0b351f7802a09628f6c2992b152f8618f8be08a6349644798530a1274a1c461888f024a1af4afa85b9250e455446483772125479608d9612a3c70dfc1bc8acca3c317a430b4a2b838228aa0a8c03502a1477e01a815525f610d28eec6f30b224b828eac31f2ee92b165628b46a37f16cc01a843aa2c30abc59d5155a50e00d4a934c3d870e30f28a2c0152fbd0e0e06c866d0c864b521bec37d18ea2b3c1c18bf6810f00dc9b98086a1a316942cd865ea13300549b9509185465822844c0150b2e117a843c6870806531a562d6d91669177e5628a77078e29e21a1c38d0bbe5ae41ae87dd068542061c99728a077005c9634ffd806e514278dc7010df216aa788d62728e53c1e35e85b50f3a1894379894924a6223c6e044db824e13d426d4ec98b7213e43cd8ea9ab0a256a393c72702ee147273ac1e727d5395e39187689c9b1dd42ac84269b7315646dc4e378cde009a6e8c0672bb11536307860b0b5506be0d7878b0a9a139c1dd4a09816e4f8a057c0af0c760a32064ca090506548c2d540c5819203143324db983324e34b1a96368e4f146ca398727061921ae4358450999f17a42f3806b005130ce3bf87be98371fac3f08766978b086403d92cd27bd2c9e2f485bd0ea249f4bd186390b55282e19894b32b0117ae2f5976e921b2434484401b80364902504c01b2de1281e00d97d48f0f006c3c342b980360ae20d1c01b0345038e00d80e2940b006cbbf4a0380365d4a500c01b26c927fe00d979293fb006cbce49fb80364fba4fcc01b2f6d182600d860883d3006c0f449f780365b3a33fc01b0cfd27d600d949a93e7006c98849ef80364d2a142c01b050927b600d932093d7006c97749e980364b724f3c01b22c1035600d80d493cb006c916466580361992014c01b005116ae00d85aa93c30f7cb1b93ff0de124d62b495cc90631b4429d84ea887f27f43cd8831106a24e449a86f30b2210fa4edc4790c2d27662db881493ab049435e8cf893a708243f849d187ba48ba3d4c7f70f510bde18e82f6939f03649e249cb8b7a333a4e4c38f140d040e2f78102938b1b447fe419d8b7206724e1c03b047513860d584e093831c7cbbb49bf88e22c9a076c01b01d901562b88054937b0fe4a07416b845e05aa450c573114106461c5819093771fccb1d49b98d92555a4dbc377290d26c60d096de935f085cb5446458b6e)) (q (ReplayFast.packedGroup 6 0xff420182deb1471ac478f58a18c861a52c4fcedf0f363b8ac4ec5e70c2d4db6073936cb1371aac8b25899826e0c3ac4bc6b105d12fe65fc9397312b131cc1ec4c505d131ee087803697f3046c63d4085810a60f45fc4b35b12a31a41f28b3498f70a8401d93370106016c02c8c7b07360e74194940d05ce448e262808a824f0494093912298f700ec0418059266e022c15095b71666479421482cb05c3131417342df85be132c1704c5f8dfe61a4a974b2f98ba31dc1e28b549613317c5978b0918f562561ec83d7168d317e62f8b2eb12714a4a3958918a521542c47c14b029229f20c5c18b17ee2c641ef8c108317062c63b83e5166d062e1eb818aa04340847c881c31e7140860e281bf20415aae10296aa96bb0d8c07d8b5c806f00dcc46d03b019d4f463f593d0ac9b0c3cb4c95d4a6ff00d49bf4137826e5932c38d4350cc1471e26598710cc14076930816296632cc480e84fd238d457e404915eb1170e741ca88090e4a1d925cbc7ed0fc61d9a5cacb970c062e52c43d881310d62262ea86bd2a01151e2a394acb10f2aac1c28bf6af2b04ec09b97950615300660786070c063002c31d71530c561d631984a4956f0dfc1bc8367156d27e64fc8428b0c31ffc3b35625ac4a61d4c30588597f20e145564bff95b22ffc0a28b40b10700ec99493b70b961daac40c37f06f22b3ab11d6992f4518ce319962289bf137c710443f89fa10fac3fc53909c9612e10f937897eb478cc258bf4b0fb1ec4c34587bab125a8ac3cc6390c6a584ac3bc37f15c1547e2cb951e804b2dec0125875ac4a575c27d9214abf71ffca594b8b96f65bc2581cb03171553e625794f92bf5599e404966695870e141b68ac2b0e75ffc3064fa19f4206fc82158718bda5412c37d32330695d46ba896f0a12713fc84957e38a7a13a2148c3af05220c42ba5d74b151d5de63d081c52ef12dee2cf85990c2d2a2ebf18b7b06e62a2ac36d1cb208a13fc907447b80be11ecbeb586b8f3a4ebac34c7e50fba1d92c33c1bf26bd4b1e9c88a2c988716849634b5d957a30ac1b98ae096730f7c6214b2f965e2d741e38b38b0cb18143038b60b0c7321c3018c84b0c3476427e91d0b0bf2d443018b52a86b170c3da94350cbd5f962cb97e4b0bb58ac4fd585ba5066166a128c66a65f0064997585798b6180c62c581d8fee2682beac2fd07715aae0ff81dca1270c7c8494a0987b62822783c31d1e0d56beb558b6eaafb132cabe535f806a4d7a977c03125dd4e763fe939ca3ab13fc8ea51ed806647b23c2c0452b5d0c163c28304ac230a9cb08567f854e59fa6e1c2a71b85040e36997d480cf019c08144e18f061382995c2412655015644b8054a77f08549df40e9842603a222cc4590aa121863fb8860af7b00bcc0e437586ea5ef2495c3fb125560fe312983e813708b404d539b8ff24e6a4f8c5b713e14ff69fe9472ac5f1cbcb1757518c565d42c29cc7518ee1b84636428383520a0ac27cfd509fe438ac26d1c9239e13f480f5827a2f643148e791cd1e0e441a61ecc3d18560dd463c48299052609ac25c3851551611e34f86ad13a55a2640988c30871471e2789689238d610e2cf801d04b160f663d83e5167160be959864685070a0c1de4119870a177c08c4305860a0ee2c15d53d28464b12c13cacf06da2aea55ec38506da2af251fca3f04790c1e403876682330e1408c8aca86070c0c1db428385060c1c1dd541f878a313a99eca030eb24cf28e0ca032eb92236070888c96632cc4a0f91c12039300e58b8bf507be300a08cc3c51a21042608c810904211cae39587f0b01f011419782369c27095c7098254815b02b4250406580ca0962446c77711195f8e1c2836d1511510610b8412a7d35e8ca20507b84264fa25ccc17120f52c0e5cc83df160541ee0c785a910953c6e78d8ef304be41ea78dc26504c23a8a33cc4ff09ee45e233bc6770cf23c6c60d54a58482095c995c2f126553c46aee9627294a116a633cf1116b12b366338acd070e2b72835d06b04c63b52298c4f10a6102c610280b113c90f0e1e183db16595f7e2739834afab0ecc09d8310af73038444657b784864e5239ec3890e795e7ebd18704af3b24bc2b746638b4a198abbfd77f179d5e561ff8210abfb3bdc7738e8d2bfa3b0abc9c5cb1e3608e2a22c015003a511411d56b38b2e167cb59823a9a8f0d7c6a38360a0b3098c82c5783853242e28fbc239046e165c8fb4f579eae0a5c7b84c6787160e14633577f848630c2a86c639051541de029805120ed015e20f80569ec342c47b945159ba214541084b1faa1a2c7c11d4f519f5a3a041318f509e8b0a6c14b8f611cd6098c7a25777a3023bd423691a69ec30a6c14b8f60aeeb116c22e8e138b2e384a83ed07d1dea098c8d350b1aeea0a6c14a90b0aeeb450414c90a8aedf3e6c15582991d695d967cd8eb505360082bafcb5900d251ca688c5df15090f461498d11188a0f4463b406b80d6068abadd75b18d20f44621575d90021efabadc3dd0786313a0bfc72302fd5d4eb15835cae5f13f477f515589fe4552b90c5170fe15c0e055828eae031e243c2854cadf716ecb1456f18b76197ab6fc35b12c55b662e0925ead9f1fe43a056c79d9e446c234910cad8760d457056b98fd61f843b453d18fca4f42b14d4350cb94f4631e962a8f171e2cb144b1daf5a) (q (ReplayFast.packedGroup 6 0x372e6e5832506323f826e5d019062e4402667c035005e3a32601c0d50f7d2c8614a82f29607179c9d84acba9ea0edc1038cce8beb0064b0d40638d56018a218c7232c7d091e1b98b2080c7018c358880d048e2b2c2fa852b097e0b6c41498870cee10c22fac24700c60b6cba4443188023c8439295d90d9e1d9c2fa85cb066227a4bd042478d6210c4123846500c612fc97588292e965764bb249878d963c82123c9870d6210c403184cb159614ac123930306852b5622d845d0b3e542a4c3c06313034bacba44753a5d62b32218c2ad22e5091e56b838b06fe5c6c643978d17f9018e3558062820751f458140638d622034345843118062b2c293852b0ea6091c25f85832bba1174b6a845b00c6165c2cf87212966372c3f8851502060ab41498f7a8ea710c426584c52f4a1d4c5298ad7097e214410c93b318f91d4e2658a5315ae086456597a50a4e4f3c640443198061ac4565875308ca12fc12395dd0aee453c168868b315a0ab415093911e3262ec56a8f732e6a4b0421894232b551d4e60184cb097e131416d8752848f091c4c0898698072b2c2bb84bf098a1ac4345917329aa453c7b998ad1e3200ccb25907309f2300c7ef862324ce41b2b25d8332c95300e27c879b1805592ec4b9735038a2c12a6ad897172145ce35184cb29aa4bacc1782de8ea7294cbd28c8718fa1d4c632516b89ce38127b0c50f0a8528de76e8a37229103c600f80f1026d372e1788cd104c6372a56ac4cb0d162b548a78f731ec262f27efd8b706853086b2591730f3e45aa55acab5070a0dcc6104f7b85424b9483898ad2e6a0d0c7bd85b7012a4b04496893324a620cc6d0982d1fbd529628696d499ab335467a879d19dd46ce8d98f3c980752944ad4a3788d2454a50fd6eb146e287a59acb35180558eeb298ff72c76401a123d14d048e3b52c5ed8bd317539660198e58b17b00cc3128e58b17742bc2368eaeb16f41c4c568f7b006662dac5cc29b161706fc58558b789961a2c14c8625141e396476a5171a56610da058c20b016145662798eeca0db456483682631db141ce8b8907304c63b921c0cdfd15560e0457458b39efa42cc14c9180893f5224aae849eafd30114bf45897ae6a41c414d8342ac0f0c741938fde87a30f44b03582facfe0b2c02080eca94b4acc3224ea795be4fb454e4acb95961ac4753828705a25294b1382db305e2fac5664acb9d4e0a1c16896270d621a2c4f182a1055a2b2aa52c80726fa4c34ac494a4b05f3a9c3588287091e608e16896269d4f1ac475350719dc641c4131916eaf3b3c845534c79969631b41e28c5295e32bc4570838b18f15d6ebd684e2a9bb5e8cbfc5193a33e45ec2799192a7ff4ffc8bd4d1180824ca2623c5b7305e10e256ad7a52efe3a82565d1491dba45947ba983f2159177e2ef8d1115aa0f145654a8b808a275a143cb3b2f3a5374bad828725d60ba4c11915f09822a2c6235823aeb65374bce92eb050e2a5cc594bb38c0a2ecabcec4c72eae5376bad84c509960a1c50792eb29ba457c5458edca9bb0a1c26584c529b95d6e143989725d61ac417484c12e96311e5c88b8d17422a3c5cd8c47273953765078a971db93d7e5168079151d1ece5d086f517350a1e14387b310123d7c3b592eb0d560ba4b6991858f7619827afc2870b761a9c97582e9098e2dec32f4287b12e1ecc8c2876b0b921ecc40491850eda1c8c390876b22be625ca318b0128925e4c19892eb002a2f8c16f8461050e3d7cbad8ab922752b0e56194dca30b4bacc4b87b31012059cb6c9243304617045f1801728261ac41748b7b0c2e089cb6989ff0bd2461414793792f39625e9759894ad5b2d2c05b8a589ebf3ad47af8f9aabe7076c06847b3a5d65d243d955d980d257723d9d6ad25d60b7c07382273172625c26598a5316e198486888030b0a1ecca8989d70b8e0054022823913e657ccaec833d06aa5a8ac5cc1172d59625eb5684cb098e186ab56d2eb05d21aac35898b9312e4bac174880d294615a435882df0cfa088c25f84c5314a53549fb81d31a3a62ec4b18acd25065ab45f558bb821a497ac4bd89725d641bac4bd2eb312e0344c5cd749316f4bac16f8f5705823a9ac4bd2eb312d62d67e78f370532405ac59cedd22c645242368b94b163151c1085843abce16aab8cd62b06bd3e8e7d1919b052a437aaeed64108b657742f7835eabe7551c34182ca9d4f5c64c2195f31d4d62be3438e68b087098412f8f1eabe7099412f90949ebf0a6cb6b4f4f899603427a3cf471e9e438414a919c9e9f0a6c14c90b69e8f3d7c7d282971f0139a607782ca86873d1c734826504be3d3a145c2c12be60b7c1a1828b30860a22c56d06b229957ce16095f2ac5358ac1ad51858dde202cbd5929f230a0b8aa31c5cb24bd4e462d985b722dd492e01780351d1541a6131906895bb16f43a287510dfe58a256dcadb0c062b72858c54d0c6a18e493e5057a70235827bdd0af1d5e098c82b4f479ef239bc1318f469eaf42c47ab8f7a826359e49258131025e0414a314be3a8ce1ffc37f98308ddf0ba437782de8deb01e410c93908ddf042c165458b8dea162c3774ab798965bc2553cab717c62a9c1b68aa297c70e141b98be29c034f5400f8e00b15722ec4a098a0b153111c2e48beab14f37f456e8381155117c694187090a3614742f8864eb14b) (ReplayFast.packedGroup 6 0x31946428b3f0cde0e1cb61436797ce0de41b38c2aa6eb11749ba845ab05f60bc5fe4b45812e5f125a1d865168a180c5a158c38c4a4acab02d0f31d8611a487a4cbd8c021cfa645ccbd19154fde23f93f696ef59a4b028b76b18331fc6498ca1193a5d846514b0b8f3a2c2ac5cd14b08564002ba7c5c72e9d612e66085af0b6a4762c20d5572d322c7290fc597243d15263bf8548ae1b180490343af875e0082b51c0152d455a0e31189d4875f0aac14a8f9a815702ac1d7968331311fb63f68522adab0c7c8d45585998256148ec85b523ad56162d785b123b55166931970ca7f71f8ca2c52b38b6a1934959928697671e74c5c4b95972a181c5d945418a8202b282cd3c3059662bcb6a4b75a0b23ac25b5c5b92b092d9e5b88b7516d64fec5b357478e9a186ab47c6612fca5a3ab86c3050b55437e86f920f1e0e44a221fc5b5087d41e68cd8eef04c641e2b61c217004d0a46108813705215926346964883a3391492781d11ba11b368c190f3063e4022357c6cd0d5d3d467a296c3052a3d42b61d0e720be098c75e4f499e923e0ab3cc0331ccd1c9ea398726a85703440ec8a2485cb0ff4172540187ba500291fd23f2855418e7dc831f20c558ae18e83271f6952d626286608e170abc38593caa86b5f9412d51ad8d560abc330470b8d561c2c157839305d13d2673882631e911cc6314827a8beb17d4b3c470b8e160abc837470b8e161cc4a5a87bb2b991cc615786ab179a52d2385c2af314a1aac174830b0b860abc33097e521a250d4292870b071a1cc258ac41d083e46b253ccb1514f15596278914695f7082c57d401b803627fcc0655318e4a29da014c3b729ea00a2a6ac5df00f2291a903d20729a953e63fc87f516c91db6404852b0ed952d6355830aa8fb14ac0724a118d4e28421c1c7f50705281ea768a06893f499c24f429181560a42a36c47729f13c1e14b8f06a68b1ac49d94431901210c298bc2b11c7d137e063984a82ef05dc26f4055806a0152912c6cb28d9093618f824c90d7107c4354991883a264251fd4b5147d2c7e2578b1e8d8f16f436349d5863e27527d1c41f30811166294845890c3086c4304f4d8cd219ac491498f9272162a2a7c54f0b364c9a180c3012c560d7c4f9898e930b0e2c4c24e7b960e07140e18f348347068c0f14b079fea44f40e08f7086d704cc1b546d3a44645421b5c36b0da60c2255bc3c32e1929de058835c86170abc545830a93db183453b430b855e19844c18803156e55acbf290d106160ff4c0092252ac203442e389ed16765d1c3419547002a006468e9383306a5b0c58396ad1f4639ec1318f4c960f2c1c5d68a2f175e01e43019344a44b0abc33088032fca15dc3e085c701a939a639b937085cb100c172430b855e0ba209dc30d061604ec98b49839006159c4c1406ba44a48a403581e294ef55946a086871cd2007412d47ed8fbe1fb250eca1d00f229da97bd47d25ed49a67728ed509e63b6a876ce731cf213cc7414dcb9b9643b244ec7df1139294624784bb08c529360229268948f29445238a4d078a28a2965d2cb26c20b2a2a7d56d034e153a4bec97d22f554a600c95290b4254c2b1ec0192c7962c6288850f316148fe1ff8308991b017c23b95da9917322c3018c8c940f48fc5035115a20e11a488a4ec788ce3b1a788cb591e212f960b78be48d231c543484e759cea0c2ac5fc7af0f6a5db278bcf2309e63c5ac5ec0152651075e0ad866503ad62de4fe8c68ae435c848cf9049063644b2c56d8ad316d5c86b908327063e43e2b90cfeb063a4042b71c4e330695ad692792692d6a0592aa1d7ad2e41153e993956d0b42153a0aed56f02ba04bc1b04c69840e08040ee4c4f896e123a054c0a92a852fc63fa977287670d241a583b313a6084259ccbf116725b8c5a34b3987ca0f2c6274ac5958a31a459c839f07a62b12c5dcc9107ca2d12c5bcb55079a2cb2565c3b7040a2b2ac56c3e507963172344c6890fe1625e5fb8b3707963112c17cc6507ae2cfa4abc7df12ad546e3dd951a89c3138418457d58b766272bcac401058e0d340ebc1d703a208429d8cb5927624a0a827c017209d5cd65ac93b129191a269958688ae571794a825721a66a14ecb9094de932b5c94b958fbe86570cac4ca839aae57098c7cb570b8cb25a3e06a87c08da71b4ca4443b384220eccc4c564ba682507c810846d209658fe0df8fa8ac3714ac293845cabbb62bc173550ba7ca0b9aa6fd7ad264d507e778917d08da4682903d207238613bc8ec4c69a83e31a2a6ad21523a213cc900547dae563bec2778f04a8130b2c17353ef994a31b41e38c5294ab2b6403c8a548da35574a1283b9076e1b44b224afd95fa404a9e7c603252d152e0d3854aa7634ec4a1253b3890e58c29d8d55d24e14e4683984cc8b0b12242c252a598222c641e98bf2a3e35094af19270a36f12246125173aaba15ba612d16b17f12f265e4824318491fb63f287eb0fda1caa8b8d795061945ae16c808aa29f0e345fc5073b15e1c243e34d61a7de3582836c17d0e5e62c4a464fdf8f125f5231bc63725493e7e8b8864884ab0904178825704aa5a7c995801d003e50227cbd4df26a640f427990229e1f3c3c8f891b708d647621dac0ab07693dee8b5833c9e773cec7cf968f1f2d0f0e1e1970b166d3dce312862321693c6616f86a30595)))) (q (q (ReplayFast.packedGroup 6 0x521e89a8db300764404a438293052e0a6c11d9245214e3dbc2cc80a32b96043cbf981a529c20764a2854e1b02e2fe2a43d13523ca44cc2d79101007a443ca4393b724f6165c15082ad214e3dbc01980c1118e046cacd94e0a90f44d401d9487055a54b6087988ca9c33fcc8df8ded224e119c89694e12239542e23284671be24472a43c3351fe600ec8808f6f037e00f488791e5226636cca43823b160a1664b55950b2a5a0a3cb818109207554b69a58bf8aa1716bc8538095211e54162329396a90f46dc896482fa72e046c38540c1812a21e441792b12a6603041e99824a4e3473c236920e944b49c45ac48af8b7a1d5c51297f887df36841d0887b115e0fbaa13c43712a659e2a0cc03500663d0aa04d875004634729fdc4cb19414926b0396d1200d147e2698062818b147c06296aaa43f0a8ca0451898fbe60c2653c2a12a1528963db87b12f46610a4f5d6572dc5255e5708c7f194629648d78c6c922f293c5e58c7518e62f1456742b3a43e172ca4340658ada0acc03281e51b8e1f123e0cae11942324c65186f514b11d1e2b98571194d0dc69f282e2856715b403281e5022e15b403281e5055e55842c181e1041246240208a248347245c21d415ba84626a2032d50503460ac40ad8065100615b40f1c7c50f86487c2e580d4834755842b6858302b6544402281a282b75414157856d06761f12032d50500ca55842c188030ada1d1c0f1815b0dfe5d541b887c12e1627ac2f384d3056601aa0f1d2e503c50d86022816283c715b4a0c87c480cb55842b6836100ca1d6c0f143618ada0ce40f1c2af0f890196ab085830ada255c0f1803f055e4fec3e29427243e058c924812f24c20e641b082c700c9255eab088030ada0824157969b0f8a5e8c6d247478e8e255aa8dd5d929195416a81856d15161f12a6ed4d9284660928b8cecf1d861e7476846098c1261a21d9c3b322e1527e2cd85972b65526e0f28fa116091a7640085bd0f5e194434e949b3085524608d803b1be14e7e0cc939ea88b19f4b465437a6e60a1a9f7c6a52de105feac4817ea72314eca56538181ae56328f7c6bd024a47ba999c3850825484e0b8947a978b035c3378bc4a41b05c4b98520787220e5a8f3c601234546be10c807b0ff60e24bc893b8a34701fc1c5826a8b53036495085a9106d04c60ed8130844b011411283fd203946661ad86cb0b552816502952684f3189413c50dfa4fa537284dd79d06f94256b5c9686a11f00ccac89416a0e716f49994fa985260a1a7a8c5bb293e5e5a589c5e708ea2c4a3afc75f0d5a186a788c1391621384e2b494a297cf1fc41a597b2979b1e8432646c78eae121c3634bb38d6248b25b6d3811ac12c7e18f95f885830b0414594468c63100c15493cb2e9e132c31842e58c620abc35582e4913f26dc44f95e48e57425484791e68c631c2c4f68b1f0b021d6c15785c316da1bec3d786ab20de0b8c1c689f30a5a1cac318862f27212db64f68b1f055e1d6c3558bcc963f0abc4f686ab05d20e4ca8d95cc93db0abc35589ed20de0e4c1854b0b869e095a4f6c6612fca1334837838d05c6260c4f6974f20e514c655b96d6887b4bdc8d792068207040c0938117087a58040d3821f03ca04f426584c1098e15dc1948b3b2ebe139490098c0887b040c08b8c69024e087c1cd82d306920794263857706522cec7a384cb172a2db2093c3290206031c0f2856d0206031c10f82a104660b641cd81e51362137c167833f18d2087c26584c1098e15f42bb8f11087a5d7cc20983527de049a282d783234d0ebe83e8f4905322dd485c4379a67241f212ac2991e91040e1bc8227098e040c1c682d31022045c08583af0bda1f14b6189831c9e09542bb94ad2a1a607c9008be71ea22e721d7c103022e0b4c1c684c706f20c4c26583291c260ebc99c98632efe426a1d7c4c7303e130426583af2eca2c7cbba85050a62577c14d9671037e2d0c90645318aee1434c318fa9240258b42984505adae5ddc2bb98632c4a58b21d7c4c7303e13042658b9516165dd428283af21be5114b5992128a0b5b5c1d7c5770a1a4662081c4c70982089c1bc839b0216040c2f687c51006260c2bb94ad2506607cbba920117d631fa081c379022e0e6c26384c10996607c1948103075e2d64bba8f9b1d223ad47878bb300410ebe2828069075e2c2e7cd8e911d6a3c3c58580208207040c99c9017235643fc7c28943a302250c8d14379898e0de2093cf81230e43e48088eef233e42dc20f8053045e4d940168127012a50da1bcc2d906f12db686f919a86f3607c167832907360d8c265837918ce15dc3e2986316d90de61cd84c11e22132c2968beb06f1437e906986d21bd2db62bb962516d932fe3028cbe9e23589c788544f9dee460c23691a8a42b05bc10987f92cc1481633796b0a3f32eb43008baea3332e445ce8ba32e1a2e827d0d19929223e828ccd0111f0207048cc4b6d994a2d2c6368ca119465dec9e64531a40a47e47d6853120a10d26b55944f2d56522a055c349015608425b3cb6716d9484e263952ca4032cc42bb98348a231444aab4fa99f52484c900904b2a6a4852952d8ad254942562ea85e1212913ae2758462804b186c5bd85bb2e3e00944ff950496571f4439d41039656040cc32c7812d87200c3df4c2b8bd611825f3d6d718fd0de66438bcf30c6) (q (ReplayFast.packedGroup 6 0x15dc632807b0d3631bc94194252ebd0cb659b8c7909522cbc55b8657135631c42ab8c450ef2051c0748b810996293c10983cb17ee1b5c26284bf18ca01ec34d88fd18de133ca46951b00d20cb45ac40e989522cbc55b890d18b62cdc62283f718f20ddc0b784cb149e195c4d58c7101d2035c1688bca83932e040b7890d18b61c5c4b18b37188a0fdc4ee89df09522cbc3fc8cd9135631c463c96650dca1b6c83d80e9109e155c3bc8571032e0fdc42d890f125207249ec866d0cd219ac0488824921b12a45978b37188a0f2c5fb86ff156e2434632898f8a5627641578c5e921b12a45978b37188a0f2c5fb86ff13061ffc2328cd92d861dec63c890d131e359463785271cae2fe4567807f028e3bf474b93351e2d243659b8c4507962fdc2548b2f2eaa154c37f8c79130631c4b5492f1121933661578ab6931f2adc2548b2f166e31141e58bf70dfe27644c78c6493b30abc502498f959e31142548b2f166e0f2c5fb86ff130631c43bc807f18f21a6e0b882130aae4e7c0a3869a921b31bc4868b8090c712a4597877f18e21ccc59b87b118f2155cc2b84c1149e12ec632861b00fa022c79248159282131c2608b3f273a2d22254c4a92db62cda254c3df305112163dd84a90cc654843159513068f170c264862d2be904c69438325131e2322049ceb70126417440a8131260243041a390b501e634449a481671eba3f4c14981bf055e436c2db8cd91bd90d1e232813109964c04860846d08d2436493990ce82630d1c19a813121550d1e7e9813121560cdc19490dd214243541a38895163e253c26586bd216a218c86c8479090a433c86085b909fe11a4a6d935e90c7024c131905c868f024c82e88cb21aa0d1c40ac26321b10d1e2658479090a433c8608469037b13fc9b5418589fe11949b541318126097c82e4093a16a04c41a38093215643c41a381bd046208cc0988093099617a430a81851fa60cbca9882cf24b506162658347037a08cc8f084650262024c8558445218203cc0c282cf055e4f5486d804b13b106f61a381bd21b24ca400a910e837b04c41a3809304ca42aa049c2931eba111486080f31b0e360c1b182af21b616dc7f982cf21b2589c2369597219e5ef446188cd00a61754048809324ae20d440a8453017e05c40de81bf10c50d1e0988f5d088a43042658d851e12491486c8fd308da06fcade90dd26be428419483472b15361603684cb21560a1c13290d90b82121c8f04131888a43040178d8500824cec86d8e6921420ab411b8b010626437435e8ec921ae44b4098833ca25b01041568b0121ba39a4850933b21b6111486092451fa613fc8965131866a0582734c44521820ab499d90db0082490c11b8b01301e4364189832921ba3f4c23690ab0f3a39a2896c31b088a43042db802f0996533486e879d0d7a1bcc4a788cb12e610e486a90d908ca58c2887c2cf27a944060df8b049d6f046c75b4f098b82059c7849356a1e3099486c50a78c364d340314ff3a68a43527b7c50d26451e0e2398068890b1d8c24244e58bce04d4a5f850d09ca166c3c19809096a49ba02ec05d25153b462398d4e967b21dcaf54a8d8e4a61822d6c38f05e902be2d68b3d015e059c89940af815e43c459e85ad24f6099476845ad8b5a0ab47b745ada2023fcc7688a8d01e62cf49d2913300760a4cab49301276e44d488785ad0066542c8965067886e03044634a8d967a3fcc76893a5226600ec14980af21e209849809067221e5f0402e82a1056a4a8c8538465151944b68988436a243047c0b24ff385423fca88ed8bd27a93fce853802b0526440415791351fe6443c2db80c1118e565c21b91330b821ac488e4ff3a6022cf60578b3d221e17349c4833c9b67121c1434b3d9fe644d46d98f6f167a11942db912d1da2254c463802b015e43c4880829b0182429c12f82a122412cf68968ed1015e43c459e826522652cf62e0912d1da202bc878825f167a419a939c5c13139239e2f388e6a23b119423486170bce4472896c4d3225944c646380c10542429a7afc11b24e536ce08b82ad01a244c40208ff3226a02bc6d9925f05d21664ae2822122020cf490e81cf2b9651448538ed1052e3d7a898c0af22620cf2a41c44500c544c67f980af22020344af9967f306e1f145df83d09fe70abc0578a8b067920be00b8630815f02bc41791331b663fcc26582af2ea13fce05782e51fe527b607982e4905f3fcc88080af105e3b4499d8f6f2262443c23685b3290e275c00b8631214e0a5404a948301e627b2a41d10f1ede20bcbde8ed08c6318c4a415487855e02ba898d161015d3fceab580afa90e3b4489880af1fe644cc980910f08d2447423c912c9fe702bc89894871da211b47f940afa2623fcc89a80af1b1244cc2d794871da200bc4a988c7248a55ec880829305423dbc06090a6815f02bc88051218582419a7f9d301221d02beab08ff32262521c76891351ede0a6c0df958d221e16dc8478097012a448485382a1015e059c8338263226556369809131a262111488751df85422cea898c3351fe64404ab08f6f037e44d414d8313290e3b44896913108da11a48998479223944c62db8ff3211e003c04b809523be28ac89090a7224e44c4aa9c5390c1911e62e085e708f2554aab0c117055a0104a438ed1220244d47af82972c12429a7afc2ad1ebd) (ReplayFast.packedGroup 6 0x193e19c816100ca352a2fad3c3315e5da482c4371845e54720e7d36106b500fe15685f524820cd415683f3039e075401f8ffd050d00fe9208335055a00fc1b8983705c50dc6156803f05bd0c560bc835882b30564369916c82b305648ae84f32295056691184ef228d00fe156803f019e0ab492081d507e6073c4fe821103b60cbca8180a3014a2efc0ac9289267616642cd87c50f1a14442a5415981460ab492081d507e6073c4fe8211066a056416592890b2e193c1ab83152ead0566051924113fa056419a82ad007e0b241b84971a686312cb144917a1fe1e6c87d490f890e13323f0c75720e50dc648695c5306e1f841b8490d9e320ba2431cc21228644f43cd9140904b44bc410c57722551fb6019959e8fbf070c3bcc4fb0e7b00d40aa92fb08751a762e1869d317d1a4e2dd97590d26184a390d6810b7a1b244f747138a5e5092372c22727225b4a36dd36929a51b3eae5970303b90dae0d2836b076d1a4e3ae874b2df5195e8e291db09ee409229bc2c52e7d14d62dc86f286970d3c1a582d3073513467bf8f871f063d94c448f5887671b3c1d944a98c4a4b3ca58441b8b6637b427f8fa31192190441043c58f3a0fba1e1c5c123c10e5e390872d07310d2e3f287df26562c2a196c7df069648fa17fd2a727350726405839125b103a61c381c9078a03a456741c9959203a655b82af070e0724074839b121a0f1455b84a9165e0cb417f8c4d00fe1bfc4c18c5703322fe41b195272eaa1dc42a98c79028e063434d884b18aa242c29392f10a6a3c8c6b284f31df90bfe37f898e81d30724196838f18b60e5c07483c305fe22e21e1c1c906c60e1c109841285ff0cb40e4838f18b603a41c383c5109e0f0c52582ff13090f0e263838701d20f1419681c9071e316c1b18c4d072e01fc6cd82ff828e31e2074c32d03920e3c5fc838701d2615c17f8c650c3601fc63c814722623a6a17fc4c701d2316419681c9071e316c52786f518d612ec19681c9071e316c0748c59149e5504637872f0dea31ac03c8cd930ae10045fc84a9165e319430d89171e3e1a1c40185770fe2218c3e241c9956e0abc1e18c5b072e0e1c0e486d718f2599417f8b80872f1fe43fd80e918b10bfe1e19749070e12a4597832d18f2051c62d87030dae084c55b8401072e0f143fd92752a2e316462a880113ee1cbc955817d2c821fc44b882ff0efe2d6c9de87ec872f0f0cba4838709522cbc1968c79028e1c0c36b8c5b042603a462c98570ff2545c63792ab2c820ccc9a1900283930f0c26884cb30ae5d2462c81c9072e106cba484cb08ca01fc30d811b1dc10e5e1e18c5b070e0f141cb88fd2abe0904b208c5483930f0c62d87f9070e084c5c081c9266622e44ac964e89a30f0c62d8387156e5d2426883c50ff60e5c232807f0116366c0df82ad1cdd13461e184a9165e1f14b458c5b065a03a45278c592a82072463784012556590417f8803130634742bb85f08837131c6324397989a0f0c62d8397149631141c487fb070e084c55b8079082622f441f841b18b20b444608bc688371bd425d8c50872f2adc26582cf0786615c62c8c5b188a0e243fd838704262f1c20988b9116a226c4ac92a915625e245c08c550a4a0e5a1e1c387065a12a45978ab7121a0f141e18c4d055e0fde37f8a052b710f0e63c846509522cbc19686ff156e260c1e186590ca627fca338527070e24341e28c5718f2315426886e5178e100c2548b2f065a1bfc55b86530ffe1964a5986570aae5c7c01283852eb645721e1c387121a0f142548b2f065a1bfc4c18c572a4e2f8c3b8852718aa01fc34d4387956e0e1c5118a7d07862d4c2638b3f07ee0e1c5118a7d07862d4c2638b3f166e086c2658c590ffa0cb41b1838f164605bc20d933287ef0b3c41243c398f20e1c5118a7d166e0e2410d84cb18b21ff420988b912b21cf45a683c30fae19b4b678b490c02243a1e1cb2d09522cbc1fb8567169e1de41e18c7887ef0e1c5118b370996316453e84a9165e200c1c4821b2da6149459f8601004d0f0e2a98b2d033e15c41c38a2314fa2cdc1c487330436132c62c87fd07ea26cc4da84a90786615c99992750d2622f445a85b50db622cc49385370e265b9a1c3cb3713b231641fb8c5b070e087453e838930ae009a1fbcab7055e03cc4ee84a9165e0cb4baa83f70aee2f8a4eec4a9165e0cb437f8ab713ba277cbaa49dd8ffe1bfc32c865305ca52ca4ecc32d09522cbc55b865713ba2d4c37f975513b2277e8c4966693bb2adc59b87fb05a22c3c06b897514f9276637f91c087ef2cdc10e85f706c6276462c9579004e2d243378b0f0cce2cdc3fe838709760fdc5a949d9966e0d8c2548b2f156e4cf462d8a7d0ff601e44d091af12532d24487c4bb167d23f603f821b0ffa1814ba29332904b2c3c2548b2f0ffe0cb437f8b370dca1efc5f195b91ace280c62c87fd070a01fc6cd81410a4e3dec63c46e5843612a4597832d0dfe2adc31f86570cb2194c62c95fb0cde17dc1c2869287ef100c2548b2f065a1bfc4c18b3f0ffe03cc53e978f00f62e041c787252d52519c293975b18f23594045838524d10e1e39987d70ffa1a2cc2b83870e8234844cb432db12e0cb459683c116310cb61e283d717e503a662284a9165e2adc32b80e9170231e44d58c710ef20cb43e28c710996293c59b84c5097e))) (q (ReplayFast.packedGroup 6 0x16d4a2984f3201e5394806809d308a230c92c8923297612642ea852f094e13ac805406185260cd4544806118f63a1a030c337066a11441948fcb0d7a0a4c59d8fd11512497c2cb96d914060c4c0178ec91fae045c69a82631f6649ac03086d501a12a2631f98b5052e0a6c7984a03a02a0a5c7ec497b9dce0a5c75948899d3a3b3c796935f1e0521a61fd886925290d2663483488d2b131c06a4255a55222645584225a2a2098484640d584aa0354bd5810b044a2a24444897b05a603542608391022e046c16c8a030d2a4bc45b34a8985b2059a444c97b05a60354260839106c60b640b384cb25e2321463e8bcf18625dfc64080e1252a2224a5046959676059c9e5869494072cec0b38237047200542cb845f00423c3c1938e90934b2dbc1f28ba492f70b64ade4695a88e08dc11c90892edd09564d280d596f2035412a869512f6045c08d8b2b15d125ee50184c101aa095434a897b0cde0b4c3e4893f128a24ec438889b11de4aa48d18ab115be3a9c55d9761283a111c571826d04de52343688ac892f70b4c5ec8bd305a64e6c49f887123462a7234ac2d305b22da412a80d514062de4260811b05b219bc34a8ba915221fe43e4897b00fe0e2c49f8b7d240a3b84427838d031a3bcc1938b708d2b035450182d90d2a23ac49d939b17451a565d193ed088e5834070939b2e0a24fc49d824104864aa4a0e826d18b62a2454a91eb2e69095606a86051405035626598631406045c08d8b7909820b4c16c80d518fa2e445e78c872736095449d40d59406045c5bc84c105a60b6434a893b255231f406a8b91179e3eb4a14941c9407132c64284cb1962280c2658ae694072de408b811b05b2132c079860700fe39fc78f85771e4a3bcc50181c51e520fcc3308ebb00ca0a545824b2b80fe39fc5958f291de60fcc14a8eba98b721c48f34b2b85363bca12ad2a9272a5074120829704a926961c997aa81f305bc12180d700f203e441d883711364aa41a287d7057d1f263fc89a482431f24595404f812a16dc20e8625037206d40158ac11436254cbde87f5118603d492995eb0cde1a644a281fb0242013cc104c59867e4d9262bcc5703a6076497e92b898af0444a7692b898ab028c15180d298a3049435e957e9843045c01f4bf3864e049435e8e2697c70ab40684bc783b2144436a4547819e50ac04f8510841308242a3463589f646fa1b8c42306e114de31a8536970316dc9624b5d84364cca5adc557273d14664018c32865b1fac1964303ab7a50da030c0610a3106a60d48302962b108458a43f389965d3a0eac1d507e6410202ac4ff00a92c86700925a961716f49124b079ec22c7250dc5b71f3d151e0fe854694272d745784119880a04624c4c37f1311280e14d97788cbb132cba79263269e19724fbc2af296927b61098215042e284a4eec4ef1d2920be41789d689d7143427549d99cf62c1c7bb81bf20010dd6c4397492d5220a200dc7ff003657ea06ac37501160abc3558b8b0cc22e441ba89dd25d603540328b3f26063d241e793cb06525d3c4ec40d5855e1aac33088052fca0ff42e393cb13ae03541c696a293bf0b345e7437585b2132c33082d3179e5ca464293cb21020e34643986318621fe41ba49dd85262c2a4ecd34f189926d64da87fd0fee32ca4dacc730fea31da4d9d835111b539429c85a5096613a4af0813888a3114482446318082045c1568a1a88a3114431882c11f9118c62698e9f04c6414c2e08b8088a311442698e9f1406409c31890550b6e27747ee888d1f92098c82985c12522185c7a185e7053240bc23489fd203122362698e9f1406409c4ee84510786414cacb88c324b20904446902f13ee1e0a446ca03204e18c482a85b708d2254c46392b11186495c9298625083a1754a9b94c32a0226cc38c8f4313be0a64af5930f0d1e2234c12445189a63a7c50190270c6241542db841d08ca121c239895320a640bc46188c70baa014c92992572562114c22882631f9226cc7a182c11fba60fca8095eb0d1e1c64bdc82990ee66092160c2a1058118c64ec89b5055e27b41438a03204e26d474f89ed16b6414cacb88cd106a00bc1b1956b25f2499417280170c6203cc5904b5b936a0abc4ee8d5f2ea20a1a4f6c9b51d3e171c15793cb1702414c1328b5b13da401a5c0c9dd090e47849a28fc904be401a5adca03204e26d474f802f2b2e099413188cd24ca3f2441a82c116432c847ee4b2f9b664782585d317156f019433049f7894e12bca7e903693bb2adc355905513ee3a7c34582630b5e3f245859823205e11ac4ee90271407280cc0f4b0b8d5641544fb8e9f0d162cec16090271fba11b4c1f89b31e8527de26589f701152ade3589052940711fc82449ffa4da1d3414349fda832419a4fbc4892091277e3128f4328320a647cf49dd85260a841568fdd283218947cf49d9a6763d0a4d9c041055a045c50d90372522414c99d90553096409c80c89d90d1654b474f846d0c464a4482982ad005e26cc7cf82b5052e370c7ee49d9a03201041568117143640dc94890532676415481382e3056a276423689b293b33a7c4dac4d3209126cec2288c304c6494c7e482c11fba0a5c490498f8b8a35c2270c1e71cea4fac27049858a4e154240bc053102e530a309c5bb2d9a184cb95951e8f1b5bb4949805900b61b52369c1e51609) (q (ReplayFast.packedGroup 6 0x19942df8337066a114418980610f3a007c24c85fd00663b24051847b08e615dc25780692bae3a641318fc28b2719942df8337066a114418980610f3a007c24c8033085a028c00285b509a63a4456084370c4a233446488b112721bb42c986031fb1164e345879d0c7e0cdc19a83132a12040c15093130b260ba2332c68b066e0cd422885bf062601843ce801f093217f40198ec9085a028c2da85c10c8210dc46489390dda1ccc62186150bca179c916864d88a2309c821853913d51906232861b0c2e1d8c9cb85e7205117f62da86f326de4c2a24cc33506521264799833708a2018400283130bfa18ec79845fd8652043c05145bf888a028c0308005066e0cd4228832906261904087c60d2ffe0a84989401f866e0cd422883290d7a007c2228fe2803f16440028337066a11442da80610f3a0ca424c86bd1e66193449988cb0d763fa435a80a30066067421b8fed1fd611945f78b0d0a1a007c7f297d7021d028e24c8337066a1144030879d000a16d419484450146164435a86bd0d7619347998fe71fc63fa44968933012e00cc92c88cb093610dc29784e31fd614342698fe5021f11a474440a3866a0184002833708a20ca418980a31fce18ec7e99031268a40cc2698e930582098c7de40a3866a12642228005066e114403083290626028c79c8f330bfa043a051c335088a001419b84510b6a01843ce86230c9a24b4194923d094e16fc8a7811b0cca270c9ac92d10f563f8c7dd901b045e028a3d5c033158211940454665866a0184002833708a20ca418982a1236e3fac31d8fd48c833f8c31d8fd08b7f0cd424c8445000a0cdc22885b500c21e74311864d1266232c19485bf1fc63a24acb8feb268a3fba2dfc3130b6a1e74311864d126224e437687331266232c4198421045e18ec46f85cf0b7e0b0432086651d0a175c74d4665805654f433295970bae3eea332d02300fa509a320c5c10f5516fe3ce85b51fa21994a1385bf08ca05b224ccdbd252212643188041066e0cd422880610f3a00142da8329062619042df8665304a18ec4998d371fc6232cacb8c571d1119967e58fd30bfa3f42320c04106520a9c957954f174a166499295ca8bfb107435e822f0f3a16d43118dcf11be24c449c85fd0dd918ee3ce85b50c4a609449684eba4a6223c27545bf9fde40cc7ec83a10b7d13ae35e8dc089330cdc19a8061000a18fc3e284510f3a0ab45d2412980820922030c33500c204a4318900c82570a9c31d98732b9504a603082ad066a04a47468061008204ac59d9243201211b480a412b8252018419b833508a20ca47f086bd045e001431184211d1a01042da8b3b2486402480a8ccf308a286cacc88c28253018408d903b055a4ada030c061272e0cd403084892021018619a806101eb111480440a3883e4b52030c3351e6e03d47e78e8d00560cdc22883291fc21af400283131d9201841d280950b6a028c09497bc814711b4051412981ee02542da86250056254c560908f1436230c3cb81cb24a60426a0595ea81eb0cd474682c11f72098c0514061866a3cdc746802b066e11441948fe10d7a34ec69f80050b6a0c4c2168ec900c2565c9859427202a514c23484792015018646188cd111e20d417d800f02524c44095941701ea03dc4324005866a001403080a3a02a4d148084061866a001469e80610526028c74689c30b32042424c95ca82130cd4002833708a201840518e8d23be40242da8f370066042421b846501ab2fe406a808a82130cd40028313066e114403083291fc208bc35e80a31d1a0b047dc85d723be402420e85b51186232449189390c8214d4269945281470b041318fb8800b0184149833505362cecc5282c1000a3eec79c96d924be408c2cc95cb0932098c747400580c20b0414998a505360cdc19a84510652001435e80a2800b01841608293314a0cd414d8329000a028e7998fb52db2497c7f785992b961264046c2631d11001603082c105260cdc19a84510f3a0a6c2da8329062604240178ec9000a04b404682631e5d023616098a5167611446e1804124be028c16185990b36098cae58fc32ffe3efc9ad964509c62f1c3328105011904b6379936f12e5001619b833508a20c4c084802f1d920184160829316761e742da832906c604b4b6c925f1f8a412c2cc859b2b965ffc00285e1205a13ac7544a03929e232c4ad44eb9f2e5f7470640058526572c1cf80a308a216d40028f9729ca13ac3119032825b0cd414d810f9e7e4d1479e41098536018414983350212043caf696d91ccd043ec5283351d363cfc087903b25121264ac3410980c20b041498b3b066e0cd4228879d05360ca4189812d1cce3cbc01d89c30bae16642cd81090a67046c81d41098526629414797ff000a3cecb2284e309d21994084932e800b107414985b50de625244a79555119600144ad412d883a01841608293314a2cec19b833508a21e742da83290626497c05185990b360a3c1cf97ff09323a142eb812d09d6188c3188e9289d710742998cf8825b1144b928e950de604b4aaa894889330cd40879611034a53840ec8ffc80c30cd45448293066e11442da832906262cecb6c925f1406165c2cc859b00c208b414b862520123f8420e86bd18f63a346678ec9202612644b988c31192248c49c85b50bfa534a24cd00908da1074312822d08a2) (ReplayFast.packedGroup 6 0x12640c28521051a4b8c20e8329246e001419b8c250b7e479423284d1118606f2290c2a9030a134c8ce800506520aa4036828d0526134c24c81850c8242dc35e8005024a16d408d8665012a189400280310a4119960028031083a4c2c461982100964afa320c03121e643fc84e930b23da2fecc6188c3119a06e4a539253106a22a4af5938105e5061624c828d09a60a4c0028329062606142da879d0c823c1c7b58031037e5372320c79d052619947ad86411ea919963ce85b5006206fc8f7909f0cbb17f42c892b2830b134c15490e109320a3415484d3000a0ca4189865d24723db409283a11bb22254465818518491976895864d837e00c409286bd07424b7c0aa4499851a0ca415484d3052600ec0028337062602bc1178125093219348758fb1074200c40df81551086494c4478e31261d1936092864d219a3d8c01a930b037e56fa326cfa7024a00c40df8da128be055224ccf87230646ac85e80312616025420e88c3119a204c41a804b11560bca0b5c4d3051a08cc14982a9000a0ca419b833506264a24150849902d5190635e803505ae119461245e5a23e3db404b81bf0fd9164e7838bf3237914862df933722ea015c83a416bb04e107401a85210b724a1c46188cd1192231c929888f24b2212441a89392562164c7c090f9233a464485b94d92a724bbca9e81250d7a3764ae194d31ee64acca58809712420e9c10a81530e2e1fd40b5892a8b274a1c4648939119a20d442488c3111e00d42c28f6b1aa6428a2c2c5b9024a1af4a774521815e467c87192111f4e0e845fd4499a8a6106c01a84ff1c9246ccc27973d015d106e88391cf23722fcc862428d89a631ec1468bf9082e10542df841b007608ec2cc82a9066e57b459d9585229e4d6400283290a42043c08d903b051e2c54045839f08ca16142a9872b09323e948e6882530ce4842290c28d05523d1a146cbf9072600ec11d859b1676453c9ac8337066a4e5c14684c50236020c02d932f05c662bc9f287eb0a4261bc5708ba7175a2ebc37a8a2e851b2fe420a839307fa16fc20d803b0476166403680050652043c08d903b051a0a3c3e3945105aa069458281bb17362e849638ba28837106c59d8337066a514c5ce441b967657b401d82a9000a0ca419b83130b7e106c08d8592883745ec8cd90f9233e46748c3822f0d7a106a2dfc03b00be4aea2c9c4651be225f2298c5312399151e88391cf22f6473435e929a8a630a5c862449985363e747b596831f4d11ee77b8ee726be3b0a154c2af05510fa60d48aca85cb01f452342a987d2275c00a85c705520b9432f862d0cc21a0cc5286950dde55dc40187f087d3132c17242d796d6097208ed7b11441001608e80050552171c97c82af002a0e4c16f838f05ca1aac085957d286a0b2a154c2a9105d06c62e382af003f18bcaa24005888a0cdc19a8451000a0ca47f886bd023a0e4c5fc8e9d00c2414480b838f0e660c4c812967105ee4ad400f904d09e61d3c3b0903f2ce2409482885b11ab6405c7f881b105260ab41508fdb074211ec81a930710ee509a0d8d67120a216c46ad90171fe20b7c1f4847b0362165c2d0980d047614ec16b447b8a725be4a0441b1a04a3a7481a94271186494c0d843e99ab601041a5d2890b3638fc08b81d90a8d0bde2d8849884af553c082942a8363586416082571fb60ad41d0809d0e61047608e8337066a0014030847b05ee114482885b11d3a405c1948ff1251236f43188597204a59c481a802f04c63f1c1608fdb0742027431484371186494c0d8827b067e0ad412b42f7888a001408e83351e820184828847b1d3a0bdc150828b2c310bde19a811d08f601840029671204a3a74015833708a241441948ff1202e0c4c17b833f0362230c1a542f788a2409401582f7069709740ce8e490aee413217bc39b202e3fc47ed83a108a2230c44795a1207e0a549299307206a2334458840507d20fac0d981c50f1e2dfc82641b1911e098c17b8fc705823f6a08ec11d098e1c2a08ec2af314a20bc99d85c7066a04740f2834b05c9047619a832900c211ec2e3933b055e4be400a801700320124417811d066e62940d885930a620d2e265957d238e0d2c34a86ee8a634c0c7338f371e663cc41d085308b274d3ca9094588a635ebc52444998f3e13e409641b18d561984401968e823b62942328e9105ca1aac08e810b0d2a576ca2e865d07361bbc2f9926b069e084433091c703ca14c40d893e32a9111ee2698005066a559c82340a3a55e0a9cb0a406180c248bc03086a70b820e4c1c782af105e028c9ab870b2afa1bba051c6a72e3e0f0c3774061a68a001419a9046803f392495a4005866e0cd422883130b6a0014030879d0146007c2df842d093200cc76485fd08f6192c4998931119624e421b86ed08ca1ccc2c985c10c3219049a885e50bce132c326808b0aee40aa2c9c337066a11442df8499006601843ce800508f6192c49988cb0626007c2fe8ec90b26134c2bb95d72b2e3a622c9c337066a11442da85bf093200cc030879d000a11ec3258933119610dc2328313003e17f421680a330da5954acb8e9702364a34a36447b866e0cd4228831300c2028c002832908f63fac31d810f1fa911ee33285bf093200cc216801f066e0cd422880610f3a16d4189847b0b261ccc1c986ed17f2253c748957088f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b446188c724a64ac471683ac85f7010462a41b79e0a16dc0208cf508ca0494189937f09f63c9c7918ded1186223c17d86b5036e0a4c14b954f1d7e56c412b82c303fe14420dbc1b72ffe149427141b7855a2e1a0afce83037e0a6c2228f050e9e3afc2db8779211e3c9c04b95531e2902662328005024604940b58329066e0cd4189815f08a60fc478e80991d0600c40df8155108a232498584451e0902660b5833719e633dc0028123024a0c4c1b184db05f6225c46688fb297a026475f92af0b9a57c47824099824a0bec4488879112a211c14b8625171e09e40a98155036e026410989ac89b7048c0b58337073e0e840518ebe87e30cd419b816b08a6048c00283130b6a1e741f683f088a71114b9243f18f3a16d419b816b0652057c2328123000a0c4c78386f31292253c44788cb163e06f41cf845307e239ca229c16b014636f475943f1a3be39aa1f6c031037e47ba1d6c1291e29048e0b582a9000a0ca419b83130cea0fc40918ec322e20eb42328445015e3b1401a84ff0cca0b5cb6c859105262b021d6c16b0652048c19b82a922e23b0c1f88675015e0014189981f1d8a1994b6c92bd0526630c756412386520cdc05783f102460aa433a85c108ca607c229879d0ebe0fb41d691150bce185c60184cb00fe2862229c465303e19d40b5832921f211e4b0243ed80fa048e2228123000a00b41f8867506520cdc05790f325222a540df8f66824700141948337015e0fc433a831306c6048c1f6845308f243e2229cd971b3213fc01685b50872230c92b85f721ea014c22794c10ce2163c2ee96ef05ae1e5c3c8960e87db00141948337015e13fc01683f10b6a10e446188f30246136c46392b1119224e492b867506261e749b882d70e6616442c783ed2982444c4128f692db20a4c6238dcf179a1a2c8889117189653921f6c313000a0ca419b80af07e21e749b887330cea05462e085e708ea1862091c329000a19d40918151037e0eb49488f6a875b4d1433a4151865243e41948337015e001427f8675090e31fa091c503000a00b41f886750bee0ca419b80af06260d8c09190f906520cdc057800509fe0fc42da831326fe047c0168439119a212494286750ec643dc991852d098a310a091c5b509fe4dfc091815108722334424928511621e749b882d70e2a52742c886b9120a240c45289552d9e1d0462387fb052e0eb41f643f18cea17dc1948337015e05ac1548005066a0c4c1b190ff1d9e36b46d8802d2256359c23c8763221a5b1c88d85b909fe10e402988c3119a495c42485d908a6140c1f8801900823db443b954b224a17943e2912f03ca1e7c5aa45e59b5e20c499186af1885176627f858f0bba1764b7782d70fe61e4cb0743f185520ca41b18313000a0cdc05786750bee43fc0b58ecf005a44ac6b3910d08f25b1c88d805324860a4c1f8912f104213fc01685b90872233442490ff250a4dfc892811f30fe4a442f243f189fe16e421c88cd1162230c92b879f0386244c9b882d702a20fc42c786b70ff629cc2294821a52221da33ac329055219d44108445065219d443385772251219e1948337015e219c0b582a9000a0c4c5488ec50cca045c76280af0f3a59fc48b8eac8ccb13fc3ce86650cba39b2548c3290cea2a446724acb83662ac61568e3e952b1e742da8f6705365374510909f021e4412548c00506520cdc05788670f3a19d42bb8a9104c64192548c2c12146245e14b98c290cf0ca433a857721f119d61948337015e0aa400287c50cea245c87d84fd194919d615483370f8a0ca405780050cea44bc3ce8445194a13fc884467586520cdc05782a90f8a001427e879f19490eaec3f80232fe9036e27f86bd0a6a1e44a6987f3111e4d9438b8be102de4d7c1098b1f032e161420e82bb1de6036c0c783ab1096219ca8042bba6be2f84109888f163e065c9b286bd024a08bc27f8035083a036c1d586251246013439585d11379013602680991025036e38b83f902de04941178035083a229c45488a5113625640fd8937292a593c06d85d10d1a188415d8674915b22b458f4a47911e2c7a510c29b0c46025c9709423305927f6c0f917e93af0a5c1d0809d04f1030e94388c91272233442488c3111e13fc09286bd26ca2c7c2c294d322aa14d48d387f304261e6c0618e3b0895161627f858492fb1e7435e86f31292252c44792b1163e0f3c325492b824a08bc44b801326ca014c19f870922e92486153839f2b96166495748ab9aee2c1415090e480df212441a814d002601bc05d4877a1fe06fc7b648678ba252ba412c29b034110fe27e882506261e6c8f78b4721e63d9c762829b00fa10fa004c22f23aa47bc35e8009005a1bcc7818ef91e0224e478386231d6616542eb82c11d49219643281c303823e0a432d63f234120ce35e9384904b00c4412482f9a32162a412c02d006a39ca3d5cf3b037e19e633c8c488ec32714c1a474f8b6e27f2398c2e70a8a0b2a395c86712be593a332ce6d05363b3a320c5b50b7246022a2c2a105d11486c1396ef233d0f168da90bf078a3e22268c21718451266c26963709f6482a146c1c3037e3eaa0d0c79d0b6a47720b5c445051a08cc944816a830b06842a294cf244d05ae0b5849909a600ec19b8335030a046cc1a800717f2020c81d932f082a4bf42a294cf09491266150828c830b) (ReplayFast.packedGroup 6 0xc4c02a8103040602040a382bb02a2121c6ed80dd22f50546189833706520014154816b02461af408182030012020402a814702a206cc0fd82fb2db20a4c12685c10b6a00b4092822f02be4d3430d85cf20ee076215dc313066e0ca400282a902d6048c35e8103040600240408055028e05440d981fb05f65b64149824d0b6a00b4092822f08ca01d40af861b0b9e076626581d8849b1ccc3b193ff0a4107ee6868f7d1efe11a406e41d980820bec066808f014a3dcc58a92e682bf040c0028009010201540a38151040617040d985b502460c4c30c86170e661d8c26594d31f020aec4a4415188f20762040c103040601540d985b502461af40028009005a049419b83350626057c1d28151111e4d9419f82030b8200b4092822f049a02040fd43a5824a1ccc3b194530db6054a040c4cb005a0204916882b28a621140a9415f908625240a9897902bd0aee0168125045e223c62c81fa849b3df49108f7e83f701040fd408181e6132c9a1861b20ee119404041fb819a53b404780a52f522c5483b881283b34a447c04103888a001419b8335020613f40afd4530aee2bf2081c055036616d409186bd00120014189810308ca07347be815f22f618948bf8005001200b40918125045e18c42399177162a45d404e96948207048c35e8005001200b40b5831302063b240e696d70aee507a081c313066e0ca400282a902d6048c0048055036607647be815f22f618948bf85b502461af40028009005a0494117863122ee108404e810320ea168c9e1892b22f2140cb5341d98b6a1af401081cd22fe45d40af841f0baa54044a489790a8e15dc8be41cd8d7a00b476480dd1bba15dc6ed415f9efa0bec85940dd8b6a1af401682d7037a5bbc3cb879111860aec462405580aa189406e815f04064a447be415f888a16d402a862501ba048c35e8005001200b4092822f062609cc7be917f008218c48bb8421013a040c83a892b12a221b44bc85cf22fa49ac15682568207108404e946481bb16d409186bd000a0024016822f0626107427f8ec9119e4d7c421884708ca11b4491894f0b9e534c399816d0133466c2bb91a080ab16d40918005024a0c4c02a809189fe1cf202ac005001200b40918125062601540aa8843111e2c7c1cf84451efa028c8594055800a0cdc19a84fd09ee111457e917b04e63df48599179255e59fc17d82a70b32166c0af4009800a048c092816b05520cdc189836300aa607c04c80091dee335c66986411dce13fc06e826d012239c417d81b30e79024627f8035083a1af409285fd2616455439e87970f22230c4648213036a223c49c9365163e534c0b794070e2e229c45488a5113607ec49b83450122188412640dd82d60154c0f80091dce026419b8ef7000a00d418981230d7a3b2427f841d055219046698cd7024a08bc1b18eb10c4a4a1c8aa873d11862324463821324a6223c491893925624d9458f86f329a605bc1d383a50f2e040c0e69821258257ac06e8f4d1379040e38d885b10ae226c49385db0689036e265861b0205002604c8055303e0014091812502d60cdc189800901b604ac0ec40dbb03e0c4c35e879d01b600d427f8a030a69036e3ce86bd024a3acc4bd83a117e655444568ef91ce606cc094400981320154c0f8005024604940b582a906520cdc19a831301b61f140ec85b50f3a0fc48ea80091dfe10fe0f2843e87e306cc17d934083b33c1479385b70fbd036e0b5833701b604ae2bb8f2281b7026402a981f024605ac0028337066a0c4c35e85b50f3a036c4a486f309fe5c9477e82732aa604ac0ec80a3255e0a9cb3f89cd0b32057e9b68bc682573be45108e7281b7026402a981f024605ac0028313111e23cc58f839f0146036c739953507e23bea06dc79d0d7a13fc29a85fd23aa252c1e792b11b9e39dc30695530a5e606473c409980aa607c091816b0552001419b8f2d1dea3c0c06d8ebd0132233c42288c9250d036e19b82a902d63cb40028055303e3c0c27f85b902461af46778ef5066a0c4c1d0864d163e3a0444a888f0082211c4a488cf0a6a534c0d983e70e662fcc78980a527560334265861b024d0156091816b0552001419b846500aa3cb477a80db1d7a0e8458f8895119606f42228f0281b70aa40b580551dea11940028329066e0cd404c8445111102660d981bf05f63a0202ac445066e05ac04c8ef70b6a048c35e8cd319ae1194117800506520cd418983631dce11ecafe841d09fe06f45f083ad0e66230c46688c9118a084c3cb925911e6212449c80db0bee170493c94bd1dda01540958eb10c4a248c2e784c50c2904ae0b58123066e3bdc35e80051dce00d41898ec91de24af4aa98e71168a3baa04cc465024605ac00283130132057c35e85b50f3a0eb409584451ce606fc14d83ed07de13f47598eff07e3554c5108ef882570c4c002846502be048c35e879d075a05ac09581b3088a07621d6c03509fe0b5a0ecc2fb1d6625ec5f981291df104ae0af879d01321194091816b000a0c4c9af8dbd04e600240958eb312f606de1d088ac8257010419492af054e59fc05182fb0b32553c1dd81d9243a4db43f3939080131e742da812302d60aa4002832906263bfc27e8f071d664af4095800882bf02642328005024604940b58329066e0cd4189815f09b636f42328f050b6e06dc0d982fb1d7e)) (q (ReplayFast.packedGroup 6 0x48e4069414d809a048c154839f0742043e05190ca8123010405986bd005a0494421894902aa1bcc0d983e705f6432c2c992392755015609180570d7a01340028009005a049411782a9066e0c4c222958500aa043c0df809123ae054432681552196210c92b814d236a107c02985d52a6e2a9449184a70926499c8de4151855201541898005024600240268057088a0cdcac28091239a15dc8e9414d800a01340df8057001200b40918125045e0aa4189864d10660554865833f108a53a438491bd2116108404b8051103d024608781bf024a0242087c6bd005a04947d68f9509fe11b417b937f087204b40dd88c30f324f74523405585520cdc22295850246015c35e804d02d6001419a83130f3a015405095df075a3e3a050c79d037e0a6c1f683ef1442475424c98352372554c8624055809a015c3ce82a9066e1114ac2812302d6001419a8313014201540df829b07da0fbc51091d526a658948649553237501563ce86bd024a3e4c1d687df00aa4752050c04d00ae1e741548337088a561409186bd0012001418980a1021e04b47ad8f0709fa15dc7c8412d88da0eb2087c79d005a04940df829b2a6a0fb41f791d509fa430c863810f14424302087c6bd045e14e406e83c5021e140cc3f84e300461694252410f8baa107c40b94c3011e206449284a481bb14341d540a1888a03740504103925a5f0a06ec00500ae01343ce8123037e47540048329021e0b041318a2121050286026805705520cdc222958502460014004833506260d8c05084ff00120b041318f4a81431e7435e802d024a08bc8f78c510de604b481081811292252c6898d0f111e4ac49b28b1f07460f3c0508f8d2aa63e2c21086232f86248c3478f4d0ba6175ca9d40a191e61af4117842309ba52f4297860d1f16188cbe189230d1e3d342eb88a080af00140048123024a0aa419b83130142037402b844524323ec48ed958508da28aca954057a68a015a06ec2ad066e0284154811701ba2b2c02b94e3008200140048123024a0c4c067809f23b6398cb6c925f243256142cd846d26fe13d427d9209178e485a06ec117009a048c19b80a105520bec87583a1159601040048329019a0344a7a8a1c81730a5c14d8f628143040c02b804d000a0024016812305520cdc19a80b901ba010415680cf01a202842c181e08207045c19b80050552048c004804d066a015c016857701bb1f1414681e501ba1e845aa40dd9f560a6c45540b98aee015a040c57703c9015e19b8057088a473a02bc2a9066e4844216800902d60cdc02b846524e25ba4037c5c111cd015e1b18335066e00140918009009a015c2db8125062601bc9bf81bf25223e9a037c06f06c60cd419b8005024600240268057085a04941178499306a051cc2288c3119a020441a90e3257a554c7d391f5053602e2037c00706c60cd419b80050246002402680570b6e10b4016812506262b4c24c983500de47d4aa990e30102210c0a681bf136646ca040d2531b424a448d9406f800a048c09283130b6e2b4c1b18335066e00240268057005a611446188cd24a621244eb814d21c606fc95e91b280af10b418980571c1a1264003806f23ea6114461925313ae438c1608263212d01be21698352aa6438c14b89b30e9e3e9a02bc5b7005a04949bf8439036606fc4618fa724a6010417d90e313ae09248fa404d866e01348cf804d066e015c8d48445230610740028009005a048c092822f2b2e230c0378f8700820ab4040918f00a6204c04782348103013419b800900ae46a4040826320fd02060268337001211148c180572352565c461888f02460c4c384833f05f24f8c8cb406f866e0134222918300ae0aa48d5816b289e16dc0028123024a0c4c51585772349015e19b804d268a467a02ac5772c95013618980050246002402684450552190402a8081020645fc0a88313000a048c004804d088a0aa43208055010245ec18980050246002402684450552190402a808122ea01bc081917f0b821af4016812506521d8c08790b30c4a025402b9075090e4d32037c313000a048c004804d088a0aa432080550102040c8bf85c101ba1af40168125045e0cdc19a91770842188c04b806f10da173c0af917500a62a946da945282bf111418980050246002402682a90c820154040810322fe054623c917a82070374189800502d6048c004804d088a0aa4320805501021af4092822f06520cdc19a917b0c8200b4189810322ee1084311809728ca01bc83a88e910da54e42ea84a70f0645d2081c641016600b4081917508e615dc3e2843f22f9040e20f80530baa043cb7290b281bb01542228313000a048c004804d0552190404081c122fa15dc8bd40818d7a00b409284ff261617f48aa873d118623243cb888f12724d9458f94d3039a107423680752c9e6084a404055888a013409182a912860012026c2a900aa3e146de82a900aa3e146f18de702461af40028009005a0494117816b06264604320841d09fe02048d39777025a25cc9af8be12dde1fcc46181b30306060439a888f05f62c7caad90bb032e013496d86270ba22642040c2a900aa46047c28de70012048c00283130bee4af485d808108d2467423c918c810313fc20e86bd005a0494117935f17c206f4b7782d70306230c3f9888f009a4d9458f81970e5501560048123000a) (q (ReplayFast.packedGroup 6 0x984683411385e209846bc4103820609c43f187e90f7e0bc41ff840108060ab41508d0b1a0634a46968d010f3a0e845e44103854203741398cc10206044c0938b9729fe3732093c3fd17f1044e01d8293022636346df8e5f1bc24b843ce892d3186494c6ab8da119fa36aa089c0330526100c1fe810f1af636443ce811b05ce1a2c3258933119610dc23284671be23602087c11b0c4a0bc42eb8033083a08ac1ff840108060ff4173868b0c9212a450d892d0d6a119423392532c7a37c4089410384e600cc06e8cc10fc61fa43df8293083a0bc41158103021e049c6758ccd19ea33542eb862531862b0446f8cc9000e337435a86bb297e3382093c03305260ffc1fe81231b1a36fc72f8de10f3a537456081b305c9048e13182f0821f0bc472d826319dd040e66082f101e6043c08182631cb5040e01982f104c6363472f986b1bc1037613982f104821fa43f7820f0fc610041fe810301ba629414982af0542001c35894cb1766121c39887572e724b7407987bf0bce043c09381231af635e46c8879d1585049e20083fd1b9a385c2348ab8824716dc1788051006610741ff8401012a0bcca1997bd105a047c234925302270c446ea8da11b3d043e0198ccd19de33542db93ae82074a4420083fd02060416004839482070bc4683825f198903769a2800681a7170c50889ef0991030e3fe944081470c64a6940918012059a03ac0092601015e00494cd00325602026cbf9082a5142008d7a500fa01fc50a4009888a0014008805505524d148e6400580ae01340028009005a048c18985b909fe01d4048807f18a10246189800502460024016804d00ae01d427f812501222254423807f02a502460268057055205ac02a85c1002210b4189800502460024016807508ca13fc2dc8125163e0f4c0aa8847129e534c39986190bce4d148f4407589fe16e4a78401180ae0014048894f11961114943805500ea1a2c9d98313000a048c026801100ad02461898123009a015c02a80750d1616d43ce86bd0de61bb4399922d088a015c00284ff0626048c026801180aa170403a868b00220cdc19a90c5257a0242050c4871bf100463ce85b50d7a0a5c1d08625163e13ac448894910f21bb413c8733002218542e789d480eb015c0268123062601d414b862509d6040a03ac313000a048c02b85b5009a1e74222807509fe25f48ea407580ea01541898335066e0014091804d00ae4af49a280918b6a02847c7407584e60c4c0028123001200b40268057021e16d41548337066a431c03a8f5b2a6a288405090c3218214e4048856f0af25a2c8c4940881230cd4b558c69030a15ec1084075a52201560918057009a0014004802d0626015403a85b50f3a030c0518091159647ba051c79d0b6a1af414b83a10c4a2c7c2758891125a252443c86470dda09e42fc801113a9024602a82ad0146024400280570626002409186bd009a01d43ce80c3025a00b408790c701a606cc13980550082553c068925f04c6165c82d926b0209034e051800500ae13dc06e80910626002409186bd009a01d43ce80c3025a09cc016810f00aa010409390c3218e04a4156954f01a2034c04f925f0b36041408985108253015415680a30122001402b84f70626002409186bd009a01d43ce80c3025a430c1398055008204a410582568253015406e809106260014004805702461af402680750f3a030c096827300822f1c2cd823a824f1e7414b81b68147001402b84f701ba0244189800902461af402680750f3a030c096827300aa0ca419a82fb2cfe028c15392af043e06944e6859d0b2e51bc07382630daa2f1c935908481bb024418980050012015c09186bd009a01d43ce80c3025a09cc016810f00aa0aa41948337066a472406e9835024e06cc0e981292cfe028c153921d0b3a57dc07387e70dc904a68628531036d049e17d81290a62106a06ec79d0b6a3c1c8f790c503660bea061c0c3062600140918009005a013402b8075021e024406e91ca821f1e742da84fd038647ba061c04d00ae01d43ce85b500aa02cc09182a9000a0c4c1b180c323a90376048804d00ae01d402a80410246001413991d101ba2c7c44789491706470c156834a81bb024402a804d02460e7c1d080a3219102466de805480eb01546de80550082015c004812302d60aa40028337066a0c4cac2809109fe01d404780dd163e2254447884711962524467897329a606cc72d873301a6049c06640dd80aa048c02b86bd009a0024154800506260e7c1d080a321ce11b409683d326bd01d602b800509fe0134004802d0246049411782a906260374087805100ea223c9b28b1f067e0e8449090d30e12417a03ac4ff005a210c461815300ea06f2087c41d024a08bc409881f10862524449858481bb107402984692d11024615483372b0a015409180570d7a08bc002833523ae47340a68b1f112a224c04891d30cae043c0a880a501ba57a48da861f0baa107c2ca4151800a00240168123024a08bc15491bd0842208c028805321164f8c8da410f866a0cdc154865700ae00148e98123029a2c7c44a88d700124734008808f02a2074c08791b50baa54dc4ea861f092653948de410f85520ca406e850d237a271404e83bb021d054602080b302a102460028057024601540a68b1f111e0aa419b9585009a0024189809082a3) (ReplayFast.packedGroup 6 0x457c2c085770ece4b949a34699b12a1a62049c095012e024a34cc21f022e0d8c14385770b02132c1b183c32e921c94c198766843f132c10f81170d321a741b185c10d6e0df4625897104620cbc99f985c8d3b1a6408b83632e9203ec35b820b0d391ade07d8f212d561abe19792d68d3b0a8410f83630b3608cc2e5909b06fa531ca4485028d33045c1b1974901f63c84c0796aa8ba756bc606445da916140a123c5df0232091a22dc6a5023616ec3178d31121e12c4401928d0ba635043bf833e8697117422d834b034a4bca349c9972d4a573a07fc21d01fd1a2697582e688bb0ff422e467580ca0da2338d8ab134519961f080608cbb111c0b489848caf0ff4aa646478996191c32b8a9f17ba0e14c2888bb1282131c5e8939d09822f6a32bc2cf042d193633693e0842f131c3268647042e0e14570421789824fec32e821b042e195c53f894700ca22fc4e88af28cbb31fc4cc88bb12824e74649465795b24e74576450b843605c4906884b109e240c45c87cb0a15193632384c709962eb43fe8a9316ba22ec4a08b93273a13045d3464983b22d2a323c69518d91906167828689a31fecbfd84d088a7160c229463780ca05820cbc197075118ce97a845113ba3a62152c6ab099a0a9497595dc8c4f08141f840db951e2e8c3d98a2c800f001c06d40d3800e034a310c00711190136003804c8c33001c80e4613800e1a4a2fec0070d3917e6003878c8bd7001c30944e5800e1392159c007056517960039390890b001c24245db800e22ba1a3c007068d176600390de8693001c1a445d3800e3d422e8c0070d8d16760038be68b2b001c61540ab800e02aa1d9c0070765164e0038f10804b001c0124591800e29320e8c00703a115ee003942a8af3001cba34291800e0a422acc0073161075e00381d68a8f001ca6f4543800e1a2229ac00720d914c600395428a43001cb5a4515800e2c1a289c0072eb514460038adc8a0f001c58e4503800e626209bc007026d13ae003987889bb001caab44db800e5932264c0070c6512ae00391c68953001cb11449b800e61ea249c00730e111ee00394ac88f3001cbcf4453800e145221fc0070e0d10e600396348847001cb09441b800e5a7a201c00727cd100600394ea87ff001c98f43fd800e37421f8c00728a10fb60038b2687a7001c2f543cf800e13221e5c0070a850f160038d1c8777001cc0243ad800e5c221d5c0072ba90e9e003976c874b001cbd643a3800e5e8a1a5c0072ee10cfe00395e68273001c09c4337800e4bf219ac0070e990ca600389e88623001c93e42fb800e49ba17cc00724c10bde00387f08423001c10842f3800e59ba178c00927950b9600390b085c75e04004929e82d713ec0b542d7a6460aee00396992f5903c6003964d004603c2154c3cb00c10a9e10c93f8851b04ec9a7420d84360832139cac307a62ad2138c257015e0c9c7f18e8908da3fba12bc31b063a1142126c00713fd092603c8ace848b08641098065144508ee1f0814500c108d61e38ac8845f085c567420f8df61c0c2d541fb836605840ec8df506d211420ecc1b303b22b84c478aaa83b305140a38c0683a7049418b8778839b001c23995ff095e070c31b85150a2616044e941c3895e2b520ddc0070a1a26e20dbc3270f3a19720c2c6c91b49056e004949f047904b6004833c81eb00249db406181ea00160028e8d09a64042002c42d00da0014232846908da402c808901508f230bc031815a800b001480b85b7025a3cdc4a988c72562233441a88c324b2495c0c2802f1a7634fc030900d0c46025ca9c953d1702373c24d908f01b219b407b87f50ab206643ba81cb10ae2174475890b104e249c4a095cf271a141ca61869880c3001480b85b7025a3cdc4a988c72562233441a88c324ae494c0c2802f092201847dc82c11f9e57ac96082f3304a0ad406b866f09561fd4b1382bf20164aa4a9b8b2880c3001480b85b7025a3cdc4a988c72562230c92b9253030a107469d8d3f0456098c80a825f1fea024403082a126523f3c00a86252bd64b04a9998251626091433787770fea402c491925d0e322072096d291202a0ab4081812c830b001480b8293030a0b045449291020604b480a418585263ee413190150122097c7fa418380da0a1a0c0c00727d105ae27c845082bf25c44b1415b88ca11b4234901524e6402a0a9ca8f00fe2e420a8c0070d4a00920a6c0070d4a55ca094c5c7003d001600295671d190016094901522c240241578005025b09947fa4129855e1a9c8f28e8d0b76263c0948ff5165e097c7dc4129855e0014804412785be1a5417140b9817243ac14a8fb0800b00149e5412182421e92091c219274651ea089d6ad1739043e35197328207002497f40519afa574a003c103000e491c028410380920142003c05108fe001a06ec9ed2dee29e202ac5b70532056ca58405180a20abcc524051b14a0374139841d05e208ac1498103021e01546f08e5b19d616dc0178051055a0a845c48d251b1a36ac04a8d77018206cc0df881b1aae047c022833b02c9015608780dd02260154a62411395fe048c668410f8206037413992e5171256dc15082ad021e36346928de11cb6355c6d580332e79043e156803b05420a4c2d981270066044c094810f1bc904a6178812904c23652094caff1b9a5cf469c412785e2)))) (q (q (ReplayFast.packedGroup 6 0xc66d84891bf1000e015806f0b6a000c232857508ee37bc20f94e70baa099402988d91b7621fc15080091ba635fc6d0822d0c4a0254a998d9d10d6004c1cf86b5023e0c3a23bc4731bf1000e2328001000611dc23f848708e612247018def1bfe336ca73826511b236ec43f800904c635ac16091f71ac635fa23bc003167637e2001c465000200cc00f800305f6392c70784718dca1b5217dc01f08ca01bc019800105f6386437d844d89f20e962bb8e5485f700cc36a88c31192495c48c94e70aee5f647084003803e00cc23280010006121c2448e151cba33b436a92d30d8d000e001846500de16e4bf585750ae20544bf88e230a7212ec64b4151897605362ba8c92803f000c232806f0b725fac239801f00de15d42b897f11c4614e42578c96803f01bc2dc97eb006600042ba857104ba23247258e2312325f4c2578e430a72325a001c46500de00cc9c780011c7a1b5446192570006382c2398e3280071194a7386c71c72122c671400180de4cec157800308ca007c0a685b902a2000401997eb098a4e3c70f862f274d000623285750ae6346c279938f09ae000401788f5198e206423b844f1a29054699d800302a2131c3858d091a3e121c2448d2704ca331a0a8c2af0006054431784c5274d0546355806f003e05342dc800308ca5fac01982af0cc21e3c38c8e251bae054412e88c324a6171c32f95470c3e361c14a930f00ca0e845828da3037e52120a8c2af00de000c00f814d0cc2434427f8d491c464cd499385290a1e15ac18584ab02c1007e001847f0b8a000c1578151003e388a0a8c48108e2119470785c5088615d42b9815129ce113c0298cec82a3234c47197e70b76362a0a6cdf900060abc24384891bfe336c13282f11b7504fe1d28547266a143c29d82f680074f4c001815100de0abc0d8849d2676344c09f8d430aee37ecbe688e511c223e448c8819029a37dc27784d6829b171c2308def0aea15cc0a694e7089a37fc2e788d0829b11846f78dfb05f6125c09a84e908c237bc2d587870c564f240a680391bfe11ac66d44978aea15cc2e784550096014c98e8cda85f715c417d8cdb007206cc2b1878f0cc50bee2cd85750ae611ac0298dff08aa1a942f091e11ad5000e0a8849d036201bc2dc80030e0e5fac27984f905f6037c71a84971c221186a5f850d0b4211842a79144892f119c2348e531ebe33a217dc57702a1000e99d806f055e12740a8813f19f6000c27c82fa8007000c17dc5771a4504a608d8cc6800715d42b885730006230c464925724b223cc48c8497092a135c2ae800b0b1a346c3c7845505f63452001c5b90aea15c421d8003092e3434472879f123204a20a8c49d27a64cec03781511bf216e4bf887071a3d14c60e28dd282a301bc99d93d3093a14c46fc8e0f1a3e16e4bf5846702a2391a298d3d31bf20abc037933b027e127468f85b90b8e1c1c2798e331aa21aac33086830f7214c224ec1b100de0abc99d8d1727a637cc09f8d49093a38942bb81b11c4512762b8819d09f2230c464925711e6246426b855f1c3e06cc24e8e090d8e00e466f449d8e3213e40ce88c311e6135c70f878f1c460bee33194be827f4f4c0d882af267601bc2b8813f05f637cc27f86131c4a12740ce46138aee388a2ddc6ab2e9d0bee037933b055e06c49e982fb0b6204fc38d85bb09fa184a2ddc2fb0b6204fc38d862d11ca5f9c2dd8d7e8c5b04fc17d85b10e3624642c286139bf617ae2bb8df88b77171c35595468b0b15c4be4413f85f6344c09f88c90c6a348c19ac5771a3d04fe355857111f2606468d8893108a24e427f80350df634548688d0d064e16146828d1f027e3dba17dc3351a4e16ec35293ef2fca1a0c31682fb1a3d0cd62f583350c2638a224ec49d1191184e35285bb27de5f94341862d05f6388a2f5c4ff09fa37fc6fd8df90b761a942f586130e965f943418328866b0cd42dc8706866b025c19a8dfe893b0704bf743358d4a16ec2ba85711aea4fbc341878f0c3e18b448f849d0e660cd44728dbb12720c942c5471b89fe1c1a38cc571033a13e4b654707af9a4a74a7b470388e6070e28681c28df7119c12e86e5a5a6539a36dc5271012395a094c5710ab9037e27c84ff1aa901be0378e6501be4cec69740df81be38bc0378e65055e01bc0948e6481bf037c0378e650db64f4c70346db8dca33dc06f806f1cca5f3447092590d56206446186c72b2e3874bea8e6081bf12ec2ba8571192e01bc732898313ed01be03786db01be38bc4df8e070c6234bc01986d5118e16dca748d93053203046f540df80de037c70385b72fd65f3c69788e3118e37b408b803f08a1037e06f86da80df1b6c232806f1cc211943818cf708da1bea381c46529221b6e70e86db08ca1c0c73084670df51c0e70e86db08ca479467b84690df7607c70346f380661b5236dc6db19ee1b962698e508db715d42b98053089e234c47186db1a5e5f3c3188e2e8db715d42b98053089e495c461802b0daa111470346d58b6e10da363c5750ae6014c234844e8d734ddc166958a86a30d5c1a880628d3b1f643e786b90d3a31ca0c4c07b054e4fd40c446b98aea1ade25f8c6a8d3b1a742ba84c118d51a762ba8c6b097631940f681f92862293a34ccaa705ea0df210fc11b0d2a20a434a821f09961a6426383c28d335d24392869906c6) (q (ReplayFast.packedGroup 6 0x5012083c1bf1bb5037e2de88e6814b15c40e287a10ac500d6000803519f602949c38d12819b4b9400040a59a3e02942698cc6814b347c00080cd0ba2349c0528d2b2b2e098c4618cff24ae496436397cf1a2a3b4468b40cd806a33ec31b803519f60cec00040a5800200d467d8097855e540a037c62f0bfa11f201ac001066a348c68f806f1a4e121c2e887570f1e17f469580a50ae213ec01a85b72de501be68f83351a4601bc68a80971a2613ec02e4097800211fc2e4406f9a3e0cd4691800108e601bc27884fb1a36344c364850d2716500a037c06f198e347c2398001012e02962e48d12812f11b463f406f9a3e0cd469180010ae635cc68984fb237e230c47984d91a36143464e405d88ce00e637295c080273104001c57d05ed0006222800300de004c08380010072344c6fd84fd007e350a01cc001020e004c001806f09f2037c01f8d22800300e4083801300ba00bc0d1803f0026017401c802f00de029408a81bd24b223cc06684d70346000403785750ae204a404b8e4b1c7a1c0c2868e2b2fce12543a38d8f0c3e4f0415195ca8253000472a8e431c6a012c3818e24822b017401c802f00de16e4461843a819b00040378e11012e3862052c00100de355404b8d5c80bb041c0098003000201bc2b88d131c0637ec3cd819b1be6029402e8915019901760018d1300de000470180131bf6066c6f980a50f36041c2b8805d019b15840d980410199017648d894f00de495c0008e03002637ec0cd8df30f3600e42ba857100ba37bc2578cb70a3232e202ec5750ae6014ca9b844f08aa37fc23285cf0b1e1bac399816c8073041c0098003000201bc2b8805d1a26380c6fd8cdb0f3600e40cd8df3014a51b45038def0366158448a925705f64cdc6b5403980ba336c0098dfb0006344c083806f09fa13bc6fc8d43007237da02ec107002601bc08a805d09f213cc06f97f119d238d401cd5190072016c02c81d480bb04540838013025233a402e803f1aa9017600080131caa041c0378571006a012c71280a5140e51b40d98e110df6394c245805d1ade0bec46c88d5109223e446798191b5238d42e0967f01ea2db2094c00100de04a401a809719e2134c7254129822a041c01f8d5109a6332a08ac06f0b72041c0098003000234ac6918cc709f223dcbe981a3122a246401a9257119210cc23297bf19fe0becbed4107820e045c0018128820f004c00183a5000601bc1e2810709f2045c6914107861e00bc03781a30096045408380971c4a073470884690d8e4b4c12e40978b72025a187c02f00de5fc418743c58006000408b8d2a874b045c68941bd88d21b1c96981bc861f045c0d1c06f0b72000c0008d2b1a46025e0d197d2802717ac2bb801300de025c673802f078a354418783a5271e06f471988c30a72495c95686c7095e383a1d2c46908da383c1d28e46878b339c01780011c9601bc1ff846508d211b47078e470bce5c8c71984f30096388c26184af022a0f121ffc06f271e5c8c71943c58a820ffa1d2c4af162615042bf83fc812f004c088809708ca17e2187c00100de392c6a88e23006a13fc0254097802601bc04b84f309fe38ccb918d50812f0004725801300de025c6a88035271e012c71986211c45025e088803e80975f3c94e895a80270cd4001c06f002616d4025809700665f4421d88c912325f4c0018e35014315dc71940038096025c03780130b6a1c1c00180a1061e184a050c0330b6a10ec46489192fa6230c92b87071c4a0284721430f8ae214e464f40a1838615dc70886c705f633a4ac78d6e812f025c0508df30096004c000806f0bd637ec3cd97d3123224c46f48d7f0c1a146465240a1809601bc00985752a72239448c97d30006607c6fd8571193e159c652879d1ba5012e001806f0096028418797f12876011c6fd430f8142004c001806f061e0e94c0f8df8874b13fc6a88135074a16d42ba857d089a48f471185392df20f12226c79d1bb50e9614d8dda861f607c6fc80332fa238ca050c57701410bee2ba85732c8d028604b804b00de004c2da80031bf6037c01997d11c6a02842698ce88143028401997eb086e389446181c324ae1b1c70840a188d211b47088e530d62139204bc003303d012e037800309f213bc27e8097009637dc9288d4c812f13e4bf680471bf1012e009806f0f36000c025981f000215cc6f78d430a1a55b428c8caa80971e6c2ba8571303e350c2988563122a495c92c804b2a7237ca025c1350096134c66d404b80a615d42b9953708aa37fc2f08d6b07861a7c35685148027000c0008013303e380a00fc0970aea15c4be3858480270004725806f0b72000c00080131c32007c71e81c31c561134383401f8002007c037401380de00040098e3d003f13cc26b88f9119206741d240138002004c2348cf1074a00040378571033a13e446489190abe06cc0e080391ab9004e000806f000615d42b885730aee39540ce84f91186232492b89190d8e113c2af8cf10096070408d94771ab9000e00080030026380c725848705f63972009c00108fe392a001c003090211fc2418e4719ce099403a8dc48007000c050800308ea121c707846500661b5446192570006122c24386c719cd000e23280031bfe00cc00f86d51c2a230c92b86c719da1224723400388ca000c019801f0daa0becbf088c28007) (ReplayFast.packedGroup 6 0x2e29c84b30b2500160c4800500163542002c005097e13040064005800a0532006c0390016573400280030ae2133425884af001a06f44ab8c9f10121c8c0bb83ca801b003400595cd0d3a06242b987471952066c0668b4c807300140a8401f8976324a006c00b001a390c0058001000618bc0d194a3000a00d40e08b4a801b392c005c005000600d40528033000215c401c800b001a07042af8915123223cc4648129261646fc21a8465003e02a470a875700dd007e0018e19038638f2006c003031200046a284731a9e017c6998ccb04c62c0c6ac400b806a029400181890002007c0058d59090e1d5c0378d5d2616041c461400b806a029401987d90faa15d42b881f303da07dc0fc85730382157c48a891d1232494c92b8849106a232436382fb261653dc21a85890b0e1154005800d282e02ec0aa814f020220ec41b8839109e4aa4451888128f60afc18b8321075209ec14e4039800a000c0c480a5006a355401c848900be384402e8e53022a495c22d88c32616395202fc4890b02000c00084af00be576c968961b08720e8cbfb877f0e0900e60c48d55000a000c0528035000233a401c81851c6a136447a88f9103223243638973261638447298e5508ea02a201ccce9031235540028003014a37240dd8e5308da00e412f8e111da235ba0ddc0010b960294216848700971d5c8534005814a001427d8e4309ea38d40258e110376007c72941bb814a001427d8e4309ea38d40258e110002160400180350066121c3ab85d10bfa073408a925711861b542348ce90e42046cb1e8514822b000436382fb19d212346b74005831202940008d551aa213b46a6804b1a8a007c6ac8005122a041e92b86c705f6332c2468d3280971c0c001401f814a16cc01a803308ce1b9421b4005800206240528d551aa210b42b885d10f1e158c0ef98068007000c0c48035014a00cc0008571000a38946a48e23038213ec2af8919119246fc98584351c5238ac23281ba800b000c0c48035014a00cc00097cd11ca496448c88c3000a041c0258435003e119408a81bb8eae1a942fe87e0822b029401a87070b66062472985851ab1041e2c1803500065f3492c88c30312029400081bb1aaa13b46a681071ab216ccacb97eb1996119423381151a89041e00180010ba2121c3ab81070bfa0a8c12e41bb80060294000857109f613d471a81bb1ca6174408380652e1e2d3a0ddc5830006029400085b32b2e37b4674846508ce384408ac50d2ac612dc0dd41078d9216042de85d1090e1d5cb28877f0a920e9c2879846800b062405280351c86354427d85848007062405280350aee00146a88e232f9a239447c80031c6613d426c4003806a5f3492c88c30aee159c2be853b0006391c3588106800714ec29e8577031235442be857f014a16ccacb8ded19ce119423383371c1e16546468002820f00d405297cd24b2230c01980010b7a176419f96f51c961b542329738800b00142b88c9e800b15dc01a80a5006600042ba8571000a388c08a8c97052612fc6568b4f230a15b40ea8cae800b06cc2b78189014a15dc0838005006a00043c787bb061e357414d8334820f041c01a4335831200d405280330aea3524bc28d5c861f062405280350aea15c405b8c970976320c217830f037e352491e8d5c861f15d46f3923d1bad09760c480a5006a35246ae85b72fd5000e29d85170005077e0c48035037e07146aa40cd806a1f640e081bf1c2203345c241d5806a02940198e4b1c46190c08a41cd831202946ae84fb1ca9062600085750ae2062425d81cd192d06260c4857104ba320a0e6d44d03bd06260e68141000215d42b982a30312130456f8c95061e4f04a26833302c20ce497592ab01d21a740ea8c34861f15d42608c9315be000436b87d503e615a42b38b4919361a54430869c83131f642ba81ed03f21f3c0c48adf142a12fca188ae68313050415180010dae1f540f981ed03ee07e40c48a59061e15a42b381611446298c19c886125d61a72187c57314b607340a0800103ee1f3c9e08333289a058419c92ab25d6291434e836f00a10a8e2ba857103da07dc0fc8c9715ca13040c48a5c839b05042b881ed03ee07e40e684bb0982097452e8ae50312320a12ed44d0002077e19d8160839b000419d81cc83ab0dbc6db41cd82c200040328341209e128a0dec51b113a14720d1c5c30f6a1aa432d40cd806a0294019846708e1007e6ae8e55003e38aa052c0a5019a000405fc4650b9102960668465006a00042f580bf1bfe16f435891e11ad602946f997cd11c2206417d92731bdd02966fd86b1000211943ec81ed03f21f3c6e981c50346029470141a38b7a18bc0378d310ea2279c3d7833e82db17a4352971c817f17ac6fd80cd006a1f640f681f90f9e05b47018dd3038a02963d0829b014a247448c8835126202fca18864a82db37e42f58dfb019a119401a80010b8605b466d802b08d637bc0548df32f9a23a447286ab106a24640d194ab1afe56ac6e941a38ae21e3c2988562815312bc05495ad08a505b6a8280cc825313c426c40cd806a0334222812902da15d42b884bb0336325a0b6cd430aea12ec0b68b48833715a40d3822303bd04a606684451a8600d4094819b1bf6070459f419b888a17aa0b6c1bf1ba504a622285eb019a15c411181df034e320a08ad7cd24fe))) (q (ReplayFast.packedGroup 6 0x3fd412a924128c60c4c228833d25c206843118e0503da58ea12ac4651fee492c80286d5118e16dc12282871d163cd40608fcd05823edc13184872005091614982af055a0a848028ff51e6a3f340fcc5b720cd07de110946e83e74fdc7ff41ed9b4e3fea0edc16108a1060612189690fae0d120bcc5e713b500163a284c90009052e0c0814b14f504564ec81928107020c08a8785055a020208ac08306c660dc358811524f608fc031835506fa5124183411596760d8c28f836301060cc43588355060e0d8cc1b974881070d8c0418115099600fc9209463067904561b192ab306e1ac40bc96ab008a540c0ff84cb1676189c1a88307022905e61b192ab306e0bd408ad8950a59020e1b192ab306e0ab408a808302f20bd4b4e411586c6011411896ab0d31020e15082ad29c6132c04182d106c60194031811504b21f94979835d14ee14fc914411585a2018c3598114839f4aac23185ef039d002e0ed9861001646220edc6a7238107560b8965c838f1ec43db82f68387115c07786870a6906f62ad8ae080f705c410c807b0b5106be426885110b220f40e3419383b606bc0de84cb144629f40c980790e662cfc04586070a5a628a0dec1af16a2064c5a681bd1446550453e41bd96a206f40d78193169a1c54399985f2d9e257c45f81c30d2a2cda0e1c1bd30a229f20dec1bd035d064e0d781c3166e076c59f8a7d0326132c8d78a22832706bc0ed8b3f16a218040e18b3714fa0e240c98b230e5e05f4399861b00fe23f412096411a8e2fe41c38ef28387076c59f81af03aa288c2658b51037a29f430081c312be21d403f826a83ab06bc0de80f303b62cfc0d78a7d00f607545a881c312ba214c41f81dfa8f607d4a1f41d583b62cfc0d78a7d03262c8c045860716960754770838d02c2169c74d41d585b660040b3419383b629f40d78717167e0ddc0c98b510c026154b678a2312be22fcc288b3703aa2cfc0d7837703262d4438b86012d9e09544aa4193835e05bc1fc84cb144626dc10c889f10960bac95481df0f9a1fec3f98b3716aa0b5416d8b0f160a035c15e80a104da09bc0c983bf1659077e0d784cb1446181c93b41db94fa06bc25d8b49098a2d4426386f5144507561698b0e8017280432886550b42002cafd41af96a629f40d784cb1446131459f807b03b62d5425f8b4901b2075459b87f7070a4ee20eac4bf1692132c51184c5167e29f403d8219254220ec46e81d50bee4e845a688372552077c16a8b0f240e07b20eac4cb1446131459f84bf169229f403d8219254220dc95480d903be076c5aa81d5166e0b548d88b0f03db5e6c59141d594fa1fdc9dc836303a9077e53e84cb1446131459f807b0432077a0edca7d0996288c2628b3f00f608640ed81df8a4e2d340b884cb144612fc2d48b4883b729f42658a23098a2cfc03d821903b6573425f8b49254220ec4278b3714fa132c5118b3f00f6083459187250d46022c94783871ddd076e53e84cb1446131459f807b043220242b38b4f169612fc5a492a11076241c358987d0d46562417b8b230e4624245a641af96a629f45a881af166e0e140ed8a2300f2077c59f84bb14462d443fe89a11691077e511807916a22cdc3fe8b5d117221c41c2941083b706bc59b87fd14fa2d7440a88ba83ab0dbc8af8b22835f29f411481af16aa5afc5a585a7163205841bf81d5169a149c34a8a23048a01e40ed84bb16924a8441d8837109e23ac3d6865d2b9d076e0458e9683ab29f411496bf16320dfc5a585a703aa131c59f860500fe09acb88818c83ab08a40d78b55169629f40b896bf16320dfc2d381611446091403c87ad10a220f49508b4909762cfc04586051d163a5c9a28e9a839b190ca0041218fea07344ac81210e7625b43eb960a839b1fd449f896b292d06be0d781d5160906be3fa864303b606bc4b689410399076e1f181da835f06bc5a586e903b7560c58c41af92de523c3bb87750aa62cb45a795cd0a4e06ba0eac2d925d6288c1c882cd14fa2c8ca2b8b0e839b5264ba68928838718043fc964f197a2c8c5a586e730022c620dec38b14f906ee13e82e8834757b414341898d021a1460d96730b8651120a5c14702962aa20c0c14702922c5a0b2c04506761c340328164817b0abc2428302812703cc04980bc8087178c2659738806f60443649656801b0ab497f86b100120ab4021867728c6132c84c8807001a00dc0314043808648cc9fb962082ef1e7441797c282db076c2a396b70a9d05ae1c6962e82a3608c031414f8c0e162a09bc7571396247c66185da820f03341d58023020e04da0a6c14507ae0182099d81b050d04a62de833f0c2d04569958258820f0b0c1444097a6761eec04b81e481a70ff472240cd858a5aba05dc6ff297100060008868809f000402740a980025922052c00124b90286000882680df00043ed405f8002249a02ec311030100e6099832c806b613424c816b20850036a63849a80171ebc06940058b7a0e8c2d540038eae2eca000c0012512000a000c5cb0001000e01a80a5031200142bb8039001a000c6a884f509b2017447a88f91c8e206446486c705f64c2c6738d6d1c96122c0b640038002000c002857f0016028201cc001000600142bf800b0aee38cc00184af000a31042be857f0a820ff421c84650aee062405297cb1aa1003600285771c1d) (q (ReplayFast.packedGroup 6 0x2aac54792eb082a08fc1f083c903262b243c0947f26f200e417b423f861e2a3c975841525fe08fc1d288052ad65124bc0823700c21efc00b83a931660cdc6348ae10bca13fc62443a9900a393ca2187be874b55aca24968a861f2a3c5558acf07aa015457387fd310e103445d894105d20c2e02a8ae7098e059e2608ad7273a2b7a02ac3a906de132c50a868b05aa0b6c5478167061e1aac11f92ff24f647dca2398b31e920efc83e805506150c3e1b782db151e0c3c1d48aab07c20e920b3c3a906de0b6c0b3430f87522aac1b78aeb061e0ebc16d8a8f07c6059c16d82d508ca1a2c036823f25fe4f2c8fb9447316641f47a4983f06150efe0d980b701a2059c8fb8f48875f0ea41b783af05b649ea1d7caeb07522aac1b784cb142a0b5416d8a8f07c6512411f92ff2796511c77b98b31ce23bd475886e9016e47b2187c4cb0116004457583a915560c3c57486e315d60ea4555836f05b62a3c1f194491ded0c3e1b784cb011608a41b78aeb07522aac407929f05b60e4454782d507c60c3a1d4c4c506de560c1b784cb0022022c56b83a905aa2a74574860715c212fc56f88ed088e15dc1d78f25303e3c0427c84fb1e563a4432792ea875f2ecc1d4c36f0996131456b808b0022560cc51860715d10dbe2658a15159e08741b78ae92e92308c45e883f07510dbe2658a15159e131456b84bf15be0ebc391872515c62aec224836e875f132c25f8adf098a0ebc3588acf142a036456b8011139e4ee4b0f83bf106e1f345758aab11d612b4b8b84490a4e2b8a1dfc0d9043a4a84b0f883d15d622ec032840b07ae064a1d7c6b106c610c4571844509962854567821d06ea20a4575872522be1fdc3b68ad70116004403184bf0aee4f0c56f89cf08921aac41e8f0d1e1622ec3d084108753131456b89cf097e2b7a1d3c66d01b257445048aeb074b01940c9438983b200921c3cfa103250dbe06c807d06da273c9dc88370f9a4e4a1aec4af0a8231042bf857d07fa10e2088d2f302210d56ba488290e4a51f21a8c8092b5109462cb859f04a258a21a2d6c10a410d0608d932e867f058419ec06506810ae600b801d209e0ae219cc21d06410cde0c9816103b2018219ac2bb09d104e6b0b813886473d5c191959300490c8e0fc81410511076e3a181da86431fdcbfe915a861f511c9bb92412ad602441d7430b96ea1412183cb7717610bee0a0855303821b4a178c00924f50afe9be8962857b4f4453b42a3b176303a14ec0450539059609a86c902c90a760049420851f07949a0819284e70584012826f82962ffa12fc16115a200920fcc577005d060e2f6816082a319843928493151904361b4966908a102fe191832108a100be05f802f1dba04344e140bf805e3b748f2818322ca00bc76e810d0b7e4a247ba80bf2292278c0a84183805e559c76e41518b6e00cc36a826f118e0a4c12f40bf805e3b740868442805f00bc8b1929100da3ea405f815122c902fe03682871eea00ac017916300da0a8405f8203215a44ec0fc9148805f11148a48183052605448b285af005e565c46382ad05423dd4856825f818244ea0a8c2af030502fe12f80bf051e626c05f828f0d16458c8b385b102a23b742359153137e455c1398f7500560a1c149807d305502fe05f8150851f458c3b5971484bf080c0a8c465050e3b748a4846904be05448a9427388ca3b740868273229211b412f9163001a429a139c465021a1102137c2a12159097e086846908da454cc4e9162848f09cc123425db17210acab242558bd2170430a424d84625e82009c4bb002509161899348815b0c4c1cc40a7922202b42509741014e08420f6cacf15d63934572414f959e2bac6dc8ae4826f4bcc19f4111867e0f4c24740bd855e0bc2018c4c70e16131c15792eb307900b6018802d1ce1024e0049328810f51cc9418403284a319c843975e804b00942228ff6804b053c043900501263ffc35284870049024e0888f35010e401412f924b1d16053c801846d026e07b4acb88cd106a091405e974f1f9a3fd414a8b9101260c2c0f9c5770ed507b604381b1200904de04386ab20090446043933b2009021e043814f026e3cd41568577050d021e09b8f35022209741568086826f3fd414d8033085a053c09b8e8b23ca400c0f986d5048a2324463937324f624e49588451067a0c4c3ce81a11b9e07b470241379fea0a6c01985b70c7e10b40a7806d04aa09bc80185c10d62186c30b973b16f6179c7fc84690daa0914463924302ce0a1c12680c1002e04dc7e6833d07620a3a137c29b006616dcacb88c70182098c137414f829e3cd41518ff700660af480285b71fea0a6c14e42bd85463fdc0a7825f0d56171c1578e8b057a400c0b381a3090e2ecc0bc85111ff227640f2963b08d22d0215ec25f1d16053c79a82a31fee00cc8009597119a20d41318fb705823f34ad58ff485474584aca90050406400c2d7814f1e6a00f4745802b053b053c79a90011fea27640f287a1160a53741508fcc8513276413dc1e50325053e99d814e83e711b42338e8b0b7e3fe20a7d005055a4a4480186311ff6188c0f98ff7200216dc97f946306261144b1d879b029e191430286032759053e4998931119624e40a7843284df3edc1608fcc84bf134c7ff425d89123ffa12ac4651fee492c80286d5118e4ac44648939048a) (ReplayFast.packedGroup 6 0x1534172855315ca3f7c11a8338804f0004575805515ce02a401b8acf0446030c56b87f500de131c50a821d132e264c01388bd116e2ba441f88ef129a202429580c72952384c25d8aab0aa62b9456f870122b6036425683c701fe111c56480b328d24e249bc406f806e2b3c0618ad700de08742638a1480df00dc56783f501862b5c02a8ae700022bac3fa89931332009c57488bf0bee202429587651c261c44572877500dd02a601b8acf07ea030c56b805515ce000457587f50dae1b845748809098e14ac50a84bb043a2b7c33680e3132e009c34b88b5007317dc01c80a881c70d8c1aa403780022bac57080370dd21b84555978d15d100de0618ad709762b7c0008037153a0b3454782d3142a01545738aeb0fea190ca4c894511de4ed4248893d129a204457087a315ca15a449a854b289a6054292816c806f030c56b84c7142a035c02a8ae70cde0ad40618ad700022bac3fa84bb15be038c295893515ca1dd4975836307222aec94a824311164aa4bdc88a111de24ec3888ae31d4e4a5c22385f7006e4bc2071c0c315ae12ec02a8ae70cde0ad4408800115d61fd457486030f925df449f894515762564477867b1d4e0e0422397892cb22b8a063c00115d60f640618ad7101214aca548e1315c2154c57286e90641030e0618acf02ae00045758167059e2a740cf83d9078e0f7c5558ac90326038c0d284df018e602c2608adf093e0c2c140894503ae23bcb068ae2833f0154573815702ce0b3c54e866f01862b3c0cf84c115bd067e302939d170a251c0c988bf043e55d20b3c0c3159e055c232805515ce000457587f5142a08740b3808b00220b9cc4388290c0a4d5456f80ef0d0e067c77983c30e61067e0008aeb078e0f7c5648193034a0bf44bb41678186055c50a805515ce2b3c4cb88b51146109456f821d08ca000457587f500220b9c30293b9281e03bc343802703e2090416587d304da09f4b3d8ac88187055c570805515ce000457587f525d60d8c34a8a15059a030c54e81eb0c0a4a5c49f893b12b24aa44dd929515d20e4455d415795c20004575805515ce2a3c302815715d21b840cf8167127e2564c0189ba833f2ba40008aeb00aa2b9c3218acf2e920f74090415780aa2b9c302800115d62a3c3218ae102ae064c1f3855b033e2b3c11790ef0fa607320cfc00115d62b840ab81930ab62a3c1f3805515ce190c0b3893d129a1bc437495831555059e02a8ae70c0a0004c508aea82af0154573860500022bac5478ae102ae2b3cbc68aab0dd2059c49e98a082cf000457583e300aa2b9c3218881129a0a7c378896f0166154c3bb941b1591055e0008aeb151e0f7402a8ae70c8619842328167142a130456f866d02ae57449dd8d65023625140f588ef275212b457184470a4e47a20abc00115d60f7402a8ae70c8619b4ae893bb02ae25140f5836311de4ea42188ae282cf2024111800115d62a3c1ee805515ce190c3308ae108ca1fd410e89a3131a19c4bb588b715be17dc3e986670cde25340e687a5153a154c2aa86d709f213bc0778ae525e2069c17995072389030e02a8ae700022bac3fa82cd2ee62a7201cc7110ec9000657080c300022a3c01c8acf00aa2b9c032819307b6059c2ab8ae50a3218fc3268adf09820154573819f00022a3c01c8acf03261ff450a801114e9059e0008a8f00722b3c02a8ae700ca064caf788bd07b6059c50a80b72531059e0008a8f00722b3c02a8ae700ca064caf788bb1282067c0b340c380ca030c0c9419f80022a3c01c8acf00aa2b9c03281932bde22ec4a087fd0976131c56f83a71429030e01c8acf00aa2b9c11780c30dfe2ba436b9274818700e45678001151e2aac1ea8065066d000606186d700aa2b9c0008ae90c0600e4ba48acf00ca064c11784d10fae264a061c19f055e1f142a9803900025d2402a8ae7159e1ff4032851930ca064c5728ac901d2030c20788b50282228cb5e812c833f000401c9749073a0a32000c2af0072067cc438001051b019413bc19302c20e22000c19f00aa2b9c0008ad70c0a09dc03287590eb6064c0b081d9208909de01c819f310e2aac02a8ae700022b5c30287ff05262b3c3fe95270f8a30cc3c0855315ca2b241e09575117a22d445d88b3114625049ec93db273a0274a7e862911d221fc94b8276833f002437f87ff055e30cc572952f0f022b240cf97550aa65a2c02a8ae700722b3c3fe8065088a064c074822f287a271c05988bd10be1b6c0e58ae10a2605043d5426984da4ba454e403980aa2b9c01c86030c0a2ba40008ad680734bac20a836300aa2b9c1468ae900025afc1c88695002200e455d8a15059a2a7406b8268851b0a34154c00925d50a3601c82cd153a4bac1b1828d127e25645558ae10dce1cfa146c05515ce1fe49e741c98cda05ce25d8ade8003019426381c91592000401898648003064cbd38a150dfe2aac0b081d900c20f841eb8a8f159e0b3454e80d703922b2437f8aab032605840ec806107ae2b3c1f08a8f059a2a7437e86f700aa2b9c01889ab15ca0664975839115760a3400084eb02d205cc22c8ae2839300c4154851915ca064c26397a70a5607245558a0518bd072657081930626623c30e82ed02c2114455d8319039226bc56742a983261bfc555816103b20aa201cc039047f55aca2487c480734bfc1d2830f100a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c63f82d1059e328452c87fd024607d44ba428b803e09d46368001070a086c63f807f17aa08bc906818f193a07d40b4872f05023284265880d0d46296417b91af2c3e328c65285271c421dfcc2c42818c0a38da117c851109e20f445c88c1045e4fec52c427580020b6452c82cd17aa007c63f82db19422f14a2b8ca303fe30da07cc313032619240b08664803f000407c8c6d098e296400f84c51941007e03c821b003d03e614584c50002086403c80f930ee0c4c65082750a5612ec649866d254220ec41f884f128a0a046528065032609dca87839102de30da140d5d1246a2e742fb82cd23622f54a2b8c3681f3301c07c828105b20b6c52c958304e90a061458c6d01e60b840008079043603e41688ca1003f60e445e883f2542007a07cc0f905be0ad4323983c81f32e74603800105020a3426582d514b22f540329801032603e461b428dab0609d41454281980e131465282810517131c52c428199422e7400080f3043209d425d978d1926044c1c1427581e612ec3e0425b94aa01fc03e8a168173096c05c8f8684d3429414a8f6c83b70c1c0ed425b817258ca127c24f1d8e3b32127c46908da4462117d8390001060695488990301081e103820107e1089615682e883ef08840fb8c21262907fe1c892ea835f005400e824f13f503e61b980f8828b01e41f08989028a06ba0aed24526950406b318100820f18e41da405b9e4203ec19883b103fe041a02cc22f00760b64add85bf265e4aec02d805904b6089407a8075001210542cd8269015e0cb4393845d061a057413a864908a109a611782d90116089403a825b05420ab414982691f4d09d60b1986e84d309a487183a1233d09a6232821721c61894987887d11961bcc8e74225845e0b64045848304b600bc11782d901161194add82a1055a085c245958504ea09841128f53263641fc134906084eb3ebc87491a923b200cc134c6f30182231a12dc22f05b22cca11acded119a20d40df982d001e4dfa117c4d32bda0bc4add920f005e098484b421789a64842104d5592275056e004815b002a54a20d3c569034d055e0ab8dca827304e419a41e1a60249ec8fb8062834f08840d389a7184207820eacb5b0fa207520f8ccbf192107b6004839c83d7258c1cd802e83af11cc25b84cc839b0b1cb1341c99e2e3bf20dec257063e01820d1c1a308a2018418e8fee8347068c87e8327015d068e18d96d4833f0c7431d41778c0e328a067c00906262cec041868b00c60a2c0678b0106624b9400c8265033e0ad497582de819f033c40080091676018c145831301061a2cbae8c3303461dec1328e731d023a0c73587370c4a0a5c0bb90ed09fe4cd473340cf8552033a0d1c2651ce1033e0048b3b00c60a2c18980830d160b7c15a80cf16020cc4972801904ca067e7398e811ce239ac7368e670b66189414b83a1024a1f7c4f882751cfa39dc43d8b1111264b3473c40cf81062cec00482df00c619f414583130bee1a2c067873704ca39cc7408e711cd61e74312829702ee2ed487684ff100e5eec2a38e66819f0994741409f85364402041c4cb248200247a7983701064cec02080cf013e424484c803f28c6497c48687c5025a165c12d83530af5020e99d84cb0082033c04f8f4f213242449208009306e00fca31925f121a165cada825b2e26020c09683530af6218c1e8836f12fe298a041d2410012132c01f8041019e027c7a7983721222434ada828728c6426492f859704b65c4c041417fa84a04b20b9c0b305f505b63c49470816b1f7405a4167870a23f20abc0bf2491053e1038208828702440d14131842608ba07fc009248103263508536818f487c17440c382fe0bda060c297018102de27f8130816b1f9c2f240a98ab20bca03bcb31042d01be465819c80ab0154825902309da40f202ad76309f645a2028c17100a100e6b5d972d0e5a1ca4064403795ea2b6a013d7b51471000601b836325d6015403782e900022bac0138193159e4f3445b894d116a4aa41ef806f142a00e401b836301862b5c02a8ae70fea0d5436b83390f4e2b943bb8077159101be06184c715ad00e60008aeb004e06f40c9403795c200045758027032601bc56793cd117a217c1ef855b006e2b940a781ed09ee47ca01bc00115d6009c0c9855b00de2b3c9e688b5255222f442f80c315ae131cbd38a1500aa00dc2258ac900ee0ba201bc00115d6009c0c9855b00de2b3c9e688b7129a22d495483df07ea030c56b8037098e2854295880900aa2b9c05b8a8f00ee2b243bb87a9084e00e4abc817280731b5c3fa803880ef0154573955d2bc609a2037c0270326030c56b8037098e5e9c50a805515ce000457587f5133a267c25d967515be154c33680d928d62a3cac18aab07ca4bac1c882cd15762a7494a940b27e6221c44592a9028601dc44d88ef253224ec25c95cf016a205c91a4037804e064c00081fb006e2ba4013819301862b5c0008aeb00aa2b9c25d84c715be285433680d928d62a3cc0082cd15765df454e4037804e064c0008ae115d62ba4370855b01862b5c02a8ae7159e4f341ef89e1116a109c0f6864325521ddc5478ac92aba578c25d826d153a507456f402795c202a40618ad700aa2b9c01b81c9004d00de01b8acf01862b5c0008aeb06c6087cba498871052038c50a88090a561be48af94a91c26) (ReplayFast.packedGroup 6 0x44da805b0282014403b813505ad01de00680bd0eb61f143b18527101244c4068843c80a331940288c8080b7003400382270982132c900810b0191010e34a81ec800f089c08d80e7098e001c02182cf056a1a54260864700b60a1c2bb8581015214b4a8d896300ee607c0ac40778b92540c0a1405b8d2a07b4003c11b059e1a5400386412b7a0024048988a800f131cc0f82b50c8e202411380e70086149c1798577000e045c08d82cf098e1a5426084cb00ee016c1f997e5171605449658323068e10f455c405b80ee0ad43238809044e039c021852705e615dc16784c70d2a1304bba80f300b60564972814280b70b0441498870e4a56241ad805b065e0bf407e40f3800e010c08d8117059e131c34a84cb0dde0c8c1e1976f2e3501de404822701ce010c29382f30aee0b3c3ad924500ed001e021822701ce0b3c263981f01e64914ade8091000e4bc440482f302d903ce263811b059e1a54265828701e62ecc54b8b9502a63b82079c11b059e0a1c26386950982149c0008b8d17365d2c5c88b9f0892142a021c117059e1a543428681008656f497283032f2615dcba482888087131cc0f81e70aee046c08b84c700860b3c15a8695098203cc03b94a50306001c32380f9159a58ea003c4c70d2a046c05e800683070ad41678077044e039c16282c90fce132c97881890f7a191c1d684e701f2066c3c58ac506f103ce2638043059e03cc9228c1a81e70b3c26581dd0cc203cc0c141dd8d2a131c0f381fd0aee0b14ae497490aee045c167832303b907f6164832b0739079e08d84c700861a5432080093115001e003839c81bf602406f86da831302f40c441dd90c62e920dbc79d063a0e8435e83ef2aa206cc8904195812a0654af5417589fe06da0b6d2010019057e4f191e5146d04dec3b9884826757b404880931b66186a049d2eb0d2a04cc25d809281f71d8c05897208127024405e8093003204cc07d820307221d8c1c982cd0162184450283630bee04dc186972102bd04a636682570251057e0ba81dd10de21c4954893f02da057c5f68bbd28ae2aca0b6cbbb182a05b49ca41dd84ce09ac03c8aa304862a6a0baca43148228d45188a3d02be090c441939482db2eec1218be882bf1fd491a92970cda2ee209bc80b057604da099c09107260e443b180fb0162080c09981e7026f60d4006413385261a549cb83930ec602f407d80b104061ccc20282a1001a5874a299721004e3b2c79185b50f3a1af4376895111620fac1d08eb8825302bc1938fe281f7362497540c985761372058c00302ee00bc07d80b106fa03ec19880c881f705dc97540c98d6202c40bb85bd02bd02c6358800582ee4bac00282e7098e032400282e7023602c43a880030b7a185c09485e701f61dfc10e8ab90b924ffc10f824681f71d440bb8003026e1bfc14540c98ea216f4064861702521e04b4b800502660a842de80c90c2e0014173811b026603ec11883e881f716f40648751282602c412e40c9800a0b9c05881330b7a182cb80828306220324198922a81930ee425e80c88163001409987450ea205dc058860b2d261b2c2a6816d03ba0b9c25e817528aa081488e80fa82eb136c590817506bd07763a281770ea20774b70413382ee000c09941dd8e8a1d440bb800327ae2c84143929f03fa51520b6c74502ee02c4002860b06625a4a058c1770b7a4784790833102ee16f48f086171e421d440948b0b0f025a5a002c74502ee000c2de822f016200149cb91e1050e19041af82cd04161cc2058c9f30592261a002d291045e4794305800502ee000c14380b1055e16f4365854d13e605b450540b182ee000c143860b000a16f43a281dd0ea20d6c17a82c907da02c41d1824c800b1d143a881770b7a001426482c92331012e0bb804a85172a9c017425d866228fa117c00306060b34414821d82ee000c01741dd8dee27cc19441bb8d62312a0bbc00923fd050e12e80248097012c243802e822747b4757404b805e080c2de804a821b0b3c0454047808e172431941078cde266a07ed05716610346a26834a812f198404b80d081f358947878e9109fe13f47cc8f0f2e5e3a42079c4cb156d03363c7810c8117006ca9387c50aee60ea00dc01b2e3a17a497582a505d1006e97582e905ce194c32c95fb0f5e006a00fc1bb315d00360068363043a4bac636400d80020874636800d0d2a2962006c01f045e08746368c7f00fe03cc04580f9001a0334059821901fa0b545ea870f106e4aa410e8c6d05aa2f541178b9d097e4bac649970702ba314a07ec22f173a007c63f8ca10c0a0194b168ee31e5258c40a140cd8d562ada006c0f301f2087463692eb003e31fc03f80fd107e251408380f3011608bc5ce80cd001a044c032962c822708bc041400d820e007c63f974d19421ac400681771e51041e00f8c7f0c7e1aacba68ca0819b08746368e71082e08841178b9d003e31fc74080911676491400495bd052e4d2c0ee8c0704e239ac06681070b3903e600f808b18fe01fc1178b9d01a2044c07c8e6f0012301a10ec22f173a101416f82b50c8e296410e827500020a2c0c9967d05ba4c12145c01f04ea31fc117840505be0ad43238a5900fa0ba40328ca50fee268425f8c9284eb0e14000422f803e09d4636800118fe01fc1468bd5051608bc1068c36851b09d46368001070a)) (q (ReplayFast.packedGroup 6 0x25c75882991dea06c477586ab05263b4c00180710b6602cc4619259297614bc5458061016e4614778934103a63b0c19893ca816f018477b9093284a3b0a059c03f1ce206c4019800300e216cc21684370876119401096d70aee118477884fb00c1025e769800305823c6a01fc0b3088a3b9c001807101fe3b4c002803f00c2025c15680831b8e3bdc39b8cb10ede02da04bc0ff000a00fc030809701674cec77a40979da6371c77b80030ed64fdc773873303e63bc43cd80b68117001404b40038d62022c09980931dde000c24387630eba3bdcb9d8ed3016604da099d22d1ddd040615095dc8167607c77384ff09f213cc0308ef1027e3bb2045c0091da6170400280b125221ac477b80b31ce23bd42da81011dde121c5d981792e72504c5bd80931dd2173c173854505d21cc420f82b50046022c7588231041630b4c2e8a130dba2b0a080c6b10b8247842438eee81c30a8475840b38d560abc099805f800a0ba2016c5af0c4a08b430285fb005a05640af402d8d1e1a3430285af053202cc3128cd301c21af435f86c11dee017c4b292e500c200b4092810102a2057e2228ee682a32b0451587a682031af477b92e500c20c4c18b82ef26023b4c773809b17f5038676186050b5e0a6404a862502a201d40ad8ee71d4600cc3798ac1211e03844618773042a494caf59533056e04040cb41518c0a16bc14c80950c4a3b4c13084451dce00cc0a886f31582423c44288c3114a494ca53953282b310749bd86f2819f08240004089a5ca0182034c2c11d6201c431f80691ce2490415680cf174101a631280711dce16cc01994b1143624b4232808900424964775953f00d105462d786050d1a1bcc0708969167903f697582db2b7a0b6c3558e4f1002132c07e815103d204b48c4815902be0a1c01d932f207656ec4fd83ba82bf00240a841598d56054a0a8c6ab0f8a15dc0ac80fd05b60b543558e4f02a220040af968b2eba1dec3be950d0c1207841cc816b0ec208dc00c83ab2e423d1c5b9415f8d561f120acc2db167503f635580fd02a715dc3e240fd85b6491407e415180ca132c5f1414b849e442c881846b1d8904d663e981d1911045eb0f87f7022d046e4ba8117882607d49f840df82c2037a084c0b1086103de00284cc81970ef41db8331298d029614b819e813713d477681851ddd00460028010813301e4000407180e20262027c0950b6e013c8474071819645fc038913f017a469c05280f72352569c85c800901360184150978081ef026c03080712b4a44fa04dc5530282018405280b30135032ea71919a814b3e0c03880ff227d01c6222917f233601c40598041055a045c58091a880e315dc03880610137219413d408988ca353c01040718112119497291a90236032c7798005007e3e0c0159593234e050478d82c12172141404a862524aa45fc20e95a70de660fc070908f1582230c07b80710f2e494c04d8109039502264fe80cb2b26469c78d8005007e3e0c1608505029642e43128095045a4b948d4811b1de605046ef841d085a04d48ca86d10f0a43f48cd86bd0b46462c01086f3307e02244618f4d0f2e1e4449185dd014904d601584f31c8203dc0388134829700145078ef2826b13cc98588c72562230c08d8293054242e404a8de923da2fecc12837128f1046e2dc85b522fe45848d340cb89a6466a047c00f011e4b0c0654117800a3e0c01f806109fe0032089c37d154e4c34ac4410b891200ba083c4cb22450416a2582b281fb0a1c26598372661008e011801727ca09fc17440f9800a0b9a079c0f304ae449c09440f38cf20182073c6b12c61038601995a281bf09bc03040d1853609a2064c46506ba2faa061c00d0002051c0c9409d9dc63b540898e6e80ef2b0c1e38ab48087464c006400785f20d82002c0770086131c34a84c10236001400088292e925764c0f800706ea457c2bb800d043e01fc1c281931ad26122003c043098e1a54ba4981f1012130441495d92d22000403b80070236132c04e857700064d9c00684e700fe4bda04ec0510c35001603b8043000e131c34a84c10236132c000809d18e631ac03f86051dc2186c06f80051dae1b6cb6e409d843602745eb8c9900fe03845cc8ca90186222c95488ef116a4fb461184471962607c293815e81874e54bdb82412c8230e204ec21b30a222ec4a08281273a2f4a03bc043000e045c26386950982046c2658001179e31f46328c8501c2086c061829300ee5c6cc1c85f70bfe618c45c88bd116a10c4c0f884f11de4aa464093c7272a50740b8824104c60274a6b906b0686061c0da908e81871a5426381170086001c5e784c118fa19cc06184cb190a31945c8933900ca064caf788b525525074136971b0645030e2658c8518ca000410d971b0d2d016e566802e80a3457c39280b101c9010e021805b044e0144b3b8809098e1a54043810480b7132c26080070086202406482bb044e016a00ecc410a821284b7c84b30422007401180c2819300340288007098e1a5408d80c90bee05dc10181c9000201fc03bc4cb00ee0002064c04300a2202400384c70d2a130408d84cb303e00249ba988b17d612a497297a100ca052cc17806080ef2f3c632810719090146263981f00a1016e08584dc80a3010c3ad85270aee202405e8363000e045c11384c70d2a130408d84cb0f8a) (q (ReplayFast.packedGroup 6 0x4ec059808718de319403d8c6b043231cc0898c75001626d4bb98bcb0d0e20249cb80790326054c120814302d21c94ac4892f0ee231c434d800c82d3021c6378171016630a4414871d02d1050e0598079272e050a0b4d6392425054e00f814381d2003a09dcc650166021c637807b0d6d044e059808718de01ec6359541097e31ca043c00102a631cc0438c752e92050a043c113272e02cc632807d010e04ec005800f01d230640c5415382264e5c0598c6500fa021c09d81532d22002c25f95d9071e062c0074153822602cc6328c750d6e181c000974900fa03641538131a8b620ea089c13b016612ecb2c8c6b088e044c63a84c518e60bfcae74113801a04ec0008525010e064c098817d0e5e051c0898c190b5a0e3c62282eb28ce5a1463b4087827605f40598223000208640a988092d22149ca548e211c26111ca128b592c4e08bc04381c3098a31ac9cc8c7282a75d240008c75001a019463b80b3028631cc2628c650c0e02ec4af89ba828702cc37a810d18ca12ec635413b985220a409d8009000205bc0598219045e063c4258899005e14942938c65272e31d4c2a949318e60904a41413b905208bc000800d17ee0e540a4802f04be009429380652b3a0da4c298ee48227064c5fb80b3000212ec63580d902d1043630087f90176251c4af979927bd02ee420885503bd028610c92a0803701243ff983530de2fbc28981ab2ca1002e02480a10176002c126801b2b72024c02f810d01f102ee00480a181420124018824f231214acae340a18092087ca93877d0ef61e040328161014260ecc348609012635941ca83c32f0e089c00640a18092087c0a940498162012202ac1d90325012637e86ff047a1bfcab587ff01421bdc00c8049008a0104089875b017600343e1877f09d2050c02a8265051d044e0508065070d028600686ff00ca0584050800102920664089875b25d600941bd80b28227044c37f806502c20284006800102921eec82386fd0dee19fc2b397412062188c21089ef13e61bfc3ff878f0afe02c409c9045207216bc07c812723620a4cba1813b1f823fac11585d70d86237a0ccc0a100021bfc0328161001a052437e837f00f200943ad80f51d2d05a6a1f93f513110286000806503261bfc09f86f70dfa044c33f86ff180a1bfc37e86f7022627cc0068567176e27bc60680d707f61fac2a986d7181650fc0cc8213028e20ec41b890711fe23ac48580a10a02573c0ea8169099e111c2918c08827704ec186960303ce0a42100d5b7299a01d400a8a5082271ec421192eb0dfe1ec43ff8311079e108c089802e83d308040f4402d808a00b2127c0311409093601883f6837b1b5c0de4217842e3cb2124c0bd03f1029e31780a68393072402f424786ee4852121c3012c5108be12480b2844f1d8401a4175853605d2112c2f303ce141a094c271025201c4236800e843f1aac05e801a843b02f49754215817a0ac471f84190369022e35582b10115082616580f8831305840c480cc840f000403c80a281bf2cd406f416b859203e2080c16b2a8232ea002c0050201023e002808e804700140114027800a009a0fec005040d007e002801e83e70014112401b800a006a09cc0050271075e00281d683d300141a241e7800a585a0f0c0050d11036e00280da83bb001412d40f1800a03c206ec00501b9074e002854483970014398404d800a013208ec0050239031e00280c68393001465341b5800a41ba0d8c00529a9067e0028a1e832f001452b4189800a28320c3c0052dd50616002898a830700145174179800a29220b9c005146505b60028a5282d700145344165800a299a0afc00514c905660028a6a82ab00145224151800a298209fc005147504ce0028a70825f00145134125800a29ba084c00514bd03860028a28816f001452540b3800a293a051c0051459026e0028a6c812f00145314089a762118a037c07104ca003a034cc4b04aa5c6201fc1090db500b619d8162801f057c006800f005a0184ad2829d22b23bda016c00f09fe026c77b400f9dde15dc00780691da63bc40378ef7005a13ec276806102ca3bb2016ced300d2003c0378ef725ca00fc738800300e216cca7b88cd106a00b404b803326825364070406f9de2000c03885b3007e39c439b84f9033a232449c80a31d865fa40309341064a2c6a007c097000601c42d9803f1ce20c4c037832f0662018477b84ff0aee4d0439e800f0fd901be016823100d23b0c03780891dda493403084fb0165022627984f51dee0cec030406f86263b4c01f8e71006601bc77b833b00c2049404488cd109205542bb93408113000c03885b3007e53dc738406f807e39c400180710b661cdca69894f119653da034ced3000601c42d9803f1ce201a403080892fd23b0c05b831306763bdc2bb873729a63bc4037894e816f01a403097e91d86022402280651da650840b18eed025e02dc77b85cb06d20cfcba9966d06cd02de00180710e6e0c6455683731c3502260448ef709f202ce2bb8ef081130224034c03f02820202016c097007e39c4016806102e63bc42bb8eee805b2a2c77a8ed3000601c404b803f1ce210b478d82c100d200b47584097807e39c414980971d620a6477a81b11dd602cc77680b71516018205bc6ab000601c4002921b11864964a7e84a700621332059c03f1ce2) (ReplayFast.packedGroup 6 0x5f8c0264059854206cc244803d306a1b4401d803100b256ec29990570175016601e945300da018c05f98351ac204b49d2988330da303c02c836483675fa401d84892b760d04ace92bb001208cc18a92eb035606cc9be81ea80b31cdc02c41d9870209da0ebc29300bd04be097864301c104965428643024907566448643039d072e64486070395074e15a80668237086c08d416b800201e404b414d829a301409f8693019101ee03d816a80d301ec03441cf80f63212002c07b0009072e03d81f0827301ec09c41c980f6075a0e3c07b1741071603d81e0838701ec57741c180f6174a06dc07b01b506fe03d825481e301ec07841b980f6074a0dac07b039506ce03d9094835701ec0e441a180f62d0a0cec07b1915066603d8b94831f01ec2a1403780f600da0c6c07b30c5062e03d8c0082fb01ec96e417580f65b220b4c07b1885057603d933882b301ec26a415380f65cea0a1c07b2e6d050603d8c62827701ec0ac412f80f604ba09ac07b155d049e03d8c1c824b01ec540411780f60492084c07b0211044e03d8c38821701ec60f410780f62d7a07ec07b16c503e603d8b6081ef01ec07b40d980f62f5a067c07b1961032603d8c0c818f01ec57b40a780f632ca00bc0170aee00240634017a5d601ecb7e80170ace12cc306820880cf01ec07c405b80f6049a00bc07b0092033c3dd96fd038e548c9a18577002e12ec2e48009272e4bac064805a802f01ec2bb857f0ace012406787bb2dfa071ca9193430f6e1ec4995820f01ee1284053801706ae019c918932d091d017e03d805e819f1edc02496fd0209031e3db857f2dfe020a027c299009d030603d973b0af1022e03d808a817727941ac40b3895e0af2050d3d1038d020e1d1810500165e8203dc0b306c6000425f810b01760b6c03d818d10a220f404180a301422e6a041c2db0d620b5405980830d56031c2698009248a47dca23800f1e8a3a7203dc0bb05b60b54059807b019e064c1118001010605041a4800d0292002403280830d5619d46fa80b916dd02ee060807b819e064c0858065000202cc1b1800d00f6025c05d801f04361fdc2098d9b11720524427813f041a0e3c0aa40bb80f6042c0598393020d01ee0678193098a4e5c006810b097e00040598363043201ec00f82db07220e4c00780fd01760364a16818d031e05245f240bb97360f8c602407b800208640678193098a4e5c08580650d6212fc0598363026a02ec478807b022e326a03dc0d9134201ecb0f87cd195612b49788527315103f616d80b301fa020c6088ba50792057462e410785b60b5405980fd012e028c09f80c707c6134c00740cf8002033c083810b003e02cc1b184bf098a00340a38961031a214441e800b1912025c4e78c9a821713140084107819e06cc05980fd05b60e4c19b89a507ce0f8460840cf8166030407e800903f5031e04186ab1e8e0024a2340c183da02ce08392eb098a02cc0088040816709d400f40a58b3e1664901409f87760e341d5409d944a4a0a041c2ad010502560e78708811f087414981b48117024c07c40638082012e0859396808301042228ed4808307e40258041235a3b8a025c04b1dca3b7c27c878f00c639bc0ce88c91232023a031c041042a3b8a025c04b008255ac771404b80960cec04e802480970104771804b04923b7a025c04b0082022c771404b80823b8c2dd804b1dc216cc73794f7119a20d4019800f2b563aba020c06300823b92031c1f91dbe13e40314041a5ca0102031c0631cde00cc0fc8edf12b6232448c863f313e023e00781c50ac9018e6108041885a0104031842d011d018e16080948083009476a85b700c602cc772804b1dc201047378095014a074c150800f2892027c14d83132f1a47e411a40b3801e009476a8175016639ba047c08f01674a44020408f804a3b546e38ee509fe4a1c46488c712724ac4007832703420a5c1608eae80833b540208c21055a0094a3184ff1dc901067508ee10bae08ac76a85b7083a30841568041248218c4012924b28c60c4c76c8ee50c46256c46188cd24b2248c42486bd0d76023c7608edb0e265f12052c09d1da9025676a80b3012a027627d80c6812b02cc76a8e6f1d5e0a6431280a51dca012c77080950b6e18fc9858e5917f6027472088c3118e1a3c0df81b90382494c95895eb304a035c3bb928081673abc7378ed5006616dc059930b118e030400740b39daa39bc75782990b6e02cc416892d135260942ad80c783f23b7a059c025014a3b947378eaf012a0a649298279073e0ccc7608da1001d029675780b3014a0092059ce6f1daa05d400740a5afd23b04052800e815300f42e6938929c6033a043c2ad010607ca028d6a102e5011e3fe93be804701243b5401f8002007c059802318d6036403c8219010e50bc637401f803e0d8c41497490a560142011c4bb003f02cc03c8219010e31bc632939700f631ac0898c75001631dc09d8c73136a1814bb98bcb01de1a1c0118447278611bc00f8153018e236c622944d121631c4c09800c804702cc0438c6f18ca01ec6358219027631cc0898c75001626d4bb98bcb0d0e03bc3028809272e01e40118f1f0aee160c054800d008e1ce2011c0b3010e31bc632807b18d6086409d8c73022631d400589b52ee62f2c34380ef0f8e2dec0a183c30046031ca2684a48287)))) (q (q (ReplayFast.packedGroup 6 0x51403c80550045018e0008051002614943fc82130c060e2c080814700da545404d814500f2008c1c6806280db0e2c30187f90426091ca8a8c3e80a3000400d801300a201b40b2813305520622036c1450552008a032c52500a21224009801b30064bac03680f916ca190c032406d801a004c03e806d150a0494032407d825e0194070406d802601e410c806d020e03f438a81710fe6590a036c21900f2006c00994f90c0655040c8965b0046600459240558012018a028c2a900a2012e0118221011e0a4ca2482392f0216642cd804b18d21b3c2818055017101360ab804c80c30a4c02f939725d6105c20a806d00c2023c1498b3b248a040c00495bd047208dc02d97650046165c00a812908be576c07783b28097012c9a54061806a075c00d807d002607545bc806080fb004c64481d5006a0192036c2930066017a032c08f00ba0a4c048800900460f8c83e4061811e0174755907080bb0a4c02f821d0526017c114881105c60b0402892eb2b7a056c00480b9004601560de805501a243fc14c909c80ab06f47b283271e650146149804b00bd013609680228097040c975404986d2076a023c01306d100f60098af8804f0f940384023801a008c0238bf70036004c0fd81928047008c0238bf70036004c1b48c0f027e00f49758363009245ac013818b16f23cac3708c8f021a2aca024c04717ee00f40d392eb00360e641668023181e04fc25d80010dea5504609852530b500f60008013008e2fdc01e81c1097646b4011801b06d2303c09f80790dea085c3708c16807b2dbc0238bf70036004c1b4956b007a323c0ea8027042d00f6009956b16de008c0238bf700360da46078601007a2acc0ac966b24222ecc90c403d8046011c5fb801b181e012409f4023808e2fdc00d8c0f004604d409f82190026042cb3487f306d2012c2bb85692ad648440e082cd25d600f41cc985b00f22404093404b827e008c09a8219008e2fdc00d8013021659a460787f306d22044a5184d3176637f403c89011e56049c292818a8047011c5fb801b0026008a024c38b0219011e02384bb002630446028405310e04fc3fb80991341011e09f8013008e042c0e787f700fa04d41c2811a808f09d409f87fd004e4ee40fa800102462ff2021d30d016260ea01ec1350e6637f2011c16103860334085401ba5d6008cb3a801a8077009c1f2811c8047008c97280230726024c00d852b2a2200d4b338397088a00ea011c01b09760e441c98013004615bc19b92a52ffe557493384e08047605401a801b0a5612ec1c982291022004c049807501fe123c9bc813d004604449de874928920314100403ba5e2294201cc2cd021d008e00682291022599c97884292402034c29e8512803700440009397072607fc11480130126003c00d80c30126004c0d3800d029203245fe8c11181618142aa8f1f0aee3c9200dc01b012e04fc0aa810902da0f341f283e30c0a02dc0c980a3034a0b3420d805080370d8c00d80c90226029c1f1816f038e1eb4166884b0302036200dc0bd06c6006c0118039059a491201cc605043200e461d8bf1178100e60b787ad10a221cc1354023991230c45fe83cd02de0f941f18c4d0f5a064c5c8836b059a212c1369415179d006e74d8e9d0c0a30c40ae945713bd004e00d801300ca44c200dc4450046004c026857700ca200c2b3801b25d64b94c3280e90085008e0268249043a002cba4401ba66a53243bd87be8027004c004804d0afe15dc00992eb003611142b38023007248040058af1005d00e6a1292ab075a2bec2714023809a004c00d84450ace008c0bf9200804701342bb92eb001630f4017401b80360194061401b80c20094024801325d601940c9801f01d20f6c4b18039152d004e02380130dae012401d40138026006c0238025009a15dc40187690045004e023800d009a004c101856710061f943f5805d2402144c36d803c808f003402680130406159c40181772402011c3f5923b0a25011e02685670026080c0068177240215dcab5857f1006080c3df968b0ef602d40a789eb08ea12dc32b403381262de200dc06500a9004e0328055009a004c07b8577001a00cc02489f925e22704c0f801a806701342bb8013031a4112011d2eb06f9004e02685770026008c01986d700770194975803b0096011a01dd2eb0076011e1be80248077019497580dd038649d45684033809a15dc009802300ca4bacab585670aa6619401d4013800200340328193088a002c25d806d0026011c11d8c0f0192301437a813e80270a4c02685772ad6004c006806500aa12ec23285670afe200c3c7839d059a04e48fe901f1e7a40c40198623158101b60328ab0806b00d49cb4059896a597a009c04d002e5bf48c48012809b0134005880303c60024975806700b20136157804c80b3013415687c510061f0c3be806d041e0164975800b00ca4b94198811504a2258a036c00b1006078a02cc00b100602f400481e2809b08fc154805e80972a0c60740478002081c5b78ba30322071a01ec06503b100ee00680010326051c00f80e903de033c0a88c61008d00d601d80352b6e012a01dc0352b6e4bac01a803d091200ecadb81fd296e172cadd82a100ce02c40da879504860afa01ed373006b00d417892eb00bd00d600681b3007a00ec2448035306a016407a859b0682) (q (ReplayFast.packedGroup 6 0x17618998a680b70c14011405981da00c202bd5e3006101564d8802280a327d4011404b92ce00c2023d2ed006101161988022807708cc011403981d600c2013c253006100861188022802f09f40184015800a01ac0029749005d004e2479363270602cc04a40119ee200ac7b890a900e2450489b95eb0b5e5492003c0a9000b000406a8005000e006c00440078026001400d800500c6000400a80ff0626001c0238c8f00223c8a00ac013000a006c0008c89039e018c00a82a1002e01c4010800e802f073c1898b39054600ec371860326123caa00ac061160a0664013400580c6005400280ff0626001e0038080802b0004031831303da019c40480f731161a1c041400580c60c4c1b181ed0016007c02f801500ca003c0cf83d707b205d4542842502ce2d5c1208004802b07b4005800100c60c4c06f4001806a00040318313002a001c07f8080802b03fc00a84170002018c1898075091e005c19e8083007256f200bc313082a01d400b804b091e0ae40288054802f0114bc081630c320b3400b4055891e105c20a8313269631a409e808d0a06027c184809d2fbe1694214810f059a01b2028c075082e105418986b92c4e4d8c96485f3039a1004a68834d069e0b341088045029e01cc2f8806c808f006c33a401580a203fc0f6801500ea123c00080630626004c1118809097652a470980472a220744b33969729922a1c52840478446018c18981b918d25aac9bc8067072a622c02b940c802b01d4247800100c60c4c3849627073a0054bca94a8802b00040318313073a01d424781cd00f6088c40484bb033611ec2044001802a018c189804700c600041898015000e023403a852509ce265400640498626021200bcc4f03cd00560248415002a018c1898054802b012400d8075091e012420b805d0002018c189839900b656f4a5b82a1002a005c9d88058802f172c21f80170141016e031800100ba012403a8313082e1054046808900b60a84048968b1c9e0ecc62780f0812345cc18984bb01e102260318313009210541cc8075091e00041668239046e02442cb8015315e0222046c1a30136095c0578327011a58aa04dc00f04c6418c83f4055af020b3402a405dab9a012602f801f0002018c1898363073a002c03a8005091e111c83c83d907ae05d40c3869316ad000600085770091011e3ad80468093018c189816100c60c4c03a815b091e589c02482cd28925c82024c075091e4b240ad8063062607b4b9087550105000603183130136105c35c8391000252dcade8015059a5c9c08240018136018c18986b907220d3c20b841502b601d4000805d0f8a012416680a50626001c29284bb031e1f9c11280f30019026e000805180a2019a000c05d00c60c4c9208075091e589c00082cd2f02526a000d131003e01d4247844700c60c4c1b184bb000205340c94095a6c6025204cc1b1012f003c08c804081230b0c055408f82d200740be408785fa272410283b680ab01d402a8c4f0b2101ce03a9834806305cc06c80670002006c5ec80090dea2f3c25d8bd2803b024c0338487011e122c143804312ce0b34245828701620a84b5c80430062183c40493210c7a12ec04380e301ca1c7c404800b040601cc2bf94f3003a5e2c2b48b092275023e043860f0d5d021e0588203010e024c026805f00ce08c4243804308ea023cbef800c811f6044c49989102f60a12043c4870162080c02684750e4e5f7c0498137005d01fe9e688bd1166217c1ef855b0eea0c848f984f728c101f60a982a1185e0b2a010c603032d001e2c180210392001a035c051038900a6c53966d17e900862bb9781055e4b943e2806b008a50849809349184200d4011802100fa00a421e800c805332241ec83cd189a506c00f4021806a5e04157934926024b9403587c5054230840228293249e55bc0148021167201f6008800e80433e6c7878eb502960aac0db802080e70104431816a80d700d496b859718420114a88816100a2019c12c82210aee01aa01ec3e500dd00de038806f20d10026032800906c62602004c03708ca4e5c0048040806f11949cb801316f2008c03280370c0e01fc0078327063a3a6cbf48ecc806f00dc0328465272e0e04020839d0026018401e8bb5039604cc1668bdf01ae04c4a1f403d88ca4e5c007839d00460f941e6803d0c0a06840a081f7008e0674374812a807b1194009956b272e2de4794879d00fd00de0328465272e003cab58b79006e3ca403e803d0f3a01ca03ec465006e01949cb802300262de4043807d018d021e2328b79272e01941c08041073a00dc0098061010e2a641668aa128ea5d9a043c07d004501fe1b48f2a80fb1b8c039c0471e55019603f800080a3004c02885250a5615dc23f807300ca0b348d6801f196a000400697490436104c45c884f03da594c4319319195501ce009852b06d20cec29585770b0201cc00983690b965b14004870508f2079497581150d8a0b24b6f4073810e03fc975406d838e2b845d78bab2a82060a028c05100c1019625d80da80c7002401140518526014402f405583d21642028c0650a4a1224028800100aa0f9c03186430fe61194301838b0242003c36f86e10db201e4039815f030a1424348866d0cd219ac43540638fe6084c00681470dc20e2c007951700f204ea02ac00100a2004c03181170716) (ReplayFast.packedGroup 4 0x5e2006c01f080e0e141b6800b0bbe005c02b8023157e2b0c9ae807f1579000e00080bd000a080c073803316f202c40e98bf91b120ab403180c117860a84018800b29f6179c023820b18d21544bef804903ba000a000c001001a4baa000c0130002091400080b10026003400e804d0b8206fc047824b028600640da9439041601a2009c001001a0074150803b037e06ec0e9806d12c601ac017400d802600040498001090e0004031824b003206fc2e08d8902d206ec0bb8203015a4ff4c37800c802700046c4800102ee018c0f68763011603ec03080730019000600092eb002500061578000802700542958013002a0abc002876b26fa2024041401383a6008401d82af000a005415082ad004e019c222806b006a00143b5937d008a004c0da4027855e0014013806b03a6007c010803b05420ab401a8015055e002c00280430ed601140258013012e026401b402783a6007c010803b055e001400a82a1006a002c003809900b6024403a8081035a06ac0138071008a11fc3b54015855e0052018c07d0061008e043802280530c4c01440838626020a045c2b5011502460658022811b0c4c1394089835e00c2042c2b5038902064f9803080f717d401840758352008a038d459004501b601882430045019e01898b700450186018831323e1))) (q (ReplayFast.packedGroup 3 0x322400f81d3007e01ec0068f71228242a489c802b045a57ac20f805310fa0654465811f0de6016489b8031000d003603283df078e047400a8012801300d40018001001200348f1837f00ba00a4005803314f600f4644400d80020024001800d1912002c3a9400d804200241508035000600049758085003e2b3455c83850e4a008c5638089078e0144037803900610026004800d00366202006c03500ca003c004800b05420ab40018001002e007c0e9803f00f6003403380150446607c018807700aa2fac1a88577005a0792006c009002e074c01a8065001a003a00bc00325d500561118bbf2fd24de2009cac700f2) (q (ReplayFast.packedGroup 2 0xd4001800900820a8415682af00020194006800b000e3224007966d0119003e9e280350082007c0e983f507b23dc48a090a9002244dc2fb8245009e0092006c035008201940e78b79032e180c8b78f79215e0214af5887d11961bccc0f914c800f008401a80030012010403282a1055a0abc000800b002e) (ReplayFast.packedGroup 0 0x1c00180bd00020012003c06300074bac0014001800247ea001c05f0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36358 : (runProg 6 (evenMask 217) (s36358,get4 s36358 0) p36358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3292 127),Z7114,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z4620 u38 38) u102 102),Z7837,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5548,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2664,Z6562,Z2664,Z2664⟩⟩,⟨⟨Z163,Z3528,Z7353,Z163⟩,⟨Z1057,(R Z4918 u76 76),Z1057,Z1057⟩,⟨(R u104 Z1856 104),(R (R Z5755 u38 38) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2847 127),Z6729,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3715,(R Z7587 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1265,Z5077,Z1265,Z1265⟩,⟨(R Z2159 u44 44),Z6042,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3006,Z6845,Z3006,Z3006⟩⟩,⟨⟨Z567,Z3980,(R Z7695 u94 94),Z567⟩,⟨(R u20 Z1409 20),Z5351,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6314,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 Z3154 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3324,Z7133,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4758,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6610 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,Z7415,(R u65 Z225 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z4965 u76 76),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R Z1919 u102 102),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2892 88),Z6767,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,Z7611,(R u1 Z408 1)⟩,⟨Z1300,Z5116,Z1300,Z1300⟩,⟨(R Z2240 u111 111),Z6086,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3049 127),(R Z6876 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7727 u94 94),(R u79 Z645 79)⟩,⟨Z1452,(R (R Z5387 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6418,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3197,(R Z7027 u44 44),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3399,Z7162,(R u82 (R u65 Z67 65) 82)⟩,⟨Z917,Z4823,Z917,Z917⟩,⟨(R Z1761 u102 102),Z5652,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2762,(R Z6674 u44 44),Z2762,Z2762⟩⟩,⟨⟨(R Z272 u38 38),Z3620,Z7445,(R Z272 u38 38)⟩,⟨(R u88 Z1156 88),(R Z4989 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5915,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u49 Z2930 49),Z6806,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3829,(R Z7641 u94 94),Z459⟩,⟨Z1343,(R Z5150 u106 106),Z1343,Z1343⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨(R Z3096 u44 44),Z6899,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z689,Z4284,Z7755,Z689⟩,⟨Z1501,(R (R Z5434 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6470,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R Z3226 u94 94),(R Z7063 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z7306,(R u65 Z126 65)⟩,⟨(R u20 Z979 20),(R (R Z4874 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨(R Z2803 u102 102),Z6707,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3663,(R Z7481 u44 44),(R u15 Z320 15)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2128,Z6006,Z2128,Z2128⟩,⟨Z2977,Z6826,Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3866,(R Z7678 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨Z1393,Z5190,Z1393,Z1393⟩,⟨(R Z2371 u48 48),Z6234,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3116,Z6943,Z3116,Z3116⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4520 u38 38) u102 102),Z7783,(R Z720 u94 94)⟩,⟨Z1517,Z5509,Z1517,Z1517⟩,⟨(R u49 Z2610 49),(R Z6522 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3250 127),(R Z7096 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u112 Z3296 112) 127),(R Z7118 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4664 u106 106),Z7842,(R u79 Z749 79)⟩,⟨Z1619,(R (R Z5553 u38 38) u102 102),Z1619,Z1619⟩,⟨Z2678,Z6571,Z2678,Z2678⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3540,Z7359,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1070 u81 81),(R Z4939 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z1862 104),(R (R Z5760 u38 38) u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2855,Z6735,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z386 104),Z3722,Z7593,(R u104 Z386 104)⟩,⟨(R Z1282 u81 81),Z5086,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2212 u44 44),Z6055,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3014 u106 106),(R Z6851 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z587 u44 44),Z4020,(R Z7701 u94 94),(R Z587 u44 44)⟩,⟨Z1413,Z5361,Z1413,Z1413⟩,⟨(R u49 Z2510 49),(R Z6330 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3165 127),Z6992,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3352,(R Z7140 u44 44),(R (R u65 Z34 65) u81 81)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4767,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5599 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6619,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R Z7423 u94 94),(R u65 Z233 65)⟩,⟨(R u82 Z1109 82),(R Z4969 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1989,(R (R Z5804 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u104 Z2899 104),Z6776,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z420 1),Z3773,(R Z7624 u44 44),(R u1 Z420 1)⟩,⟨(R u82 Z1316 82),Z5127,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2276,Z6094,Z2276,Z2276⟩,⟨(R u127 Z3057 127),Z6881,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4116 u76 76),(R Z7731 u94 94),(R u79 Z656 79)⟩,⟨Z1470,Z5395,Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6435,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3201,Z7031,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3420,(R Z7166 u44 44),(R u82 (R u65 Z71 65) 82)⟩,⟨Z935,Z4839,Z935,Z935⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R Z2776 u38 38),(R Z6682 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z290,Z3637,Z7450,Z290⟩,⟨(R u88 Z1162 88),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2075 104),Z5958,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2946 113),Z6812,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z475,Z3842,(R Z7647 u44 44),Z475⟩,⟨Z1370,(R (R Z5157 u38 38) u102 102),Z1370,Z1370⟩,⟨(R Z2342 u111 111),Z6139,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3101,(R Z6921 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z693,Z4332,(R Z7759 u44 44),Z693⟩,⟨Z1505,Z5453,Z1505,Z1505⟩,⟨(R u113 Z2575 113),Z6479,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3232 63),Z7067,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z7332 u94 94),(R u65 Z130 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4888 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R u63 Z2808 63),Z6715,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,Z7487,(R u79 Z335 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R Z2134 u106 106),Z6015,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,(R Z6830 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z512,Z3875,Z7682,Z512⟩,⟨Z1397,(R (R Z5318 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u112 Z2378 112),Z6254,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3120,Z6962,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z727 15),(R Z4564 u106 106),(R Z7789 u44 44),(R u15 Z727 15)⟩,⟨Z1521,Z5518,Z1521,Z1521⟩,⟨(R u113 Z2624 113),(R Z6530 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R u112 Z3300 112) 127),(R (R Z7123 u44 44) u94 94),(R u1 Z14 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4737 u76 76),(R Z7848 u44 44),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1630 u24 24),(R (R Z5558 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2690,Z6587,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z195 1),Z3557,Z7367,(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),(R Z4944 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨(R Z2880 u40 40),Z6739,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3739,Z7597,(R u104 Z392 104)⟩,⟨(R Z1287 u81 81),Z5101,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R Z591 u44 44),(R Z4052 u76 76),(R (R Z7707 u44 44) u94 94),(R Z591 u44 44)⟩,⟨Z1427,(R (R Z5373 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3182,Z6997,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R Z7147 u44 44),(R u1 Z40 1)⟩,⟨(R u82 Z907 82),Z4799,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1727,(R (R Z5608 u38 38) u102 102),Z1727,Z1727⟩,⟨(R u113 Z2733 113),(R Z6654 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3604,Z7432,Z244⟩,⟨(R u88 Z1118 88),(R Z4977 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 Z2006 104),(R (R Z5814 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6782 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,Z7629,(R u65 Z437 65)⟩,⟨(R u82 Z1323 82),Z5136,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2300,Z6106,Z2300,Z2300⟩,⟨Z3068,Z6886,Z3068,Z3068⟩⟩,⟨⟨Z669,Z4152,(R Z7736 u44 44),Z669⟩,⟨Z1491,(R Z5402 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6443,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3209,Z7036,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,Z7170,(R u1 Z91 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨Z1788,(R (R Z5672 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2781,(R Z6687 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R Z297 u102 102),Z3644,Z7458,(R Z297 u102 102)⟩,⟨(R u88 Z1212 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6817,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z482,Z3849,Z7651,Z482⟩,⟨Z1377,(R (R Z5162 u38 38) u102 102),Z1377,Z1377⟩,⟨(R Z2347 u111 111),(R Z6151 u44 44),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3108,Z6930,Z3108,Z3108⟩⟩,⟨⟨Z704,(R (R Z4436 u38 38) u102 102),Z7763,Z704⟩,⟨Z1509,(R Z5466 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2595 49),(R Z6494 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3237 63),Z7072,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3510,Z7341,(R u20 Z147 20)⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨(R u104 Z1845 104),(R (R Z5720 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2823 63),(R Z6720 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z349,Z3688,Z7577,Z349⟩,⟨Z1251,(R (R Z5040 u76 76) u106 106),Z1251,Z1251⟩,⟨Z2143,Z6023,Z2143,Z2143⟩,⟨Z2989,(R Z6835 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z519 15),Z3880,Z7686,(R u15 Z519 15)⟩,⟨Z1401,Z5332,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6282,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,(R Z6971 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),Z4584,Z7795,(R u15 Z732 15)⟩,⟨Z1526,Z5522,Z1526,Z1526⟩,⟨(R u113 Z2635 113),Z6538,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7105,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7127 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4750 u76 76),Z7852,(R u15 Z763 15)⟩,⟨(R Z1655 u94 94),(R Z5569 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2697 u84 84),Z6595,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,Z7394,(R u1 Z206 1)⟩,⟨Z1086,(R Z4951 u76 76),Z1086,Z1086⟩,⟨(R Z1894 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6744,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z397 104),Z3746,Z7602,(R u104 Z397 104)⟩,⟨Z1292,(R (R Z5106 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R u63 Z3030 63),Z6870,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4080 u76 76),(R (R Z7723 u44 44) u94 94),(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5381,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),(R Z6407 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3190,Z7003,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R Z7158 u44 44),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z4816,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1736,(R (R Z5622 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2744 113),Z6663,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,Z3616,(R Z7441 u94 94),Z268⟩,⟨Z1142,(R Z4981 u76 76),Z1142,Z1142⟩,⟨(R Z2029 u111 111),(R Z5822 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2917 49),(R Z6788 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7634 u94 94),(R u65 Z447 65)⟩,⟨Z1330,(R Z5141 u106 106),Z1330,Z1330⟩,⟨Z2326,Z6122,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z6891,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z682,(R Z4164 u106 106),(R Z7743 u44 44),Z682⟩,⟨(R Z1495 u94 94),Z5423,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z6454,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3217,(R Z7057 u94 94),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z7296 u94 94),(R u65 Z115 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z4869 u38 38) u102 102) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1799,(R (R Z5677 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2797,Z6698,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z309 15),Z3651,Z7465,(R u15 Z309 15)⟩,⟨(R u88 Z1222 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨Z2966,Z6821,Z2966,Z2966⟩⟩,⟨⟨Z491,Z3860,Z7664,Z491⟩,⟨Z1388,(R Z5175 u106 106),Z1388,Z1388⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3112,(R Z6935 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z712,Z4468,Z7767,Z712⟩,⟨Z1513,(R (R Z5479 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2606 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3244 63),Z7079,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3521,(R (R Z7348 u44 44) u94 94),(R u20 Z158 20)⟩,⟨Z1048,(R Z4910 u76 76),Z1048,Z1048⟩,⟨Z1852,(R Z5736 u106 106),Z1852,Z1852⟩,⟨(R u127 Z2837 127),Z6725,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3703,(R (R Z7583 u44 44) u94 94),(R Z374 u24 24)⟩,⟨Z1259,(R Z5056 u76 76),Z1259,Z1259⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨Z2995,Z6840,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R Z7691 u94 94),(R u79 Z555 79)⟩,⟨(R u20 Z1405 20),Z5340,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u112 Z2492 112),Z6302,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4604 u38 38) u102 102),Z7815,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R Z6551 u44 44),Z2652,Z2652⟩,⟨(R u63 Z3269 63),Z7109,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u112 Z3293 112) 127),Z7115,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4628,Z7839,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5550,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2665 20),Z6563,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3536,Z7354,(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,(R Z4919 u76 76),Z1058,Z1058⟩,⟨(R u104 Z1857 104),(R (R Z5756 u38 38) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2849 127),Z6730,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3716,Z7588,(R (R Z379 u24 24) u40 40)⟩,⟨Z1267,Z5078,Z1267,Z1267⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3009,Z6846,Z3009,Z3009⟩⟩,⟨⟨Z576,Z4000,(R Z7696 u94 94),Z576⟩,⟨Z1410,Z5352,Z1410,Z1410⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6317,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u127 Z3162 127),(R Z6989 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,Z7134,(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4759 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5589 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6611 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R Z7418 u44 44),(R u65 Z226 65)⟩,⟨(R u88 Z1105 88),(R Z4966 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z1920 u102 102),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6768 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,(R Z7618 u44 44),(R u1 Z411 1)⟩,⟨Z1301,(R (R Z5118 u38 38) u102 102),Z1301,Z1301⟩,⟨(R Z2241 u111 111),Z6087,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3050 127),(R Z6877 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4092 u76 76),(R Z7728 u94 94),(R u79 Z646 79)⟩,⟨Z1454,(R (R Z5388 u38 38) u102 102),Z1454,Z1454⟩,⟨(R u113 Z2532 113),Z6419,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3198,(R Z7028 u44 44),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R Z7163 u44 44),(R u65 Z68 65)⟩,⟨(R u20 Z922 20),Z4825,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1762 u106 106),Z5653,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2768,(R Z6675 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R Z273 u38 38),Z3632,Z7447,(R Z273 u38 38)⟩,⟨(R u88 Z1158 88),(R Z4990 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2066 104),(R Z5935 u44 44),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),(R Z6807 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z465,Z3830,(R Z7642 u94 94),Z465⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨Z2338,Z6131,Z2338,Z2338⟩,⟨(R Z3097 u44 44),Z6900,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z690,Z4292,Z7756,Z690⟩,⟨Z1502,Z5442,Z1502,Z1502⟩,⟨(R u113 Z2572 113),(R Z6474 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3227 u94 94),Z7064,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R Z7321 u94 94),(R u65 Z127 65)⟩,⟨(R u20 Z980 20),(R (R Z4875 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1817,Z5705,Z1817,Z1817⟩,⟨(R Z2804 u102 102),Z6710,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3665,(R Z7482 u44 44),(R u79 Z328 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z6007,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,Z6827,Z2978,Z2978⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3868,(R Z7679 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R (R Z2372 u38 38) u48 48),Z6242,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3117,Z6945,Z3117,Z3117⟩⟩,⟨⟨(R Z721 u94 94),Z4548,Z7785,(R Z721 u94 94)⟩,⟨Z1518,Z5510,Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z6525 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3252 127),Z7097,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3297 127),(R Z7119 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4684,(R Z7845 u44 44),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),(R (R Z5554 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,Z6579,Z2681,Z2681⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3542,Z7360,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1071 u81 81),(R Z4941 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z1863 104),(R Z5771 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3733,Z7594,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1283 u81 81),Z5087,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2214 u44 44),(R Z6058 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3015 u106 106),Z6852,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4021 u106 106),(R Z7702 u94 94),(R Z588 u44 44)⟩,⟨(R u20 Z1414 20),Z5363,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2511 49),(R Z6331 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3166 127),Z6993,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,Z7141,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4789,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z7426,(R u65 Z237 65)⟩,⟨Z1112,(R (R (R Z4970 u38 38) u76 76) u102 102),Z1112,Z1112⟩,⟨(R Z2001 u40 40),(R (R Z5806 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6777,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z423 1),Z3774,(R Z7625 u44 44),(R u1 Z423 1)⟩,⟨Z1317,Z5128,Z1317,Z1317⟩,⟨(R u112 Z2285 112),Z6095,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3061 127),Z6882,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4132,(R Z7732 u94 94),(R u79 Z657 79)⟩,⟨Z1471,(R Z5397 u106 106),Z1471,Z1471⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6438,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3202,Z7033,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7167,Z88⟩,⟨Z936,(R (R Z4840 u38 38) u102 102),Z936,Z936⟩,⟨Z1783,Z5662,Z1783,Z1783⟩,⟨(R Z2777 u38 38),(R Z6683 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z294,Z3639,Z7451,Z294⟩,⟨Z1181,(R Z5001 u76 76),Z1181,Z1181⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5959,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u113 Z2947 113),(R Z6813 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z3845,Z7648,Z478⟩,⟨Z1371,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1371,Z1371⟩,⟨(R Z2343 u111 111),Z6146,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3105,Z6922,Z3105,Z3105⟩⟩,⟨⟨Z694,(R (R Z4336 u38 38) u102 102),(R Z7760 u44 44),Z694⟩,⟨Z1506,(R (R Z5455 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6482,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3233 63),Z7069,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z139,Z3465,Z7333,Z139⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4891,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1828,(R (R Z5717 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u63 Z2811 63),Z6716,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3680,Z7488,(R u79 Z340 79)⟩,⟨Z1235,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨Z2135,Z6018,Z2135,Z2135⟩,⟨Z2986,(R Z6831 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z513 15),Z3876,Z7683,(R u15 Z513 15)⟩,⟨Z1398,Z5327,Z1398,Z1398⟩,⟨Z2384,Z6255,Z2384,Z2384⟩,⟨Z3121,(R Z6966 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z728 15),Z4568,(R Z7790 u44 44),(R u15 Z728 15)⟩,⟨Z1522,Z5519,Z1522,Z1522⟩,⟨(R u113 Z2632 113),(R Z6531 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3257 127),(R Z7102 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7124 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4740 u76 76),Z7849,(R u15 Z759 15)⟩,⟨(R Z1631 u24 24),Z5560,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2694,Z6590,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z199 1),Z3559,Z7387,(R u1 Z199 1)⟩,⟨Z1076,(R (R Z4945 u76 76) u106 106),Z1076,Z1076⟩,⟨Z1887,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1887,Z1887⟩,⟨(R Z2881 u24 24),Z6740,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),Z3741,Z7599,(R u88 Z393 88)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2223,Z6063,Z2223,Z2223⟩,⟨(R u63 Z3023 63),Z6861,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,(R Z4060 u76 76),(R (R Z7718 u44 44) u94 94),Z618⟩,⟨Z1433,(R Z5375 u106 106),Z1433,Z1433⟩,⟨(R u49 Z2521 49),Z6347,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3184,Z6998,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7149,(R u1 Z42 1)⟩,⟨(R u82 Z908 82),(R (R Z4804 u38 38) u102 102),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1733 u38 38),Z5611,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6655 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3613,(R Z7434 u94 94),Z247⟩,⟨(R u82 Z1121 82),(R Z4978 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z2007 104),(R (R Z5815 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6783,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,Z7631,(R u65 Z440 65)⟩,⟨Z1324,Z5137,Z1324,Z1324⟩,⟨Z2312,Z6107,Z2312,Z2312⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨Z671,(R (R Z4153 u38 38) u102 102),Z7737,Z671⟩,⟨Z1492,Z5415,Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3211,Z7053,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z7171,(R u1 Z92 1)⟩,⟨Z962,(R (R Z4859 u38 38) u102 102),Z962,Z962⟩,⟨Z1789,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1789,Z1789⟩,⟨Z2788,Z6691,Z2788,Z2788⟩⟩,⟨⟨(R Z298 u102 102),Z3645,Z7459,(R Z298 u102 102)⟩,⟨(R u88 Z1216 88),(R Z5010 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2096,(R Z5985 u94 94),Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z6818 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z483,Z3854,(R Z7655 u44 44),Z483⟩,⟨Z1381,(R (R Z5163 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2348,Z6154,Z2348,Z2348⟩,⟨Z3109,Z6931,Z3109,Z3109⟩⟩,⟨⟨Z706,(R Z4444 u106 106),Z7764,Z706⟩,⟨Z1510,(R (R Z5473 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2596 49),(R Z6495 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3238 63),Z7074,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3512,Z7342,(R u20 Z149 20)⟩,⟨Z1044,(R Z4905 u76 76),Z1044,Z1044⟩,⟨(R u104 Z1849 104),(R (R Z5722 u38 38) u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2826 63),Z6721,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3697,(R Z7578 u94 94),Z353⟩,⟨Z1254,(R (R Z5041 u76 76) u106 106),Z1254,Z1254⟩,⟨Z2144,Z6025,Z2144,Z2144⟩,⟨Z2990,(R Z6836 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),Z3881,Z7687,(R u15 Z531 15)⟩,⟨(R u20 Z1402 20),(R Z5333 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6286,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3125 63),Z6972,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4592 u38 38) u102 102),(R Z7809 u44 44),(R u15 Z734 15)⟩,⟨Z1553,(R (R Z5523 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6539,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3265 63),Z7106,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7128,(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4754,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1659,(R Z5571 u106 106),Z1659,Z1659⟩,⟨(R Z2698 u84 84),Z6598,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3575,Z7395,(R u1 Z211 1)⟩,⟨Z1096,(R Z4952 u76 76),Z1096,Z1096⟩,⟨(R Z1896 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6745,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3747,Z7603,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1294,(R Z5108 u106 106),Z1294,Z1294⟩,⟨(R Z2236 u111 111),Z6079,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3036 63),Z6871,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4084 u76 76),(R (R Z7724 u44 44) u94 94),(R u15 Z630 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5382 u38 38) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3194,Z7006,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3394,Z7159,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R Z4817 u38 38) u102 102),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R Z1737 u38 38),(R (R Z5624 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),Z6666,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3617,(R Z7442 u94 94),(R Z269 u38 38)⟩,⟨Z1148,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1148,Z1148⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5842 u106 106),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u49 Z2920 49),Z6790,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R (R Z7638 u44 44) u94 94),(R u65 Z449 65)⟩,⟨(R u82 Z1334 82),Z5146,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2327,(R Z6125 u94 94),Z2327,Z2327⟩,⟨Z3093,Z6895,Z3093,Z3093⟩⟩,⟨⟨Z683,Z4168,Z7745,Z683⟩,⟨(R Z1496 u94 94),Z5428,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2568 113),Z6455,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3220,Z7058,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,Z7297,(R u65 Z116 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4870 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1812,(R (R Z5678 u38 38) u102 102),Z1812,Z1812⟩,⟨(R Z2800 u102 102),Z6702,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3652,Z7466,(R u15 Z315 15)⟩,⟨(R u88 Z1223 88),(R Z5018 u76 76),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨Z2968,Z6823,Z2968,Z2968⟩⟩,⟨⟨Z502,Z3861,(R Z7673 u44 44),Z502⟩,⟨Z1389,(R Z5176 u106 106),Z1389,Z1389⟩,⟨Z2367,Z6162,Z2367,Z2367⟩,⟨Z3113,Z6936,Z3113,Z3113⟩⟩,⟨⟨Z715,(R (R Z4480 u38 38) u102 102),Z7768,Z715⟩,⟨Z1514,(R Z5481 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2607 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3247 63),Z7080,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z159,Z3522,(R Z7350 u94 94),Z159⟩,⟨Z1049,(R Z4911 u76 76),Z1049,Z1049⟩,⟨Z1853,(R Z5737 u106 106),Z1853,Z1853⟩,⟨(R u127 Z2840 127),(R Z6726 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3706,(R Z7584 u94 94),(R Z375 u40 40)⟩,⟨Z1260,Z5074,Z1260,Z1260⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨Z2998,Z6842,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R (R Z7692 u44 44) u94 94),(R u79 Z556 79)⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨(R u112 Z2493 112),(R Z6306 u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4612 u38 38) u102 102),(R Z7834 u44 44),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2654 20),Z6555,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u63 Z3271 63),Z7110,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3294 127),Z7116,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4640,Z7840,(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5551 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u20 Z2666 20),Z6566,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z189 u76 76),Z3538,Z7356,(R Z189 u76 76)⟩,⟨Z1063,(R Z4920 u76 76),Z1063,Z1063⟩,⟨Z1858,(R (R Z5758 u38 38) u102 102),Z1858,Z1858⟩,⟨(R u127 Z2850 127),Z6732,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3718,Z7589,(R u88 Z382 88)⟩,⟨Z1268,(R (R Z5079 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2204,Z6051,Z2204,Z2204⟩,⟨(R Z3012 u106 106),Z6847,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z579,Z4012,(R Z7699 u94 94),Z579⟩,⟨(R u20 Z1411 20),Z5353,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6318,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3163 127),(R Z6990 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z7135,(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4761 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5597,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z7421,(R u65 Z227 65)⟩,⟨(R u88 Z1106 88),(R Z4967 u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z1922 u102 102),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2897 104),Z6769,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,Z7621,(R u1 Z414 1)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨(R u112 Z2273 112),Z6090,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3051 127),Z6878,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4100 u76 76),(R Z7729 u94 94),(R u79 Z647 79)⟩,⟨Z1464,(R (R Z5389 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6426,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3199,(R Z7029 u44 44),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3417,(R Z7164 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z924 20),(R (R Z4829 u38 38) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5654 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2774 u38 38),(R Z6678 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z281,Z3633,(R Z7448 u44 44),Z281⟩,⟨(R u88 Z1159 88),(R Z4991 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5954,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u113 Z2940 113),Z6808,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z3831,Z7643,Z471⟩,⟨Z1366,Z5155,Z1366,Z1366⟩,⟨Z2339,Z6135,Z2339,Z2339⟩,⟨Z3099,Z6917,Z3099,Z3099⟩⟩,⟨⟨Z691,Z4320,Z7757,Z691⟩,⟨Z1503,Z5443,Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R Z6475 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3228 u94 94),Z7065,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R Z7327 u44 44),(R u65 Z128 65)⟩,⟨(R u20 Z990 20),(R Z4883 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,(R (R Z5708 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2805 u102 102),Z6711,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,Z7485,(R u79 Z331 79)⟩,⟨(R u88 Z1232 88),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2131 u106 106),(R Z6010 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2979,Z6828,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u106 106),Z3873,(R Z7680 u44 44),(R Z510 u106 106)⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨(R (R Z2374 u38 38) u48 48),Z6246,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3118,(R Z6960 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4556 u38 38) u102 102),Z7786,(R Z722 u94 94)⟩,⟨Z1519,(R (R Z5512 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2622 113),(R Z6526 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3253 127),Z7098,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u112 Z3298 112) 127),(R Z7120 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4733 u76 76),(R Z7846 u44 44),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),(R (R Z5556 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2684,(R Z6582 u44 44),Z2684,Z2684⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3543,Z7361,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1072 u81 81),(R Z4942 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1864,(R Z5772 u106 106),Z1864,Z1864⟩,⟨Z2860,(R Z6737 u94 94),Z2860,Z2860⟩⟩,⟨⟨Z390,Z3735,Z7595,Z390⟩,⟨(R Z1285 u81 81),Z5090,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2217,(R Z6059 u94 94),Z2217,Z2217⟩,⟨(R Z3016 u106 106),Z6854,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4024 u106 106),(R Z7703 u94 94),(R Z589 u44 44)⟩,⟨Z1421,(R (R Z5364 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,Z6995,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z7142,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4790 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6626,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3598,(R Z7429 u44 44),(R u65 Z238 65)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z4972 u76 76) u106 106),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5808 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),Z6780,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R Z7626 u44 44),(R u1 Z426 1)⟩,⟨Z1318,(R (R Z5129 u38 38) u102 102),Z1318,Z1318⟩,⟨(R (R Z2292 u76 76) u106 106),Z6098,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3062 127),Z6883,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4136,Z7733,(R u79 Z658 79)⟩,⟨Z1473,(R Z5400 u106 106),Z1473,Z1473⟩,⟨Z2541,Z6441,Z2541,Z2541⟩,⟨Z3203,Z7034,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7168,(R u1 Z89 1)⟩,⟨Z937,Z4848,Z937,Z937⟩,⟨Z1786,(R (R Z5663 u38 38) u102 102),Z1786,Z1786⟩,⟨(R Z2778 u38 38),(R Z6685 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3641,Z7452,(R Z295 u102 102)⟩,⟨(R u88 Z1210 88),(R Z5002 u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5970,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6815,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z480,Z3847,Z7649,Z480⟩,⟨Z1375,(R (R Z5159 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2344 u111 111),Z6147,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3106,(R Z6927 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z695,Z4428,(R Z7761 u44 44),Z695⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6486,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3234 63),Z7070,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7335,Z141⟩,⟨Z1023,Z4893,Z1023,Z1023⟩,⟨Z1834,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1834,Z1834⟩,⟨(R u63 Z2814 63),Z6718,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,(R Z7567 u94 94),(R u79 Z343 79)⟩,⟨Z1236,(R (R Z5029 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2141,Z6019,Z2141,Z2141⟩,⟨Z2987,(R Z6833 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z517 15),Z3877,Z7684,(R u15 Z517 15)⟩,⟨(R u20 Z1399 20),Z5330,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 Z2390 112),(R Z6275 u44 44),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3122,Z6969,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z730 15),Z4572,Z7793,(R u15 Z730 15)⟩,⟨Z1523,Z5520,Z1523,Z1523⟩,⟨(R u113 Z2633 113),Z6534,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3259 127),Z7103,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7125 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7850,(R u15 Z760 15)⟩,⟨(R u88 Z1649 88),Z5563,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),Z6591,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3560,(R Z7389 u44 44),(R u1 Z200 1)⟩,⟨Z1084,(R Z4946 u76 76),Z1084,Z1084⟩,⟨(R Z1892 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6742,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z3742,(R Z7600 u44 44),(R u104 Z394 104)⟩,⟨Z1289,Z5104,Z1289,Z1289⟩,⟨Z2224,Z6067,Z2224,Z2224⟩,⟨(R u63 Z3024 63),Z6862,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4064 u76 76),(R Z7720 u94 94),(R u15 Z619 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5379,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3186,Z6999,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z7150,(R u1 Z44 1)⟩,⟨(R u82 Z910 82),Z4813,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1734 u38 38),(R (R Z5617 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2739 113),Z6659,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3614,(R Z7436 u94 94),Z249⟩,⟨Z1129,(R Z4979 u76 76),Z1129,Z1129⟩,⟨(R u104 Z2009 104),(R (R Z5816 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6784,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3817,Z7632,(R u65 Z441 65)⟩,⟨(R u82 Z1328 82),Z5138,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨Z3073,Z6889,Z3073,Z3073⟩⟩,⟨⟨Z676,(R (R Z4155 u38 38) u102 102),Z7739,Z676⟩,⟨Z1493,Z5417,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z6450 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3214,Z7055,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,Z7172,(R u1 Z100 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4861 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1791,(R (R Z5674 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2790,Z6695,Z2790,Z2790⟩⟩,⟨⟨(R Z299 u102 102),Z3647,(R Z7463 u44 44),(R Z299 u102 102)⟩,⟨(R u88 Z1217 88),(R Z5011 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2099,(R Z5986 u94 94),Z2099,Z2099⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,Z3858,Z7657,Z484⟩,⟨Z1382,(R (R Z5164 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2354,Z6155,Z2354,Z2354⟩,⟨Z3110,Z6933,Z3110,Z3110⟩⟩,⟨⟨Z708,Z4460,Z7765,Z708⟩,⟨Z1511,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2597 49),(R Z6498 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3239 63),(R Z7077 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z150,Z3515,(R Z7343 u94 94),Z150⟩,⟨Z1045,(R Z4908 u76 76),Z1045,Z1045⟩,⟨(R u104 Z1850 104),(R (R Z5723 u38 38) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2829,Z6722,Z2829,Z2829⟩⟩,⟨⟨Z354,Z3699,(R Z7579 u94 94),Z354⟩,⟨Z1256,(R Z5054 u76 76),Z1256,Z1256⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨Z2991,(R Z6837 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),Z3882,(R Z7688 u94 94),(R u79 Z550 79)⟩,⟨(R u20 Z1403 20),Z5334,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),(R Z6977 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7811 u44 44),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5532,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6546,Z2645,Z2645⟩,⟨(R u63 Z3266 63),(R Z7107 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7131,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4756,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5574,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2699 u84 84),Z6599,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3577,(R Z7412 u94 94),(R u1 Z213 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1897,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1897,Z1897⟩,⟨Z2886,Z6746,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3749,Z7604,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1295,Z5112,Z1295,Z1295⟩,⟨(R Z2237 u111 111),(R Z6082 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3037 63),Z6873,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4085 u38 38) u76 76) u102 102),(R (R Z7725 u44 44) u94 94),(R u15 Z631 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5383 u38 38) u102 102) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),Z6411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3195,(R Z7011 u44 44),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,Z7160,(R u65 Z65 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4818,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5636 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2750,Z6667,Z2750,Z2750⟩⟩,⟨⟨(R Z270 u38 38),Z3618,(R Z7443 u94 94),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2063 104),(R Z5850 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),Z6791,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3827,(R Z7639 u94 94),(R u65 Z450 65)⟩,⟨(R Z1337 u94 94),Z5147,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2328,(R Z6126 u94 94),Z2328,Z2328⟩,⟨(R Z3094 u44 44),(R Z6896 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z685,Z4276,Z7746,Z685⟩,⟨(R Z1497 u94 94),Z5430,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2569 113),Z6458,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3224,Z7060,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7299,(R u65 Z117 65)⟩,⟨(R Z969 u81 81),(R (R Z4871 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1813,(R (R Z5679 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2801,Z6703,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z317 15),Z3654,Z7467,(R u15 Z317 15)⟩,⟨(R u88 Z1224 88),(R Z5019 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2108,Z5994,Z2108,Z2108⟩,⟨Z2971,(R Z6824 u44 44),Z2971,Z2971⟩⟩,⟨⟨(R Z506 u76 76),Z3863,Z7674,(R Z506 u76 76)⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u48 48),Z6163,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3114,Z6938,Z3114,Z3114⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4517 u38 38) u102 102),Z7770,(R Z718 u94 94)⟩,⟨Z1515,(R Z5491 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2608 49),(R Z6519 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3524,(R Z7351 u94 94),(R u20 Z160 20)⟩,⟨Z1051,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1051,Z1051⟩,⟨Z1854,(R (R Z5753 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u127 Z2841 127),Z6727,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3707,(R Z7585 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1262,Z5075,Z1262,Z1262⟩,⟨Z2155,Z6038,Z2155,Z2155⟩,⟨Z3002,(R Z6843 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),Z3934,(R Z7693 u94 94),(R u79 Z557 79)⟩,⟨Z1407,Z5344,Z1407,Z1407⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6310,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u127 Z3152 127),(R Z6982 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4613 u38 38) u102 102),(R Z7835 u44 44),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5542 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2656 20),Z6558,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u63 Z3273 63),Z7112,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3295 127),Z7117,(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R Z4652 u106 106),Z7841,(R u79 Z748 79)⟩,⟨Z1618,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1618,Z1618⟩,⟨(R u20 Z2667 20),Z6567,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R Z190 u84 84),Z3539,(R Z7357 u44 44),(R Z190 u84 84)⟩,⟨Z1064,(R Z4938 u76 76),Z1064,Z1064⟩,⟨(R u104 Z1861 104),(R (R Z5759 u38 38) u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2852 127),Z6733,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3719,(R Z7592 u44 44),(R u104 Z383 104)⟩,⟨Z1280,(R Z5081 u106 106),Z1280,Z1280⟩,⟨Z2205,Z6054,Z2205,Z2205⟩,⟨Z3013,Z6850,Z3013,Z3013⟩⟩,⟨⟨Z586,(R (R Z4016 u38 38) u102 102),(R (R Z7700 u44 44) u94 94),Z586⟩,⟨(R u20 Z1412 20),(R (R Z5354 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2509 49),Z6319,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),(R Z6991 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z7136,(R u65 Z32 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4765,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6618,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,Z7422,(R u65 Z232 65)⟩,⟨(R u82 Z1108 82),(R Z4968 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1977,(R (R Z5802 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u88 Z2898 88),(R Z6774 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3771,Z7622,(R u1 Z415 1)⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨(R u112 Z2274 112),Z6091,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3056 127),Z6880,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4112 u76 76),(R Z7730 u94 94),(R u79 Z648 79)⟩,⟨Z1465,(R Z5390 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6430 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3200,(R Z7030 u44 44),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R Z7165 u44 44),(R u65 Z70 65)⟩,⟨(R u20 Z926 20),Z4838,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1765,(R Z5656 u106 106),Z1765,Z1765⟩,⟨Z2775,(R Z6679 u44 44),Z2775,Z2775⟩⟩,⟨⟨Z287,Z3635,Z7449,Z287⟩,⟨(R u88 Z1161 88),(R Z4992 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5955,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u113 Z2943 113),Z6809,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3832,Z7646,Z472⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨Z2340,Z6138,Z2340,Z2340⟩,⟨Z3100,Z6920,Z3100,Z3100⟩⟩,⟨⟨Z692,Z4323,Z7758,Z692⟩,⟨Z1504,(R (R Z5445 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6478,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R Z3229 u94 94),Z7066,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,Z7331,(R u65 Z129 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4887 u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1821,Z5715,Z1821,Z1821⟩,⟨Z2806,Z6713,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3668,Z7486,(R u79 Z334 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6011 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,(R Z6829 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3874,(R Z7681 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),Z5313,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 Z2377 112),(R Z6250 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3119,Z6961,Z3119,Z3119⟩⟩,⟨⟨(R Z723 u94 94),Z4560,(R Z7788 u44 44),(R Z723 u94 94)⟩,⟨Z1520,(R Z5514 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2623 113),(R Z6527 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3254 127),Z7099,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3299 127),(R Z7122 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4735 u76 76),(R Z7847 u44 44),(R u79 Z754 79)⟩,⟨Z1629,(R (R Z5557 u38 38) u102 102),Z1629,Z1629⟩,⟨Z2687,(R Z6583 u44 44),Z2687,Z2687⟩⟩,⟨⟨Z194,Z3553,(R Z7365 u44 44),Z194⟩,⟨(R Z1074 u81 81),(R (R (R Z4943 u38 38) u76 76) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1868,(R Z5773 u106 106),Z1868,Z1868⟩,⟨Z2870,Z6738,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z391 88),Z3737,Z7596,(R u88 Z391 88)⟩,⟨(R Z1286 u81 81),(R (R Z5093 u38 38) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2218,Z6061,Z2218,Z2218⟩,⟨(R Z3017 u106 106),Z6855,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4040,(R Z7704 u94 94),(R Z590 u44 44)⟩,⟨Z1424,Z5371,Z1424,Z1424⟩,⟨(R u49 Z2515 49),Z6343,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,(R Z6996 u44 44),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7144,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4792 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1726,Z5607,Z1726,Z1726⟩,⟨(R u113 Z2732 113),Z6627,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3602,Z7431,(R u65 Z239 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z4976 u76 76),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5810 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),Z6781,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,Z7628,(R u65 Z434 65)⟩,⟨(R u82 Z1322 82),(R Z5131 u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2295,Z6099,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6885,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4140,Z7735,(R u79 Z660 79)⟩,⟨Z1490,(R Z5401 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6442,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3208,Z7035,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,Z7169,(R u1 Z90 1)⟩,⟨Z960,(R (R Z4850 u38 38) u102 102),Z960,Z960⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨(R Z2779 u38 38),(R Z6686 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3642,Z7453,(R Z296 u102 102)⟩,⟨(R u88 Z1211 88),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6816,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,Z3848,Z7650,Z481⟩,⟨Z1376,(R (R Z5160 u38 38) u102 102),Z1376,Z1376⟩,⟨(R Z2345 u111 111),(R Z6150 u44 44),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3107,Z6929,Z3107,Z3107⟩⟩,⟨⟨Z702,Z4432,(R Z7762 u44 44),Z702⟩,⟨Z1508,(R (R Z5464 u38 38) u102 102),Z1508,Z1508⟩,⟨Z2594,Z6490,Z2594,Z2594⟩,⟨(R u63 Z3235 63),(R Z7071 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z146,Z3508,(R Z7338 u44 44),Z146⟩,⟨Z1025,Z4902,Z1025,Z1025⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5719 u38 38) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6719,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7573 u44 44),(R u79 Z346 79)⟩,⟨Z1242,(R (R Z5039 u76 76) u106 106),Z1242,Z1242⟩,⟨Z2142,Z6022,Z2142,Z2142⟩,⟨Z2988,(R (R Z6834 u44 44) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z518 15),Z3879,Z7685,(R u15 Z518 15)⟩,⟨Z1400,(R (R Z5331 u38 38) u102 102),Z1400,Z1400⟩,⟨(R (R Z2399 u102 102) u106 106),Z6279,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3123,Z6970,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z731 15),Z4580,Z7794,(R u15 Z731 15)⟩,⟨Z1525,Z5521,Z1525,Z1525⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3261 127),Z7104,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7126 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z4744 u76 76) u106 106),Z7851,(R u15 Z761 15)⟩,⟨(R u88 Z1650 88),Z5565,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),Z6594,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3561,(R Z7391 u44 44),(R u1 Z201 1)⟩,⟨Z1085,(R Z4950 u76 76),Z1085,Z1085⟩,⟨(R Z1893 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6743 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3745,Z7601,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1291,Z5105,Z1291,Z1291⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R Z6869 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4072 u76 76),(R Z7722 u94 94),(R u15 Z621 15)⟩,⟨(R Z1442 u84 84),Z5380,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),(R Z6405 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3188,Z7000,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,Z7151,(R u65 Z62 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z4815,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨(R Z1735 u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2743 113),Z6662,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3615,(R (R Z7439 u44 44) u94 94),Z261⟩,⟨Z1141,(R Z4980 u76 76),Z1141,Z1141⟩,⟨(R u104 Z2010 104),(R Z5818 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),Z6785,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3820,(R Z7633 u94 94),(R u65 Z446 65)⟩,⟨(R u82 Z1329 82),(R (R Z5139 u38 38) u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨Z3086,(R Z6890 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z677,(R (R Z4156 u38 38) u102 102),Z7740,Z677⟩,⟨(R Z1494 u94 94),(R (R Z5422 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6451 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3215,Z7056,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z7295,(R u1 Z104 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z4866,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1796,(R (R Z5675 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2794,Z6697,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z308 15),Z3649,Z7464,(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,(R Z5987 u94 94),Z2104,Z2104⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨Z485,Z3859,(R Z7662 u44 44),Z485⟩,⟨Z1387,Z5171,Z1387,Z1387⟩,⟨Z2355,Z6158,Z2355,Z2355⟩,⟨Z3111,Z6934,Z3111,Z3111⟩⟩,⟨⟨Z710,Z4464,Z7766,Z710⟩,⟨Z1512,(R (R Z5478 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2598 49),(R Z6503 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3241 63),Z7078,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3517,(R Z7344 u94 94),(R u20 Z153 20)⟩,⟨Z1046,(R Z4909 u76 76),Z1046,Z1046⟩,⟨(R u104 Z1851 104),(R (R Z5724 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2834 127),Z6723,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3701,(R Z7582 u94 94),Z364⟩,⟨Z1257,(R Z5055 u76 76),Z1257,Z1257⟩,⟨Z2146,Z6027,Z2146,Z2146⟩,⟨Z2992,(R Z6838 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z3883,(R Z7689 u94 94),(R u79 Z551 79)⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6298,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u63 Z3128 63),Z6978,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4600 u38 38) u102 102),Z7814,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5533 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩,⟨(R u63 Z3268 63),Z7108,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R Z7132 u44 44),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5585,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3578,Z7413,(R u65 Z221 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4959 u76 76) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z1918 u102 102),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2891 104),Z6747,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z406,Z3756,Z7610,Z406⟩,⟨Z1298,Z5115,Z1298,Z1298⟩,⟨(R Z2238 u111 111),(R Z6083 u44 44),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3045 127),(R Z6875 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7726 u44 44) u94 94),(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5384 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6414,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3196,Z7026,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3397,Z7161,(R u65 Z66 65)⟩,⟨(R u82 (R Z915 u81 81) 82),(R Z4819 u106 106),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5642,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2753,Z6670,Z2753,Z2753⟩⟩,⟨⟨(R Z271 u38 38),Z3619,Z7444,(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4986 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5872,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u49 Z2927 49),Z6792,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3828,(R Z7640 u94 94),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5148 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2329,(R Z6127 u94 94),Z2329,Z2329⟩,⟨(R Z3095 u44 44),Z6898,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z688,(R (R Z4280 u38 38) u102 102),(R Z7754 u44 44),Z688⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6462,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3225 u94 94),Z7062,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7305,(R u65 Z118 65)⟩,⟨(R u20 Z978 20),(R (R Z4873 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1814,(R Z5692 u106 106),Z1814,Z1814⟩,⟨(R Z2802 u102 102),Z6706,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3661,(R Z7480 u44 44),(R u15 Z318 15)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2122,Z5999,Z2122,Z2122⟩,⟨Z2976,Z6825,Z2976,Z2976⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3864,Z7677,(R (R Z507 u76 76) u106 106)⟩,⟨Z1392,Z5180,Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u48 48),Z6166,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3115,(R Z6941 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z719,(R (R Z4519 u38 38) u102 102),(R Z7782 u44 44),Z719⟩,⟨Z1516,Z5508,Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R Z6521 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3249 127),Z7095,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3525,(R Z7352 u94 94),(R u20 Z161 20)⟩,⟨Z1052,(R (R Z4914 u76 76) u106 106),Z1052,Z1052⟩,⟨(R u104 Z1855 104),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2846 127),Z6728,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3710,(R Z7586 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1264,Z5076,Z1264,Z1264⟩,⟨Z2156,Z6039,Z2156,Z2156⟩,⟨Z3004,Z6844,Z3004,Z3004⟩⟩,⟨⟨(R Z562 u76 76),(R Z3976 u76 76),(R Z7694 u94 94),(R Z562 u76 76)⟩,⟨(R u20 Z1408 20),Z5350,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6311,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3153 127),(R Z6983 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4616 u38 38) u102 102),(R Z7836 u44 44),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5544 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2660 20),Z6559,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨(R u127 Z3291 127),(R Z7113 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36358 ok36358)
