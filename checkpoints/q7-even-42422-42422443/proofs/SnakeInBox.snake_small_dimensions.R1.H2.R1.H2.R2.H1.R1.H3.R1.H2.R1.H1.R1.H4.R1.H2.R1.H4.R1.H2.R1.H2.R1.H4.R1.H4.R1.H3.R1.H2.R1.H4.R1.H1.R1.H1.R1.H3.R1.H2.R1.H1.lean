import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 57349) (lf 57349)) (node (lf 85837127663781805736280084) (lf 8855355973274968883224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429913244) (lf 1004406080123928584) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925351) (lf 81373255860236) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3309867) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15100813457) (lf 98967723868206) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 97867541135396) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301723143) (lf 3293533) (lf 5301723143) (lf 5301723143)) (node (lf 16107700368) (lf 113261777895476) (lf 16107700368) (lf 16107700368)) (node (lf 14832787653) (lf 990896933999181884) (lf 14832787653) (lf 14832787653)) (node (lf 68727597867061) (lf 107764756545596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268876933) (lf 85771570872336) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 7600977391653600460852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057755) (lf 6051162634893771505672) (lf 68725987057755) (lf 68725987057755)) (lf 16846119099))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 121508719730837) (lf 113260167282716) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 1099000913752653832) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 882782500026875916) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300426) (lf 105014367191076) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13429734148749317144652) (lf 115459727441956) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10035172900632860393480) (lf 3211625) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620322962) (lf 109964048269376) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1044942878508122180) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 115461874925636) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159251) (lf 9150485859658302554128) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 6567779555349635563528) (lf 123709890977997) (lf 123709890977997)) (lf 139105067245757))) (node (node (node (lf 11074183301) (lf 3457297) (lf 11074183301) (lf 11074183301)) (node (lf 1319063) (lf 8043591149838238384156) (lf 1319063) (lf 1319063)) (node (lf 56630687899719) (lf 1004423672578670604) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 8117315071340380995604) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1342130966965370923) (lf 136352327729216) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12249124504285601153036) (lf 1004410480452206634) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 7453367402570055188518) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3506545) (lf 5570207763) (lf 5570207763)) (node (lf 7852171285) (lf 138552290541646) (lf 7852171285) (lf 7852171285)) (node (lf 16711868569) (lf 1099000918181838922) (lf 16711868569) (lf 16711868569)) (node (lf 16712130791) (lf 8117513257211776352326) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 119856968712216) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 9150512912042392404040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 97865662087176) (lf 14832738461) (lf 14832738461)) (lf 115457138689183988937637950))) (node (node (node (lf 13355786375) (lf 3359007) (lf 13355786375) (lf 13355786375)) (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 1004410478975811604) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 115458653700116) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479126669) (lf 3195219) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 11946156082) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 120957688315946) (lf 8255348851) (lf 8255348851))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574692) (lf 9298023799943902789678) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608357357961242) (lf 990907379560972370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 134155988795496) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 7084360455804573614104) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 9298140915524447191126) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 12987084341976450695200) (lf 9002920909869565952008) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067577)))) (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 103914386186389) (lf 8265123213309972791320) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 1004413776705437704) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 8117306059743079727116) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3522863) (lf 110511187370119) (lf 110511187370119)) (node (lf 160532187619332) (lf 102266661453876) (lf 160532187619332) (lf 160532187619332)) (node (lf 12175256455500821782538) (lf 882810541331480612) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040943787) (lf 846766897147379748) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 11289668611578937106450) (lf 131953475846196) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16443400341) (lf 122608163848252) (lf 16443400341) (lf 16443400341)) (node (lf 13724918087124272316468) (lf 120958896275516) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6641530511650192507012) (lf 105562780467216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 8855355988668131672116) (lf 8120623157) (lf 8120623157)) (node (lf 68725718605853) (lf 6051198663690790535176) (lf 68725718605853) (lf 68725718605853)) (lf 68727732084829))) (node (node (node (lf 2483134469) (lf 3457287) (lf 2483134469) (lf 2483134469)) (node (lf 8117414157133615939732) (lf 138548935098396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940561512800755716) (lf 1004393985764278284) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1099005867796758692) (lf 115458116829196) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033287691) (lf 3277117) (lf 5033287691) (lf 5033287691)) (node (lf 1324114368627269638) (lf 105565599039546) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1679437) (lf 1004400584578973734) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3342697) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3557187605) (lf 138551351017536) (lf 3557187605) (lf 3557187605)) (node (lf 16577650887) (lf 1099000917779185732) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461493) (lf 134153572876356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 8043483061248158040088) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8043699256020504772672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 90169080578056) (lf 16980353243) (lf 16980353243)) (lf 139104664395965))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 1269911) (lf 7527172387765978988572) (lf 1269911) (lf 1269911)) (node (lf 12027736546106405347334) (lf 1098983321835044876) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 97866467393556) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3162443) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816082649227) (lf 119860189937736) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793800333) (lf 1004418177033715754) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 108862791794726) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 138553095848026) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040009) (lf 14764703807) (lf 2040009) (lf 2040009)) (node (lf 16577880247) (lf 127556905664586) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876937) (lf 98966247473176) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 9150593976835685220424) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 103363220307976) (lf 1826911) (lf 1826911)) (lf 2105567))) (node (node (node (lf 13355901063) (lf 3178789) (lf 13355901063) (lf 13355901063)) (node (lf 6509830169) (lf 1490998) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857281687560) (lf 9932890132) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835899593) (lf 134150351650836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3342675) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384971407) (lf 138554572243056) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 105015306715186) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 8117513241818613563434) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098981675319459988) (lf 8264961099116549947444) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 138003542139083) (lf 122609640243282) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1044950569519480914) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 8855247886883911794712) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 14966161471) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 9127690248) (lf 15101304993) (lf 15101304993)) (lf 8658034801)))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 1138821) (lf 1138821)) (node (lf 121508719730843) (lf 9298167903037351002136) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 945860934235734024) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 7231889365801174908940) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (node (lf 1315106070263537668) (lf 113261777895476) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 120410416455883) (lf 12819136548) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 8560172045895129923620) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 3514795) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 105565330604086) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 1004413780731969604) (lf 2007237) (lf 2007237)) (node (lf 16712114419) (lf 945859283089244220) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838675991) (lf 138548129792016) (lf 5838675991) (lf 5838675991)) (node (lf 4362510361) (lf 9298140896832749518900) (lf 4362510361) (lf 4362510361)) (node (lf 68725718491165) (lf 7305577260705321746440) (lf 68725718491165) (lf 68725718491165)) (lf 70926889492573))) (node (node (node (lf 4630814725) (lf 3293449) (lf 4630814725) (lf 4630814725)) (node (lf 270351) (lf 112160655638556) (lf 270351) (lf 270351)) (node (lf 15369576645) (lf 882810539720867852) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 134149814779916) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 100067236438150) (lf 136351925076026) (lf 100067236438150) (lf 100067236438150)) (node (lf 59929625469003) (lf 12819152934) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 990882085223497764) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3260781) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843415) (lf 1004418178912763974) (lf 1843415) (lf 1843415)) (node (lf 8121147495) (lf 9003056050843736145988) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1245208) (lf 1677910037) (lf 1677910037)) (node (lf 138001394393267) (lf 9298077853035035983936) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 9002749773083725561864) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609606779068))) (node (node (node (lf 4764803079) (lf 3326229) (lf 4764803079) (lf 4764803079)) (node (lf 1237135) (lf 9150485866255372320796) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 1004393986301149204) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 9002857866071852417044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797112474236461066) (lf 3342667) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 128655344099466) (lf 113263388508236) (lf 128655344099466) (lf 128655344099466)) (node (lf 990904631520952460) (lf 122606955888682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723052) (lf 134151559610406) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101141145) (lf 15571083368) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 120960372670546) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 112160387203096) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 9298122895628379537484) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 107761266884616) (lf 778319) (lf 778319)) (lf 2056415))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813401) (lf 1671244) (lf 10805813401) (lf 10805813401)) (node (lf 15638012103) (lf 990896931314827284) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 990873289130475540) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 16174817455) (lf 112161863598126) (lf 16174817455) (lf 16174817455)) (node (lf 1522279352254488594) (lf 882810542942093372) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16443662547) (lf 107764085456946) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 30239992635415) (lf 7084387492795500675124) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 122610311331932) (lf 138003407790235) (lf 138003407790235)) (lf 16980599027)) (node (node (lf 33537319477269) (lf 7527091320773662916632) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557138589) (lf 666607518017028104) (lf 106115557138589) (lf 106115557138589)) (node (lf 942181) (lf 8560280116893024223240) (lf 942181) (lf 942181)) (lf 8657969217)))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 1204363) (lf 1204363)) (node (lf 103914654638221) (lf 100066027552796) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 122604674187272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 7231970430594467725324) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3277113) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125356406513796) (lf 102266795671606) (lf 125356406513796) (lf 125356406513796)) (node (lf 120410282221707) (lf 1004418176631062564) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 8117459195324550135844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598330101906) (lf 105565599039546) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14832672917) (lf 14966882372) (lf 14832672917) (lf 14832672917)) (node (lf 16443662517) (lf 111063828348996) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893331) (lf 123154966773776) (lf 10268893331) (lf 10268893331)) (node (lf 1405158271735988248) (lf 9150449851752004452406) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 105181121531399715726917660) (lf 8559955857719852957704) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 68726792364093))) (node (node (node (lf 13221568645) (lf 3293453) (lf 13221568645) (lf 13221568645)) (node (lf 516111) (lf 7379481341585722294300) (lf 516111) (lf 516111)) (node (lf 15369543813) (lf 9396019212) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 8117306064141126238228) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 1035927981531652230) (lf 117660629778496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458639373) (lf 1004423674323501094) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1098968476817391652) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 123158993305676) (lf 4094074901) (lf 4094074901)) (node (lf 15101255881) (lf 13556768842) (lf 15101255881) (lf 15101255881)) (node (lf 7986798679) (lf 120959567364166) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893641) (lf 109961363914776) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 8043699260418551283784) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 8117333079141820743688) (lf 139103322218701) (lf 139103322218701)) (lf 1056879))) (node (node (node (lf 79187223900077411688054791) (lf 3440925) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1826959) (lf 9298077833243826683932) (lf 1826959) (lf 1826959)) (node (lf 1035941177416278150) (lf 1004400583371014164) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196222757368004680) (lf 8117459186528457113620) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112709673787531) (lf 3440975) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 136353133035596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339913230) (lf 1004406082942500914) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 882798992701292586) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 7084360467899201519662) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 16375513151) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 127558113624156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 6641611576436974796824) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 8265123242996786741326) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 8117459179931387346952) (lf 1827023) (lf 1827023)) (lf 2023615))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 40133852209157) (lf 40133852209157)) (node (lf 10805780625) (lf 1835104) (lf 10805780625) (lf 10805780625)) (node (lf 13490495625) (lf 105013293449236) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3490139) (lf 5301739535) (lf 5301739535)) (node (lf 16107700398) (lf 102266661453876) (lf 16107700398) (lf 16107700398)) (node (lf 1810643) (lf 12617244732) (lf 1810643) (lf 1810643)) (node (lf 16846315731) (lf 127555295051826) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657349) (lf 6715299469142098378768) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 9150449850652492824628) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1099005865245966440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846315739)) (node (node (lf 51131384569877) (lf 8265006119719660945432) (lf 51131384569877) (lf 51131384569877)) (node (lf 864795044787683484) (lf 1004392885984198664) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1594336947366314084) (lf 9003056017858387312648) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17249050849))))) (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 90117) (lf 90117)) (node (lf 85837127663781805736280076) (lf 9150503878454858579992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898681500) (lf 882810539452432392) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1990887) (lf 8117234002149041668108) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143287027277828) (lf 3359023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15101075617) (lf 112161863598126) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 860280998322323492) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266859) (lf 9002812838871671652388) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301985295) (lf 3342685) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 1004423675799896124) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 9002893916859104002108) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12147957909) (lf 1179664) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 7896125296833490157620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 6936606350433440595976) (lf 53332555816989) (lf 53332555816989)) (lf 9298289549712696230074))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 121508719730829) (lf 123155772080156) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336097181701) (lf 860268902083624972) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 9002893890470824935436) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3522875) (lf 2885787659) (lf 2885787659)) (node (lf 56628003266567) (lf 131953610063926) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053955576194228362) (lf 122606553235492) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13429788193594314408012) (lf 120957285662756) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1224988445433233416) (lf 3228009) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 107764958199876) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 120959433146436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 8855355968876922372112) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 6936714436824497684488) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149))) (node (node (node (lf 13221666949) (lf 3490065) (lf 13221666949) (lf 13221666949)) (node (lf 1319055) (lf 8264952078723155656732) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 1044940126306500620) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 7305676346494193844244) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 1342130966160039946) (lf 138551351017536) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 121509793849541) (lf 12819185706) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 107763280150566) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3539313) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843401) (lf 14094426194) (lf 1843401) (lf 1843401)) (node (lf 16712130775) (lf 945864780647383110) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 123155503644696) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 8265123239698251857992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 8117369107938839773192) (lf 16980353181) (lf 16980353181)) (lf 2105595))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 6509830173) (lf 9298167905236374257692) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 1004411578487455764) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 120956211920916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 3227987) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745419407) (lf 136354475212896) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 945860937054306354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 127554758180906) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675319574676) (lf 6863008549512073887796) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357895706) (lf 1004423677276291154) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 16375513196) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 7527082313574408159256) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 9298167939321234718810) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12987084341976450695200) (lf 115457848393736) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067569)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 121506572230805) (lf 9150566928849641881624) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 12818907144) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 8560027917512914272268) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432581) (lf 3162419) (lf 84122371432581) (lf 84122371432581)) (node (lf 160535408967717) (lf 105565196386356) (lf 160535408967717) (lf 160535408967717)) (node (lf 12175328513094859710474) (lf 1004410480049553444) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16846250187) (lf 9002857874867945439268) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3440993) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357227335731) (lf 136351522422836) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1810629) (lf 1098983325056270396) (lf 1810629) (lf 1810629)) (node (lf 13724936101522781798452) (lf 127555966140476) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1677910035) (lf 112159850332176) (lf 1677910035) (lf 1677910035)) (node (lf 4362526745) (lf 9298077846437966217268) (lf 4362526745) (lf 4362526745)) (node (lf 68725987057741) (lf 6272559592575707807752) (lf 68725987057741) (lf 68725987057741)) (lf 68727732019293))) (node (node (node (lf 4630618117) (lf 3178761) (lf 4630618117) (lf 4630618117)) (node (lf 8117414157133615939724) (lf 98966515908636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259681832964) (lf 860285394758287372) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3350935) (lf 2885902347) (lf 2885902347)) (node (lf 1324114369164140550) (lf 109963645616186) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 51132458688581) (lf 1004410480183771174) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 8117513238520078680100) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956877) (lf 3178861) (lf 9731956877) (lf 9731956877)) (node (lf 7852171315) (lf 112163608428616) (lf 7852171315) (lf 7852171315)) (node (lf 14430036119) (lf 1004413780866187334) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 8560280149878373056580) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026202252887867526) (lf 8264843990133075312664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 8265060184905422045248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 8117306057544056471560) (lf 14832853149) (lf 14832853149)) (lf 1153060609606975708))) (node (node (node (lf 1006706695) (lf 3227925) (lf 1006706695) (lf 1006706695)) (node (lf 1269903) (lf 7600959364060951412764) (lf 1269903) (lf 1269903)) (node (lf 12027736550504451858438) (lf 1099000914021089292) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 8560090972305744085012) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3195211) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266259726474) (lf 123158724870216) (lf 102266259726474) (lf 102266259726474)) (node (lf 120960038027460) (lf 990896932791222314) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 120957419880486) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 131956428636256) (lf 103915996995749) (lf 103915996995749)) (node (lf 1646745) (lf 14764728412) (lf 1646745) (lf 1646745)) (node (lf 16577781943) (lf 13556875338) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 100065759117336) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026805) (lf 9298167929425630068808) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 8117414143935113560072) (lf 794719) (lf 794719)) (lf 2105535))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 4362346513) (lf 1523770) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 14966489108) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 8117513229723985657876) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095555379338) (lf 3359063) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131403384938639) (lf 138555109113976) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522279352254513235) (lf 122607492759602) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 7718199347) (lf 103366038880306) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931263069331460) (lf 3408255) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1098993770618060882) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 1098993765584830546) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 9150395792063801491480) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 134153237332063) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564941984) (lf 134149546344456) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658034785)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 1004418174752014344) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 93467883945996) (lf 7852630117) (lf 7852630117))) (node (node (lf 684626317392527492) (lf 3309875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12080947332) (lf 117659824472116) (lf 12080947332) (lf 12080947332)) (node (lf 129206509478091) (lf 11006631972) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930667) (lf 882795694166409252) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 100617462112403) (lf 112162400469046) (lf 100617462112403) (lf 100617462112403)) (node (lf 1613973) (lf 13153894463) (lf 1613973) (lf 1613973)) (node (lf 136905641320629) (lf 990895279363031100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838659603) (lf 98965710602256) (lf 5838659603) (lf 5838659603)) (node (lf 8120705077) (lf 9298167918430513791028) (lf 8120705077) (lf 8120705077)) (node (lf 12839492374438441861196) (lf 7453151213295266594824) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 68727329366109))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9463472261) (lf 9463472261)) (node (lf 221207) (lf 119857237147676) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 1004410478438940684) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 9003001976861882023948) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 126456052433063) (lf 109964048269376) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458688525) (lf 11140849702) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 9003001990056021557284) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 3342701) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412517) (lf 113263388508236) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761481) (lf 1004423676470984774) (lf 1761481) (lf 1761481)) (node (lf 8121147479) (lf 1098986069003436100) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 103916399583387) (lf 9298140903429819285568) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 747672312182259720) (lf 15101305037) (lf 15101305037)) (lf 1139548161054572732))) (node (node (node (lf 2617368583) (lf 3424537) (lf 2617368583) (lf 2617368583)) (node (lf 1564823) (lf 9298059818845317169180) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 860280997248581652) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 107762072190996) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797112474035109892) (lf 3391821) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1053944579064422538) (lf 119860458373196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120960037978252) (lf 1098983323848310826) (lf 120960037978252) (lf 120960037978252)) (node (lf 1657395039200723048) (lf 103365502009386) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950489) (lf 884799) (lf 16711950489) (lf 16711950489)) (node (lf 66528440393833) (lf 127557442535506) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 131951596797976) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 8265123241897275113548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 8560172030501967134728) (lf 1843423) (lf 1843423)) (lf 2056383))) (node (node (node (lf 40133852209159) (lf 3326245) (lf 40133852209159) (lf 40133852209159)) (node (lf 10805813393) (lf 1687630) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 1004423673115541524) (lf 13490512009) (lf 13490512009)) (node (lf 1117020816129425608) (lf 1044916484659019796) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140973579) (lf 3539287) (lf 1140973579) (lf 1140973579)) (node (lf 16174669969) (lf 113261375242286) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 1004410481660166204) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 8117450195821876772914) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 8264979113515059462196) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1098999268176199772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599019)) (node (node (lf 51129505521685) (lf 8855256894083166552088) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472885) (lf 1004384089891045384) (lf 139101174472885) (lf 139101174472885)) (node (lf 876647) (lf 990866692060708872) (lf 876647) (lf 876647)) (lf 8657838145)))) (node (node (node (node (lf 80273610948740) (lf 3318163) (lf 80273610948740) (lf 80273610948740)) (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559201) (lf 1098953083654234120) (lf 12953559201) (lf 12953559201)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609030) (lf 3326265) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 125356406513796) (lf 105565330604086) (lf 125356406513796) (lf 125356406513796)) (node (lf 129206375243915) (lf 990896932388569124) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 891802893421166628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3309923) (lf 1187857) (lf 1187857)) (node (lf 1089973376620331187) (lf 112162668904506) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16443482261) (lf 945863686705791044) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028069) (lf 8560199085085080240196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893319) (lf 6715425569931664982032) (lf 10268893319) (lf 10268893319)) (node (lf 1405189058732671028) (lf 9150503894947532996662) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 12839492372788972978204) (lf 666607518889443336) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 114852675792889672658288700))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 778255) (lf 6715425576528734748700) (lf 778255) (lf 778255)) (node (lf 1026932878649892996) (lf 14966423564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257863) (lf 8560027921910960783380) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 122606687453222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 93469628776486) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 7852236853) (lf 131955086458956) (lf 7852236853) (lf 7852236853)) (node (lf 16711950551) (lf 14966931530) (lf 16711950551) (lf 16711950551)) (node (lf 7986798647) (lf 127556637229126) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797321) (lf 112160387203096) (lf 2214797321) (lf 2214797321)) (node (lf 138001260109995) (lf 8265060189303468556360) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890863261) (lf 765686710691774472) (lf 123709890863261) (lf 123709890863261)) (lf 1056831))) (node (node (node (lf 9597689991) (lf 3473693) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140627507527822) (lf 9298086840443081441308) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575462789254) (lf 860290892853379092) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282196226605860044872) (lf 891794097328144404) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112710479093899) (lf 3457359) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 138552156323916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 882810542271004722) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 108863060230186) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460757) (lf 7527082325669036064814) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 16376127604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 14764834908) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 6715398552731947221016) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 9298140911126400680014) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 891787500258377736) (lf 1843297) (lf 1843297)) (lf 1958111))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953329817) (lf 1966192) (lf 12953329817) (lf 12953329817)) (node (lf 128106595131529) (lf 122605479493652) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8117333094534983532580) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239499) (lf 3178845) (lf 3154239499) (lf 3154239499)) (node (lf 16107552912) (lf 105565196386356) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 14966816828) (lf 1728709) (lf 1728709)) (node (lf 16846315699) (lf 11946262578) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339658901) (lf 7084234350616960499728) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 7527172400960118521908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 134153237332076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846315707)) (node (node (lf 51131384569869) (lf 9150449835259330035736) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730676) (lf 1004393985495842824) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892581) (lf 1098953083654602760) (lf 1892581) (lf 1892581)) (lf 17249050817))))) (node (node (node (node (node (lf 155653) (lf 17248821441) (lf 155653) (lf 155653)) (node (lf 85837127663781805736230924) (lf 9298086838244058185752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 1004410478170505224) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 3457327) (lf 84122371432583) (lf 84122371432583)) (node (lf 8265006124671490523280) (lf 138550143057966) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979623499) (lf 1004396186398179364) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 103365099356196) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32439284441139) (lf 119858847760436) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400389) (lf 1044940129527726140) (lf 16443400389) (lf 16443400389)) (node (lf 112434676557187077582389300) (lf 108864268189756) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537312389) (lf 100065222246416) (lf 10537312389) (lf 10537312389)) (node (lf 4362526773) (lf 8043699249423435006004) (lf 4362526773) (lf 4362526773)) (node (lf 68725718605901) (lf 76974940848136) (lf 68725718605901) (lf 68725718605901)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 131951865233436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259950293061) (lf 1004384090159480844) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16443547813) (lf 108861046964236) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033271307) (lf 3178813) (lf 5033271307) (lf 5033271307)) (node (lf 1324087980348203014) (lf 136351656640566) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1053962173263995018) (lf 1098983323445657636) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13429788191944845590604) (lf 127554355527716) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1224996691971784716) (lf 3260777) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4094074931) (lf 131954281152576) (lf 4094074931) (lf 4094074931)) (node (lf 12618104422856248573974) (lf 122608700719172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 127556503011396) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282159239) (lf 9298275985030361579536) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 7527172407557188288576) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 7305649318299359805448) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719037))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 1564833) (lf 7084369465202851627036) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854519879) (lf 105012756578316) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16577781927) (lf 93468420816916) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3260743) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130966965346314) (lf 112163608428616) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 112713566560397) (lf 11409285162) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 8117450189224807006246) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3178869) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299813) (lf 123159932829786) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040033) (lf 14093639762) (lf 2040033) (lf 2040033)) (node (lf 16712130743) (lf 115462277578826) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 9150566955237920948296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053652125) (lf 9002812823478508863496) (lf 139103053652125) (lf 139103053652125)) (lf 2105591))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 2214797329) (lf 1425454) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 127553281785876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 702640716170477700) (lf 3277139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 1004418177570586674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 11409391658) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1098977826827436180) (lf 7084369478396991160372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825607806998102042) (lf 1044950575089516626) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 990907373990936658) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 8043591147639215128600) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187765) (lf 9298276029010826690656) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337444088922144) (lf 120955406614536) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658067553)))) (node (node (node (node (lf 1161938600137375748) (lf 3195139) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103914386186381) (lf 9298140881439586730008) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 9127583752) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 7231871351402665394188) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3195187) (lf 110510650499205) (lf 110510650499205)) (node (lf 160535408844804) (lf 109963242962996) (lf 160535408844804) (lf 160535408844804)) (node (lf 12175328519691929477130) (lf 1004411579561197604) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16846250155) (lf 107763145932836) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3473761) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158069854226) (lf 138550545711156) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 2007261) (lf 1099000917242314812) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250566708) (lf 12617351228) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910023) (lf 123154966773776) (lf 1677910023) (lf 1677910023)) (node (lf 8120705079) (lf 8265069185507607035956) (lf 8120705079) (lf 8120705079)) (node (lf 53332555702301) (lf 6567707497755597504520) (lf 53332555702301) (lf 53332555702301)) (lf 70926889558125))) (node (node (node (lf 2483200005) (lf 3211529) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 102265050841116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259950268420) (lf 1004400582834143244) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 100617059360903) (lf 112162668904506) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 1004411579695415334) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 945846088949710884) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3195245) (lf 9731956873) (lf 9731956873)) (node (lf 33538661834789) (lf 119860189937736) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 13288333382) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 9003002007648207601732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1253401) (lf 9150287705672744402968) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 8855355995265201438784) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766861) (lf 8560027915313891016712) (lf 139103053766861) (lf 139103053766861)) (lf 1153060609606975676))) (node (node (node (lf 1543577607) (lf 3277077) (lf 1543577607) (lf 1543577607)) (node (lf 1564827) (lf 8043681221830785957916) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511622) (lf 1004392886789505044) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642343) (lf 9002812830075578630164) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128655344124075) (lf 136352864600136) (lf 128655344124075) (lf 128655344124075)) (node (lf 112713499443340) (lf 1004423674591936554) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856946281) (lf 127554489745446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 136354475212896) (lf 103915996995733) (lf 103915996995733)) (node (lf 2039961) (lf 14967079004) (lf 2039961) (lf 2039961)) (node (lf 16577650871) (lf 134153975529546) (lf 16577650871) (lf 16577650871))) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 9298276015816687157320) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 9002857859474782650376) (lf 778331) (lf 778331)) (lf 2056439))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6509830161) (lf 1572928) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147973) (lf 945860935041040404) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 945837292856688660) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918820095354028164) (lf 3424599) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1522266157846519826) (lf 1098983324385181746) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16577896691) (lf 8560136024794692288562) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405351) (lf 9150404814656219037748) (lf 3691405351) (lf 3691405351)) (node (lf 138003407855819) (lf 1099000918718709842) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 1044956067077619804) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 9297969744653746339864) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 1004379691844468744) (lf 139100906021045) (lf 139100906021045)) (node (lf 843877) (lf 8117513223126915891208) (lf 843877) (lf 843877)) (lf 8658034753)))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 1138823) (lf 1138823)) (node (lf 103914654638229) (lf 1277980) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 990866690986729480) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 7231925394598193938444) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3178809) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15302295717) (lf 131953475846196) (lf 15302295717) (lf 15302295717)) (node (lf 113813212455051) (lf 14966620196) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722712141) (lf 9002893903664964468772) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706439) (lf 3162467) (lf 13892706439) (lf 13892706439)) (node (lf 133602945179827) (lf 119858981978166) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007189) (lf 13154902084) (lf 2007189) (lf 2007189)) (node (lf 16980549875) (lf 1098981670956924988) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838659591) (lf 105562780467216) (lf 5838659591) (lf 5838659591)) (node (lf 8120606745) (lf 7084387493895012302902) (lf 8120606745) (lf 8120606745)) (node (lf 12839366271999406604316) (lf 81372987424776) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 68727329366077))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 221199) (lf 123155772080156) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 1004411577950584844) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 7231862348601457147924) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 126455515504774) (lf 112163071557696) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710733) (lf 14966636582) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 1044925280752042020) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715081) (lf 3285391) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 117661435084876) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040023) (lf 122608834936902) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 111063962566726) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 100065759117336) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393259) (lf 9298167925027583557696) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 7453250292487068925960) (lf 16980386013) (lf 16980386013)) (lf 1153060609204125884))) (node (node (node (lf 4764852231) (lf 3375389) (lf 4764852231) (lf 4764852231)) (node (lf 1826967) (lf 8043699236229295472668) (lf 1826967) (lf 1826967)) (node (lf 1035945575865450695) (lf 1004396185324437524) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282196226605860044900) (lf 7453376399873705295892) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887797112474236461060) (lf 3359055) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1099000916034355242) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 7453367404769078444074) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 6715425586424339398702) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711753881) (lf 884831) (lf 16711753881) (lf 16711753881)) (node (lf 8121131113) (lf 14093746258) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537361555) (lf 136349643374616) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 9298140910026889052236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 7453376393276635529224) (lf 1827035) (lf 1827035)) (lf 2023663))) (node (node (node (lf 13745036271621) (lf 3162407) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953329821) (lf 1753174) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 1044940126843371540) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 91270471270436) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973575) (lf 3359067) (lf 1140973575) (lf 1140973575)) (node (lf 16174817425) (lf 138550143057966) (lf 16174817425) (lf 16174817425)) (node (lf 14698569875) (lf 1004411581171810364) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 108863597101106) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 83572547584016) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 9297996781644673400884) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1099000919389798492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599003)) (node (node (lf 33537050976269) (lf 9150404799263056248856) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 738665109907603464) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 9003001974662858768392) (lf 942183) (lf 942183)) (lf 17249050873)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 1098983321566609416) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609028) (lf 3359035) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1004423674189283364) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 111061680865316) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9346855575561) (lf 3342691) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177462849682) (lf 136351925076026) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16443285653) (lf 1004418178778546244) (lf 16443285653) (lf 16443285653)) (node (lf 16980582645) (lf 909834884116725828) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 9150404794865009737744) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058061565976) (lf 9150666024534118629430) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 12839492374438441746460) (lf 9002677715489687502856) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 114852675792889672121417788))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 86441664369572614215221262) (lf 7084360458003596869660) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 945860934504169484) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 738671709997269012) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3293509) (lf 13624369291) (lf 13624369291)) (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625468941) (lf 1099000915765919782) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 7231970444888118886438) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 136353133035596) (lf 3557072917) (lf 3557072917)) (node (lf 15101255833) (lf 1004418179181199434) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 13288439878) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330320810210796666888) (lf 113259898847256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 9150503904843137646664) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 9002776794681489833992) (lf 139103322218653) (lf 139103322218653)) (lf 1007727))) (node (node (node (lf 10134560903) (lf 3490077) (lf 10134560903) (lf 10134560903)) (node (lf 2214830105) (lf 9298122869240100470812) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442438) (lf 1004406080929234964) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282196226605860028488) (lf 111060607123476) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 86321394720901) (lf 3490127) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 1004410480989077554) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 111062083518506) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 3391869) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 9150404811357684154414) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694859) (lf 16375513183) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 134155183489116) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627475) (lf 9150368770466037219352) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 9298167932724164952142) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088922204) (lf 111059801817096) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1958079))) (node (node (node (lf 9739988966106397196292) (lf 3244331) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15100813465) (lf 2031736) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 1098983322371915796) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 765702103854563364) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723147) (lf 3244381) (lf 5301723147) (lf 5301723147)) (node (lf 131954281660560) (lf 109963242962996) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 945860937725395004) (lf 2007251) (lf 2007251)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537345173) (lf 8264825971336519286800) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161190) (lf 8043681235024925491252) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 134155384815724) (lf 1810525) (lf 1810525)) (lf 16846250203)) (node (node (lf 85835946946058649289785356) (lf 9298059816646293913624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401697948) (lf 1004396184519131144) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925349) (lf 6051198665889813790732) (lf 1925349) (lf 1925349)) (lf 17249018097))))) (node (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 90119) (lf 90119)) (node (lf 86322065875085) (lf 9298122867041077215256) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 1004411577682149384) (lf 532543) (lf 532543)) (node (lf 133056612319460) (lf 90169349013516) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 110510650499207) (lf 3506479) (lf 110510650499207) (lf 110510650499207)) (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063703115) (lf 1004400584444756004) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040943819) (lf 8560136017098110894116) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 63225878470707) (lf 123157382692916) (lf 63225878470707) (lf 63225878470707)) (node (lf 14161584277) (lf 105015977803836) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250681396) (lf 115461338054716) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147990677) (lf 102264245534736) (lf 12147990677) (lf 12147990677)) (node (lf 3691421721) (lf 8265060178308352278580) (lf 3691421721) (lf 3691421721)) (node (lf 51133398229021) (lf 8117197971152999383048) (lf 51133398229021) (lf 51133398229021)) (lf 68727732084845))) (node (node (node (lf 1409392645) (lf 3408135) (lf 1409392645) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 136349911810076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459208065542299652) (lf 1004392886252634124) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15369543845) (lf 111060070252556) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3244349) (lf 2885804043) (lf 2885804043)) (node (lf 1324114369164197927) (lf 138550679928886) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1053962173398212746) (lf 1099000915631702052) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314358860) (lf 11006738468) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1224996691971784712) (lf 3309929) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3557187621) (lf 136352327729216) (lf 3557187621) (lf 3557187621)) (node (lf 14430134471) (lf 1098986074036666436) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 13154222148) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 85772107743256) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 7600977398250670227520) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853197) (lf 7453223270889304653832) (lf 14832853197) (lf 14832853197)) (lf 141304224522429))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1826977) (lf 9297996768450533867548) (lf 1826977) (lf 1826977)) (node (lf 12027664488512367419398) (lf 122604942622732) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3457353) (lf 42333143932939) (lf 42333143932939)) (node (lf 10994736881380318601226) (lf 113263120072776) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 121509793849485) (lf 14966669354) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 882796793678037030) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 136354072559706) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843353) (lf 14966997074) (lf 1843353) (lf 1843353)) (node (lf 16577880279) (lf 120959835799626) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805780629) (lf 138548666662936) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 9298140907827865796680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9298167940976811278492) (lf 7453331357280361742344) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2105583))) (node (node (node (lf 11208417415) (lf 3522847) (lf 11208417415) (lf 11208417415)) (node (lf 4362346521) (lf 1474612) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 12819005460) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 9932996628) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7526974222789667537028) (lf 3293523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452239) (lf 136355548954736) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 990896933328093234) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 134151828045866) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 115461539594322) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 9003002015344788996178) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 8264952076524132401176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 122608834625599) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821469) (lf 127552476479496) (lf 17248821469) (lf 17248821469)) (lf 8658067521)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 121506572230797) (lf 9150593950447406153752) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 14966390792) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 91268860657676) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3227955) (lf 110511187370117) (lf 110511187370117)) (node (lf 1315106070263537668) (lf 112162266251316) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12175328519692063694858) (lf 1004413778584485924) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15772246187) (lf 8117450188125295378468) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3490145) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357093109778) (lf 102266795671606) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1810581) (lf 1004411581708681284) (lf 1810581) (lf 1810581)) (node (lf 139104933028083) (lf 134153036005436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 136349106503696) (lf 3691192343) (lf 3691192343)) (node (lf 8120623129) (lf 8265123228703135580212) (lf 8120623129) (lf 8120623129)) (node (lf 68725987057693) (lf 6936642379230459625480) (lf 68725987057693) (lf 68725987057693)) (lf 70926889558109))) (node (node (node (lf 4630683653) (lf 3260681) (lf 4630683653) (lf 4630683653)) (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758963909) (lf 860290892316508172) (lf 13758963909) (lf 13758963909)) (node (lf 7986815079) (lf 9396125708) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1004413778718703654) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 8560280132286187012132) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3244397) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299827) (lf 131954818023496) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 14966898758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 1044942872938086468) (lf 8121147507) (lf 8121147507))) (node (node (lf 13745439023113) (lf 9297861658262689251352) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 9150503900445091135552) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733389981) (lf 738665112927502344) (lf 121510733389981) (lf 121510733389981)) (lf 9445872513900345000124))) (node (node (node (lf 2617319431) (lf 3293461) (lf 2617319431) (lf 2617319431)) (node (lf 1826971) (lf 8265042150715703230492) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 747678908379611156) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 103364025614356) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797105876965343236) (lf 3293515) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128654538793098) (lf 138551887888456) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960038027404) (lf 1044940128319766570) (lf 120960038027404) (lf 120960038027404)) (node (lf 1657386792662171752) (lf 11140956198) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460787) (lf 138553498501216) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950537) (lf 15570108511) (lf 16711950537) (lf 16711950537)) (node (lf 9150697582724241866934) (lf 8117513259410799607882) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 109961363914776) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 8043744298613848326220) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 7305793433487435923464) (lf 778327) (lf 778327)) (lf 2056431))) (node (node (node (lf 1122313) (lf 3260709) (lf 1122313) (lf 1122313)) (node (lf 6510092321) (lf 1638472) (lf 6510092321) (lf 6510092321)) (node (lf 110514274869385) (lf 1004418175557320724) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465828) (lf 8560280123490093989908) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095555379332) (lf 3473751) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953444497) (lf 105564793733166) (lf 12953444497) (lf 12953444497)) (node (lf 1522279351986053138) (lf 1099000916571226162) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16846332147) (lf 9002857882564526833714) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986405427) (lf 9297978767246163886132) (lf 7986405427) (lf 7986405427)) (node (lf 120410684874907) (lf 120959097733212) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 1099005860212736104) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 7084369463003828371480) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021021) (lf 666607515869544456) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 945830695786921992) (lf 876645) (lf 876645)) (lf 8657969249)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 121506840682645) (lf 95667980976156) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1004423672310235144) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3211577) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15302172804) (lf 138550545711156) (lf 15302172804) (lf 15302172804)) (node (lf 129207314784459) (lf 945860936114782244) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792478797) (lf 108862657576996) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892968591) (lf 3228003) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 138550679928886) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482309) (lf 13154115652) (lf 16443482309) (lf 16443482309)) (node (lf 139104664576181) (lf 108864805060676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 112159850332176) (lf 5838921751) (lf 5838921751)) (node (lf 8120705049) (lf 7527136373262611120182) (lf 8120705049) (lf 8120705049)) (node (lf 12839492374438441861148) (lf 8117233999950018412552) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329235005))) (node (node (node (lf 11074084997) (lf 3244301) (lf 11074084997) (lf 11074084997)) (node (lf 188431) (lf 138548935098396) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 12818939916) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 126456052375686) (lf 113262583201856) (lf 126456052375686) (lf 126456052375686)) (node (lf 59929625468997) (lf 1004418176765280294) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 9003056033251550101540) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3375473) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094074917) (lf 119860458373196) (lf 4094074917) (lf 4094074917)) (node (lf 1761433) (lf 1099000917913403462) (lf 1761433) (lf 1761433)) (node (lf 7986896951) (lf 115462009143366) (lf 7986896951) (lf 7986896951))) (node (node (lf 2214797333) (lf 105563317338136) (lf 2214797333) (lf 2214797333)) (node (lf 138001394393243) (lf 9298276011418640646208) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304989) (lf 93467615510536) (lf 15101304989) (lf 15101304989)) (lf 1056891))) (node (node (node (lf 4765048839) (lf 3391773) (lf 4765048839) (lf 4765048839)) (node (lf 1564815) (lf 8265060165114212745244) (lf 1564815) (lf 1564815)) (node (lf 963883583378350214) (lf 860285395295158292) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13282160193960349040712) (lf 108861583835156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321394720907) (lf 3408207) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 131955086458956) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 860290894866645042) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 107763548586026) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 6862999539014284247086) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253129368) (lf 1826924) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515496) (lf 134154512400466) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 138548666662936) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 9298167931624653324364) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 108860778528776) (lf 1827031) (lf 1827031)) (lf 2023647))) (node (node (node (lf 40133315338245) (lf 3211559) (lf 40133315338245) (lf 40133315338245)) (node (lf 15100813469) (lf 1785946) (lf 15100813469) (lf 15100813469)) (node (lf 15638012101) (lf 81371108728852) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 7453250307880231714852) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3154255887) (lf 3391835) (lf 3154255887) (lf 3154255887)) (node (lf 12886327440) (lf 100067638165556) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113170) (lf 12616982588) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880243) (lf 120958225186866) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 6641512492847125954576) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 7527136372163099492404) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 127556167499880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 51129237020685) (lf 7527136356769936703512) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 738665112055087112) (lf 139100905971869) (lf 139100905971869)) (node (lf 942187) (lf 1044909887589253128) (lf 942187) (lf 942187)) (lf 17249050865)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 109961632350236) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 1098953083654496264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 8560172032700990390284) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 30239724199943) (lf 112162400469046) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398221003) (lf 90167201751076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13429788193594314408036) (lf 8117477209723059650596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 18143082815497) (lf 3178857) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376486105234) (lf 138550948364346) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1098999269451923604) (lf 1004423676336767044) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104933028021) (lf 9002920942854914785348) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429659287) (lf 8265006115321614434320) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058732654616) (lf 7527172404258653405242) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 15101305051) (lf 6272631650169745866760) (lf 15101305051) (lf 15101305051)) (lf 139105067245789))) (node (node (node (lf 13221601413) (lf 3375377) (lf 13221601413) (lf 13221601413)) (node (lf 1319067) (lf 7527082315773431414812) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1004418175020449804) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 91269397528596) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 1342104577880973322) (lf 131954281152576) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12249124496039062568972) (lf 882810541734133802) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943823) (lf 103365233573926) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 138552156323916) (lf 7852171301) (lf 7852171301)) (node (lf 14430052505) (lf 122609103372362) (lf 14430052505) (lf 14430052505)) (node (lf 16712130803) (lf 134153707094086) (lf 16712130803) (lf 16712130803))) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 9298077857433082495048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353229) (lf 7453286321284087955464) (lf 16980353229) (lf 16980353229)) (lf 974959))) (node (node (node (lf 11208302727) (lf 3522845) (lf 11208302727) (lf 11208302727)) (node (lf 2214830097) (lf 8265123215508996046876) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 882810540257738772) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 8117477200926966628372) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112709673787525) (lf 3162451) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452175) (lf 138553095848026) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 1004411580500721714) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 9002920928561263624234) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 846776247694688404) (lf 9297978763947629002798) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 104575551798932480008470554) (lf 16376389748) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283625) (lf 15570141288) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 6715425574329711493144) (lf 14698111123) (lf 14698111123)) (node (lf 11658630518499585720348) (lf 9298276019115222040654) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1585320401457348640) (lf 8117477194329896861704) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 9445859000902036996286))) (node (node (node (lf 9740205138888510980100) (lf 3260715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953329809) (lf 2064508) (lf 12953329809) (lf 12953329809)) (node (lf 1044945627757707400) (lf 1099000914557960212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 6936777502612443775012) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239495) (lf 3277149) (lf 3154239495) (lf 3154239495)) (node (lf 131954281660560) (lf 112162266251316) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728661) (lf 1004418178241675324) (lf 1728661) (lf 1728661)) (node (lf 2007157) (lf 7453367414664683094076) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 9150269686876188377104) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 9298059832039456702516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817037) (lf 5460866824533992112136) (lf 53332555817037) (lf 53332555817037)) (lf 16846250171)) (node (node (lf 85837127537679366701088780) (lf 8265060162915189489688) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 1004400582565707784) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 7231790286609372577804) (lf 1990885) (lf 1990885)) (lf 17249018049))))))
set_option maxRecDepth 524288 in
private def p33074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc21d481f88fa026a40dc6230529027605980e481370274007809a8d4f1d743b287de8d471a9c2f786a2902719f425886a4901f1a3c05f84a28f6b18344168831101e206c4a389270e1217d432c423b81660b741674239831200640a4813301c905260a4814704b501d603a80231d4e2b1c0128f2680ef224443a4075847203dc03b807501f2046c0788023004208ec40f8e37103e204c75e8023003a000c3da84a9098a3a7464a8c910cfa122c465880f10ee230c7638e1f1cea3a5c0358a21040e084c06d8e109443008c2628c95085e292c51c8a178d8e13823dac01d0a3a03bc074821f043a02d43d98ea31d523a143da8e9c9043176436384e49027207c01180211c6e3b0440f8023003a3b14011801d000612a426284c91d3a3a9464a8c911d4619f424588cb119a203c409887711c63c7473a8a17040e084c06d825b1732019c0a38f791041285e50f8a17144211b417284e29e3b001400082a90bea141c7c68ea09d8b03bc074821f016a3a74751817d096227423dac79509622cfa3d9c7b30f861ed2760c81f1d7938661aa8f7490433dec0d5481f90422b1c0128021103e394a70ac19d0399384612d81470035207e00e82970c4a0094794801d0bf6192c012806f1c2a384440f82070426036c70c85d91d823454761847f04b63de420c4ec1852605ec4dc4e19852605ec4de4e15803a17ec07780e9043e005405a8e111c323854149817b056a26f41728e238bb2138270cc01d052605ec4dd4e159d8a12c47604e118c1618cc76388751016247c3aa865884773e2c07b8ac7047538367c98878904b1f04369896712d224da341c957119108ee03b8075004a007c010801d000a37fc711861304761a0c7068755052e0a4c2fd83231c2a0d5c3728e190f2a1c144a2880b111620941868e1106d60b741594e23804a007c010801d1bfe388c781c35d1db3189414d48c190162302763c001119f18cc1544825800a0cbc412489192ae247a43dc025003e387211cc02304723a9c76382390046008471b8f81119e12a4011823911223b1c2628e9d0cfa000c07c848b1192202c49584c91d4621ec30587930d4939de33f867d1ced3b564ab88789d8f08e475ec02500463a32467c11b03d2224400e80ee91233e2c11cc87b047207a407b807501f2046c4488ac7103d226e0cf825a903f0094010801d01de039400a80b3016a394c00e8297003a12a400185fb0c4a233c7638ed91e3a3ccc15b868509161d54149836b11a20c8c1ce881f1135233e312860909523b5475e8ed700060b0c43c88811016206c49588cf0d4a122c3ca8f1e9d7b189400e8ebd1e053b5633f867d1da93c0e7818eff86ae0a4a75ec5fb003a12a4001829306460d5c77f8ebd09160adc3aa88c906d6202c78dc8950739388640b88e4912321ec56388909c3f00043188448958f007441149398cb2248640789209123008400f80251bfe01d400e8005052e0a4c3048625064638541ab8e231c421b9470c87550f2a1c144a289471016203c4458897061e0f341cf487b847201dc07c811b01e220847c581e9004a008c00e8f8f01de039424080151d1a3a9464a8e750c7a0ad417284e1085e2b1a412c3a30dca0c3a410c01d1046007414b80250c463c922b2c817112112fe40788c2847307a407b807700ea03e408d8023003a08e42b281e9097e18cc00082a910ee203c4658825003a000c07780e5095202cc05a8ee510423b72412c01d0d06208e3138296904319f42454683800218cc15488751016247c012801f004200746ff882105360c8c70a835d0d063e12410c6090c4a1964341c7551c4512fe011801d097e15967c580e5016639e225fc01d047603940598ee3057f188c14b423b803e008c012801d1c3d08e607b8077047608e411a8231004a007c010800300023c6c31982a910ea21dc405880f11f6247c43d88e105860afc2f785f70cfe1a0434186850cae19643f486d1126e24e449e88251042208c47a896710ae234c48687c103fa07fc25f873307aa159278dc1e901ee03e408d8f1b1f16008c00e80031f1e03bc34284a90586122c7c488809f2b23247c9c95712553c6e0f480f701f2046c78d4e159bfe0d4470a4f8d8ab613c278dc0250046007c00e8e1f01ca02d47c686851e353e3600182c31102206c4678f8c9f23256443b4f8f81ca02d474e4f818a3a3aa22b2cf810bca15942c94e1f9c3e0a5a7c6c01d000603bc07284a9016a122c78d4f8b8046007c7034f899036233a70fce1f1c0a18847054f1b9e360a5a7c2c00106da0e747c282a49f0f255c43a4f8590ea255c44a4f1b8c46189c78d488f911e21f64a8887c9f0718cc32c4f81800a13ba70fc6230c4e387a7bfc90d108324fc4204f7d84e603741134f7b8346069c00d4f79834a068400d4f778baa0434084801b09ea15dc2ba868b09452e660cd8199003527ee3ba81db0aed106603582b6880f101c20c49f593ea0e4c1c28aa493eb2b041c48a9a93df27d44fd8395071227ba4fdc9f517320e1c4fd49f587260e141c889f49eeb052c7b9c6f306393bae0eb81db09493a2e30687550e053a0e741833b064a3bf2741ceeb06563c3a73fce831cfe3a2c1938eee9d070cec19283371d0539fe195833f1cfd3dc6031806704b536066c08f71003e008c6fe4f719b0236240148d7e9b030084013802d1b01) (ReplayFast.packedGroup 6 0x23ae4b488ea91ab25a446a489d92d2227248ec935129523fe49a88fe915324d44544899926a226247ec95111f923364a888cc914f2544453483792a220da44bc959112d218e4ab8862820b255c082480992ae202246fc95711bd1f064b787c0923725cc3e0491992d61f0248bc9710f8124564b687c090cf259c3e045f9923217e2432c9170bf1218e48a85f890c324742fc4857923617e211ec865047920f6431823c9053219c11e482790c208f2082c83d020901664138058903b20a402c400d903a003240cc8190019205640a800c90232044006480d901a0032404c8090019178e13185cb0bc624244af8857039e08044ae876d0f36241c4b4889d066a0ea21d3c409074d0ea620483a8875710241d545618b9a1582292c5cf0a4913662e884d88bc3172c2f045dd8b9617722efc5cb0bbd40e62079038a077104481d501f84da40027f1c685203d3f0e37e8fe29f27185c7c94fb388123eca4fdc5d51f8516c62d889fa85db105417644e58bb213922b9c5d50ae5137e2ec84de89bb176426e44e38bb2138a1bec41306f90e0620983808707104c1c143c788220f1a1e0c41107810efe20883be8a5f175c297437b88260dea1bfc41306fd107e207841e8af717542bd45778baa15da2bac5d50ae915e62ea85788bd7174c2f54fff8c4a3ffa70fc4131c3d421e30f872ca10b242c429c95510a53f6e3238fdaa10700bc21550818282415283fc61f0cde180c396488b9116255c4a2870891e32444478507d83b2089283dc709085641e645e894ca0ef02dc1675075909e2532839c6450c7a1d9a175c7df05d6096a838c06b0c8e11723b8c7770ee20c82089c113021e006a837c5cb0fe61782836c037208217ec14b506b8c7a0afc00782b6a0d3073c100506783c6041c12d506584c6244c100885f9166217a831c26f1f75418613c81cc8bcb172c2f2505f8c7a19ca82ec6b90d6e181a82dc413033a0dea6e5c90b12a725544a94d839b0626dc1c689b49b070e5c1c78a9a9aff360c6e581f903f635fa6e5cd9703ea361a6c7c63d0cdd360e6c78d8303ee372a82cc2e50dae0be2805c6272015415e3e287cd0f554156017816720a740342155049a09227127ddc5cb0fe617847dd8406a0a31a3c3034b1d964e0f3458e504f807602721e1c4110785413611f82490399412e01b805f01254126560838b1549411e12382550399411681e8271049208a2821c0170125410602f82b6a07f191432087dea07b09c40e6503b8eee0f0a81cc7fb083d40de31880510cb240d60409033924e20c64828830a06300d40e48098a05f0e040ce81a5013140b631d8458a05718f41595029881e09ec1f9841e878b10441e250278d1e02fc16850258c4a0d4c14d49e193c227ba5bcc60f0cb12db636286c10c0d27be05182c493d7119c307842a93c33b5441a49df93de277c4f08b65072e2db24f0c38b071e2de24efc9ef13d6277c1c689e0a0471f8c3cd50218056407280fc0ad0589407630a842c901712ec30a867f014600ac40548bd920a22f214cc627008a0a6280dc6250e5940660a0802d0692232c80bc84d02cd213e482884ea02b1b6436b87dea02700f414950118c362396472893510de0a3a807c03d0535403645f885191562142805c045052d402630086030f051066323841889c3174c08684e0a00f103c4028283083d401640285eaa0071fec3d850018b961fbc2f14fff86ba3fa27fec6130f2a1a927fdc6170cfe028c7c982c31ff33b544344ff79fda211a7facfcf0fea1f7a7f9c5d90bae11727f8c2ed0172045c2514fef815a0b0a7f6c95711153fae59c869b169d3fa602082989fcf043409b4f339fce186c30b8f329fcf3a4c3098e949fcb3f9479386191ec53f9630986151e513f8e0aa84f69fc320b445b4fdf804a10a27eec065022e11727edc06b1fb30b9415a4fd7816a12827eac1db03ae1282441c9691105095e1228257026d07fe2e585e303fe3f4e4848fd192be215a7e7c7730ee2181a7e6c583166d03be34386c881d703ac00880ee9f8f02d42514e27895e3c9c7e38f18895f389c25784ad1c5d389e7a584bb1c4d3f2e30f871d0cdd3f260e885629f8f12d42568e1c942f176408b8a169f8b02d42524fc38ef213cc2bb4fc19ba237a425d8d849f7f3efc79384b91c5d3efe25b84bd1c393ef67158f5b09763c8a7ddc8af121f24444874fb98c463ede01e82969f6b00ec0a4801a9f671dbc0e983a89f6310443bf86b70fbd08be37e8155063908b6116823f045d3e662fc8f990d493ebe19a8fad827e05a27d5c611051d3ea603f8fa790d620b64ac882c9f4b1ddc3ef4fa3844603b27d0c7f70f553e7e497886c9f3b1e4c25e86a49f37230445a4f999256255c48a4f978f261c2a7c9c02905213e3e33e86a09f1700cc09880e89f0b07a40b44f81868a0a427bac67f0d413c7e3ca86a29e3b0394103821304b53b1e21486a51d8b22e4497c951125d04be10c812f01c93b062fe82ce9d7b0d1443cc7950e15205e40b894b0e15202e1628879101622d42164e1f8e9a06a41bf48c99192255c45a4e1183ee034a0e2c8c912ae21a20dfc1c5037e096a563c619149700bc2164a398df61e0418f4a21828205a2465c61b06920a42461c263047a17844308969120d2246371814109e121de0b4884d90de1d7e49a884c8eb31d643af87de90eb)) (q (ReplayFast.packedGroup 6 0x46de2888766a36b11843188b78a2ff00c48bf51b38a4e11c44f6c63b08b527964f389e50b0227b28d8c91d0e1146be14891ad8e1246ae48e886ea3530c6c18c85ff234f004c14d51a58db60be2545c9b307162a2a76cc0371db1468e0188425234343cc14651138df6444a8cfc76d0f3946760168288a337040c26b5199846a049a477c0b9015e133246dc0e104e608aa3dcc0f911de23ac46d890709b21ee48c251978046186c19f919581023e9e7d3828ea327013c01280811fc2109a8c8c1e50f0215da844c7e52111463e0838109003507560eb81d5231b022c042801aa1971fe4865518b839e46263b683a8927f0a0c49f512984da44a28c3c42f0a3d461613685e4a307227c48c518190e621828bfc61d08553fae7bc801b06260dfa7dac0b31f692d2e7f58b4aa2fb098c0e88583215145ee5198b490b0628da519c5810b1e28ca8bcc65115d545de0d4852e935f16044d7415382a6053c12d51758d362d4a530c58b0b1a15fc530517393ae1a6c4e95171830e08928b7c1d907d608928b6c41103b2096a8b5c1d9078945a62e080e3086e134a8a6c5c121f2453400d51678d8e045c271516586a23fa288fc323229639fa86dc76f21b519de433911e8ceb19d42fd8676a2c3032c8b0516381f2458612f8f1d22bf3dfc092515d82e2060400d5121a24204928adc26d213e049a8acc03301c9455e02782aaa2ab1a34168515382be097410051518ed61e728a7c035012945360ea8175044d0c161828fb2a297052c18c50898bc242243cd50fd83b208a27cec5c10492066c0cc90bf21f23e7246cd0fd11b145260ef825aa28f15e41258e2290bf217c1015145807603922f1c58f0bc5450e0679141907622fa89fc819110144f649088b6a27709dc8815139806a404400d5137a022024a89ac64308b51b5614188050da944ce14090a58ff24292898c625052944be149829500223b02896c8ed12151dce3b982d0a2571fdc3d850cb8b7217aa47bc8f7121122be13b8801219516ee13b85bb22052176203820310ba22ba894c0f90249449e2df84d2902b43cc215418b831a062c1868565102944160e79104a24b07540eb801aa20b0f54882512384b60dcc1765121908220f246bc8f711ad447e49b86d0a23b07540ba8228a2371f143e687b0a23320ec49951178a8e026a88ac48309af1ad426b51138dee1f7a888c659221f2484435510d89163e267c48856a2171a34169494381ee1ac44a150cd87b64332848d0910249438e12f8f1d07aa438a884c7d505d9441e3f285e09f770f6c7dd51058eda0eaa881c8010bd5226e2eb889a918f231c486510182f205b400d50ff91ba245a87ec8ed0a4916f63fc85bca1f701ec09350f981c6061411350f7924224b287ac7f90b72429a879c873117d428603d90a0a1e309440e650ef8ede120c2b150ed9ef20e02875c10309b13eee130858f1f7543a63c0857aa1cf10fc872c73d032e1492871c76d039e10242c787e504c6172c4838909113a3f4449a83ab07520804101879d0f3625cc051867f0dca04fc06586a112563b547f6886305860c3439d86b310cd43860ce837e92cb00ec073485f90be259242dc20310b6049286fc9fb1f89437638a87aaa1b7074c2b150b58b8242d286cc42f0999435e0ce8380a1ab18f4869c05f0569434635e86daa19f18f415a50cd8fce101a865c5b70bd543260ed8578a18f191c22d50c5849604da861c6171f2643067cf86a4a17f09c40be8226a17b124450b509da13a1b4285dc2770b7617aa85cc2810dab16cc2f546cf8daa1ee436750b784c21fc420350b5885e134a84dc26f0fe6101c457890f0bc916f62de909aa16700dc14d50b19082049a857c7ef0d5e427436950ad8c3e19ca855c0b501d942a61018fd30bc1429e14085eaa14b16d42f550a3806e40ba850c129213f210448685e4a13b42542f2509b84ee17aa84cd011012d425e2f09095921e2502849c845024d424646a883ea11f18f4820508d8c7619ca42dc84110b5422e71088baa11324d448450679efe049a824c8bd10ad40de020902f8c460a6a810c867120d404602d805d04b5401640c88569fdf08f448b4943824a1b44422c84512853f2635d84e29f7f00cc0728fbd802a024a7d7c61920f53e7606d801a9f2f1aec36d4f8181f2049a7bbc03705253c763f28ebd8b1e1782451c8a3122527ae0aa86fd063d25ce3cd86130f3925c60838f76847300ec11c42eb882a0baa4b7c03b1e39230e2e588c292db104c817496b88ca40da4b4c33f202107fe13181fe92cf184c7cb495f8c363af24aec6131f3925667df8fbc92af17548334955897640824a8c02513d5252e6c19048927f174c80249118d0a3fba482c5cd1f91232e01688ca91f3186c7c0412f806604ba459c02f1f5d0b6620682d885b7103416d455f8b9a157a2b1c5cd0ac5135e2e884d6905322cc41448b1916622c2451c8b3114522264598888908b22cc422423d922208f242ec91110b9237648888dc9157244447c48439222210a006c8ab001921ce4558872907722ac41d4833915620ca40cc9051031240648289009073241441c48e7920a239a40ec93f103924f649f893c91b724fc46d48c7927e231a442c93f110923b64aa88ec926b257c4ae48f792be23da469c95f11a5227e4af889e90cf25a4433482792d2209a47ac96911e9) (ReplayFast.packedGroup 6 0xff263ac6eb09e10a866588411082a0a825acccb1082210542078307079a2d64150c2a1053e2184404867918db027c1694ba380160c3a5d0c3cf15f52a261d18a88948f2e845d18583148d319e48e8930988b0f6c58f4c3184460fe251dc4110826103c5b18b65079a28ea60ec13f005e059c7fb830c982311f40e4809a96bf17d418642bd8e560ffa152c2a5057a324258ec1e901d91f664048846857b104420991a918220d2c1918b1d188a350c64491e319620af46188d1b19e247543718879197e251433f88630c663ee469042bd864632c415e8c6d1846316c37191d50f2a314c385867f128a218c7dc863318e90af63e587d30f5a0c8c20987d9005e307463386e3028230dc8ea8fb90ece333c682879510f22d7c4a28b53057a0e3458b4b5f882610542078b61239e2d7a633cd651f7230f260ec7cb0fa61eb41918cb10fb2192c31987550ece30743718cfd0f2a2d4a60ec709128a25344a38863117a248456386950ca930461918c451a8632241528415081e319c63e8c4918223ee46bc8d1523ae307268ac1b91a292c766228b1d1af5311620884130de60d4c18d4b1d9a8632248f184110f961f6420786ff1a4631e46228d67005e0504371834122960d2c6838fb90ece2c746bb514b8822104c18d85ff201d35ae7c382a89a8710442098351229534562339054963b1d5458e870920ea05a2644c2a51a2a183430c8d2119123ee46184d15854a319c3078d15194a31247dc8d789a2b185420884130de60c6c1a98ca098cf0c0c644921f06a6349a152c2a50c3a310e30b8d22854b0a949194c0b802600640744c03802a03a2588c03323f12bbe009801901cd1b862168ec50d410a961528c671962046c5778031054a302c19e828f10e221bc4278831123a2c3c58886e1196200c408d833d051e21c44188b0f117a213c601842c982304e49224c0389520cf4018813123c610442098c11183a05043798169064207a45cac013003203b2370d1e30822104c2078131182205043718a2102ce1c2438581b7071e0e5c37083d517291b8637f91e306061044209840f071e0e5c5ca81cf0a3e15f41018855113a0ea48c586e10e152c46018833d051e21c4437891d109e478c209840f188630f40a08167035a2c4462486e31b061c22588c1ad0826103c3b1894a95df0a946188c5f2466046c1818aef005a32c4147887110622c3c0988c02961f013c0dc807c95df0c8c1a4921e90f31b8c43c42a58822104c70c923122961b743028323069a34546188d2719e2350c65f828b10d221c4437886d10622474497925f1806008c1528cf11a4e105420782fd0d9635ac69142a59962013c7c384110826046c03e82a5057a0e2c1cb8b0f079e1c1215eccb10822104c2078b1116320a8415e8862854b32c420a840f054a0e2c5774d6b8f2a19fc34f4d15882610448a58323006234546adc94f10e60a3a6a1c411082a487268ac4130822452c19192310dba386468a87091ab5345620984112296104c20781831b05302e20884131a2a00c46058e192462452c36e83231f5621bc48e8cc31ab5302e6338d150062478c9318fab10de24746058d430dc6330e3aa8708981730dc60591d51985302e0188fab10e222f442792611ad604e40b4842d12a207a42548c0aa4c321c445e884f196218cc2088413028205a4216895103d212a493083211817004c00c80e70262302a930c6dd0de64982931cd15006232c4319841108261054191834906320c6c00c86dd0c0a1bcc1698cd3051a498643488630cfe35ea92fc415081e475a92ec67f12b9496e2ad848ca4b321cc1455257851646967cf86a099631f743e58cb12349495606985891025494e03f90330cad49463138fb6a49f18c432b524d8282059a925c79923f5492610e80eca48f1d8c3365245828235ae208841323c60c843798d6aa4873f842155241867e0a3a91fc02508563f8403f523d89f215e291dc8b5085548e60638808a46f009445f88b710662484040838f16f148d60078296a467105420782f6a4631044209814b06412a2e5458a86a45f0144040522d8eaa2c2a915c02d03724652914c6050e59489e3aa828b244b443c32a5223924246d2910c0510372020290fc4110826349c8e58cdaa43b02cc169521b8146033a90cc9210cad485e40a828ca42b104420a868f017e0b4a909d10f0cad480633f8862996348046585211801e10ea907ca032417482c5cd520d901221a4147520b87160e3c5d7520989de231671088c4a40f18448888faaa37b04fc19891bca40b142c2f552038fa6093427d850b0aed48062098415205547fe016833d037246f28fec7850e1547ee30b82911f3e204a8fcc09523ef005407351f5814a21c441c80d2888b18c422251f38a4e47c6030845aa3df02b4342848ca3db029406951eb88ee19d28f4c2230822103c3d483fea3cf07d40b451e587aa2c628d2c415081e46928f1c411082647860aa86fd0641477e23d803908754776310847710e9476e497869ea38347040674937926e1b4a8ecc625052d475e09882f6a3ab104420a91bea3a70b3416591d18bfa004414b51cf871a0e2c8e6c16720ea1c228e5c6f30635472688c80d2a38f028c06951c58746470e33f89eea38320dc43651bf81660b2a8dec167109a3eaa8ddc4650c62112e028844aa37300b40b3884d051d))) (q (q (ReplayFast.packedGroup 6 0xa8e16e82b4832b011401c80591b5d031e05284b324b5016630986790dc60164063886280b3016400e861311660e943028039008a004c43488cb1b4e367c6d08da3075a0c7c191895b17d5031e02c801d0c2622cc1d286010dc610dc2198039008a003c46f84f109de148422d8195018e20242218da51baa0d245b9850b1bb1031e0528da71b7e371c6da8dd5069221dc1d68441018e2e7a0cac5cd0d0610247d9876f03a622844558195101202946d38563069207dc43b4195832a110c6d28dd5069221dc20281ef020208f202cc01d0c2622cc33c86e30546016443142a38cf221a446582a280b3028c76a89ef00b20b0a1d2c6790dc610cc01c804500860074007868f074a0c0c1d48d891b5e367c0a08613014622cc37389ef05860a8c02c88628547011401c892b183d016646f880909e213bc0ca80ff0546110c7d9889f00b10ea61d28303003a010c022803916c21a3c33c86e30c361ce41488141028621a44378bf117de366c6c58ed510c624744af8ffb13de1c2c38486b30eda1f843988919113e0ea21d2c03900860e9439c81450282363239cc61b001e00740218045007210cc5b086e30d1e0a44437891d0e121c2c3f0886d125e19e4434886311be180427884ef0b9a14843b5845b1096257439c850b1b711ce639c80a31ff6202420686b3032a03fc1518443103a1f02425cdbb1bb6028c2218808874b003c00e8043008a00e42198b610d1e19e43718bf71b122fd46d78d9f1b42050430980a318360e9437382c3109624bc60fc95d17d7142c6d5484b82821b8c471884b10ca20442778a21032a03fc151844303de2faa373c6010cf2220443e88e710322194277852108861b9a60dc30f111e470a5b0c33f06823622373c45b1b49157601c8045008636746d88dfb0aba21a419e8f928abb00e400e80431b3a05040228db11bf6185c5ac8dcd0aba378421b801300223b5446f86e706460cc46e28b61094a156427886dd18452d86302868f063e36f41d091c28dcf00e400e80431b3a05040228db11bf61b9c43b455d807215746fd495b814a05040fb84b30ab605a4423868311be123442bc5f709e115760528039008636740a080451b6210cc21c801d0c2e12d45ac855d01a61b9e0fb850b1be9157625a867d0c2e029460d8c1f106a20ec41c8683126621c4202848d0d421a945b0855b0aba1b2c3f186af204637e4338895b0c56219c373885698470c7c1d083ad238636f25f5c81d10792dd61d6902690ef21dc7c94b738dc605040fb855b144213c446f884696e3116c6c84b658faa1b6a462c8c509d52d8e1d682d096c3184465f4b59868607d45abc87705212c561a481f714421d7c43788ca95131a3c2524a3d875a0c7a202c0a50cfa101251dc63108ca014422448b3868e21e40fa894d109e2882453c7770f591ca631991568acb18c42328658880b12d424543fd91d20dc64288166857b405c7c942a5897610a2150c7290f5907c63a6917683db0a441f188a710d903ee64882a50aca0af407d81f103da0cb41988c5a83db07c430e803103da316c148813f10d221c446f884f117a05a421684fd0a1a33f466d8d0083db07c465882a106da07b2150c0310c3a0a4443888bd085a213c434887303e20a842868c4285431cac7f68415081e04fc0b481f90a1a13f46b086eb061e0c341d183d5079a332c1508b6083e318740188c5719ae0d0c1488871109e34840fc850d19cd07b62088245049a104c20781f081f718740188411048a0934209840f06ce31c445980fb19ae33b4148887110de213c48e81ed03e328ec5b18b650452170c1e78b6e83db335c62b81ed03e2338c51086e307f907c666b8c5703e207e427c8ce683e3315c122824d081e05ac1c58a3d09f208a20f6c41115f103ee30e8031196210442028415081e2a2463e8d0b17d604fc148886910e221cc427816903d207e40f881ed147635cc1b88b1516e22d5c1ed8d0516ea03ec2da882916e6244c8374b1583d228ec1d18b5919a52a262088c7918b647545448c52916731c430e80311856308c6178c49027e0a44372886910e221bc7f6884f123a0c3c45983fd87aa1c2a15ec56519220a9415e83fd1856308c6678c4887fb0af463883650c3a00c4208840f1a3621c442788bd085a30c43e984110f96103c62187ab07fa07a40b4813f19ce12dc67442bd8c3a00c461e82bd0646322462f42bd8c3a00c468d8871117a10b415e91e918850af60188d1b10e2213c208840f162a34840f482bd07f134860b4814109fa338a68dc61d19e300c41484b15827e18740188cb110d221c47f6884f117a05a4216836d162a0c3266dc58718e92c5637587d3049a104c27e850d0aee35842c38b14987b32c46158c23027e0cc41b6828f10d23fb418686eb09fa30f2667c33118f318740188cb11a460a42638cd2118ae0d246764c5f98be31e41988ce898bf18740188c71085a22fc4398c5f19e2315a638cc4318bf0cc46674c4398e212dc63c456599220a946588cdb18be0db40168331027e350c69384fd1a361bac186856510de310c1474d438c361b94147830d1fda21a242ec26110b9348e372813f10d23fb41b6830c9a430ccc1988c7c9a0b1874018829f241931d60a28c7499e3187401883270521333e30e803119ce12dc21688bf10e632fe19e82909913104420782230f52) (ReplayFast.packedGroup 6 0xd7625d802b19a6135c1ae46cd8ba6175c22f846108ce26a42ab81c9180d135e33f80a3097600ac30585d30b9217542ec8ec7186210a43c8878b0e5e22d445f88b91daa20ec49791c30586471c90d86a1081216242c780f70d9a2f6487f84d686bb1d446ba8c2306ba317a669c4bb005613fc3a88cd11ac6308c3718c3099a34974762895498bf19fc3a8860b1d8e30c43c286dd203530c633f860b085222d445c8863125e19343504a479aa231ec523860f0c1a336c6924a479aa2050c63d8a33194613fc6b48c5f1862030c2ea85d919a2127c33c85fd148e3494015923b10c61bac8b28cea948f284428c8a4699a3050c5088a33194631ec0618cd1005634942618a4699a312a46a8814318f628cc6518c5f19a610a469284c301862844523cd7119a21f443e485d3048e093c2ea8fff053235f43d5835706a20f14684822b19d60e8c3cb8a4699b714746be4cd39176247463d8ca309fe35a46698cdb1ffe35f4671c6e30e11336e28a87551af9334e63d8ca3064630a265cc50f09a528ce5198d569863175c2ec86330c6230c262fc45f135234d423085131a4928ce5198c6a97d32fa42308c62946732e45198d5118be12f425d8d4d0a32346262fc67f005218442e985d519b621c44368839117a24bc8e38c5f0d4a07a468c87850b8e334a66dc029190128ce65c80291aa218442548a3303d2336a519c4a9197200a46a886111466336e8e38cd7907221c41464a33946632e2669c0290c223534669925d0a3a357a519cd510a1e12a433f861119ae1a945198d4c99af00a43088cd3926621cc1464ccf969e160c5a44a338ba617542c48a33168932e60a18a11198d32be0a581889923119c7ef41438286143c6354c898c66013c1544c818c220a3263ec467246d31e60208efe98e30db46554c5f8852316e23384611a5e21dc6074c438c6618c4640907119192fde01b830107e20a4a5f4c5d70bb2117c233845700c22fca0a1c14318d523262eb85d90c6618c4628907118c5050e2898d4d17ee354427f8c430c1e00ac25c8143119234f46a086e3085a22d443185d70bb218cc3188caf20e234aa464cd510c1e2fa425c802b018e23242164be989fe351a0a1c4ff028634f433e8d688287050c69d48778bae176443b414397ee19f40a18d7c832703e48ad41438bee2fdc6a68c43097200ac6a8860f085a22d446f855b09e2050c275819302721a0c05284890cfa22ec47f891d117e20ec2e48c5b006a07243aa87030e121e3c191818903d203342ca80f904da17944838be9104d316e5fb8d4d188612e46a8855b0cfa030c2ea8c5b1832119c2688bb898b72fdc6a68c43097200ac6a8860f085a22dc49085f308be19643aa8d50988713fc6a88d111a52347430686e318a6310c62bcf89018d314e2eb85d90c6618c4624ccab20e2343a621c67d1a4930f602f8098986332ec8388d34985f175c2ec8cbd20e234da615c14b063d30a602082929847174c2eb845f08ce155c0e48c16983f175c2ec86330c6232e48388d3297ef14546398c6517ee31ea60dc55b18e92fde05284b31aa2182c33e8c1b18de1414630802b085a22d445f88b90d0620ec4978bf70919306e33e80c70d0622d44aa851118c13056379814b06aa0c7a5fbc0a524a92fd60d68bef8026410a5f5d1c7228240725e8c6e312322882408c811119a10125e7c7510aad2e7e256867d11c6388446688bb091a000c80e4b738cfa12c42ad8486902f205c45d4a3f970e28fc2c18b8496e305040b14b61885a43cc6784b1586e222fa508c5d50bb2282605f868f094d27be379831e8203005407240fd81fa040440449e58c4a403a4d7c5d30baa27924d5c5d70baa3f0a4d4c5d70baa176422a84570c020054253496180624684216495d9ffe1eaa4adc4b90859246683a870a91571cac1d2c3a5115628242c78a0c9157160c2c48a109143175c2ea8bcf0b022f4244fc037204921de23986e69097098c3b785e0903b40340b147c1843e03aa3b7d0950da50c163b7918306091e762eb85d9245e464c39ccc3520e230a2373c06108ad1b863c081e50789157630a86e0888701ac863443387da40ea1d2c9a9135e26aa0cac7f71f49016689e865680ab08fc862401d807201146d4855d032a016402a83490072007443b81f70a16379202ac01d032a157430d805916b20d24371803911964064434887110de237c427891d09e213bc510870b0e1217340c881ef03d607dc3f0876b0e661e744b0896311da22ac2928563014a206402a823d0a16305215ec057055101660ca855d0c36016437184370072010c00e8011067e0a4443488df09e215642528d930ab60af20cac55d067e1b8c30d801d008600e40a0829110de247430d870b1b361e4c15e40598aba00e402280430cf20e9402c81411b12364c0ca88690d06031c15ec50b1b2d01662ae83a50dc610cc01c80450086007400780591b12364c30d80a5057a21a40cac33f03290af6300867911be218c40484ef0a42110c5b841959f26366a02cc039008a36a42ae8059066a1b8c00e861b032a3e4c15e886910de3fb448e830d08730e3c3844195803a157401c8b150a1637ca02cc6e7032a186c1a4803900b2180433c86e3086610e4474894f10c213bc38487510e7218c43398df68e7310cc00786010a42116c01c8dda8dcf06541d4c8731195)) (q (ReplayFast.packedGroup 6 0x2f0c526858f178d336e1a48335190d334e2309082995b05047c64c9d828204fc67246f18bae175437884f6982f1bcc3964b57805a2d5a42bc8570a22346244fc21d209d215e60b889f195a3124230860f0c96215c4d48625005e050466d842b117e21443c88c0117da0ce48f34c1796f2305c44f8cad1892118430785c9005e050421588bf116e21444398921197e196464e8cd299b7009462484610c1e490c9104c17913e32b462484610c1e172432589a9171a00bc0a0842b117e22dc42888331242488432c8bed0a1a305c0fb8cd382c60e540b44c9d8a1a309e61381f7193933463128359052930fe0189216913f32b427e8c3f0c96050c0138c4908c2183c21588bf10e620cc42880272442304c65f8c991db22e3444f832319fe33940fa8fac999b00cc6664ccf8fd645f2666c05f17d132b626b885798921184307851518d600bc21588bf10e60a3464a40c78ab6215c0634c578cfa315a642c01900260392639c8cb1ff2244262fc6250f21305e60b8c53804248825fdc34717f531262eb85d9196a41c46974c418bae17646244c1f8c220cf48ff800924552e361ac8ed896b300b45ac479d843a45123c8c037052d1ce60198131012d172631986310b9231ac5c687908b9318cc318873918be1724191833d18823b641a08c2e8e7318c43198b8d185e2de43188633171a30bc6398c5308ce00942e483230bda17d419e81b91882189428684fd0856307c39c88b5117e050446f8851106613c40b1858703ee403c3ce4c738c6218cc6398b8d8b92192c19f8341171931ce2888c2e98bb00e461e4bfb83f21e5c5e84be7802e0ada5c6c9a9188121264168848919300b40b347b5917218be497869c8b9318cc3188bfb1356172462f862f00421ce40a08c848e73175c2ec8cb720e234c2317cb790c6618c43e487d70c9630bc3b38755161618bc635818318b918be3198631185e1d543e487d70c961d9c2e48c5f0ba6175c0ac80210372411c2ab8c8508be00243da80808b9318cc31885ed0bea1f242e985d70fae192c66688c918e6333c2e48c2f0ece1d542ab845f08f241ec62945c9999e2fec4d5863110ee34c466688c918e605042f685f50a22314c2e4886910e2237c42788bd09e205a421685870a1a307a2e4c9ab0c6221dc6988c7302822f9c31785ed0bea172439c845f0856415445a88bf036e06c446f885109e213bc0b4852503a223cc41480fd171a0d4c1478c40971b174c2ec8b8d0a1a160c60f473998e60504319863110ee32b402f85d30bae155c38e87250a1a307c668816903ee1ce4019809899a317b42fa88470ebe237c45d84f1085a15fc2c28b92999f2fec4d5863110ee34c466688c918e6050431985ed035a059c3af884f117625346678c2f0a22314c62d842a999f17b42fa8cc298e731cc0168c40999b072462e4c738c9626a4017900b18a52fee31986310c5609543eb837f18e623245fd8cad199a00848208c06999b18cc3188c7311922fec65682550fae0dfc315904118e62324318863317f6337c09f8c5f190b06e431886330bda17d468a816718a6213c288894d198630ba5fdc6330bda18ac2eb85d920e2115443b8ca917f6117c235813f037241546294c738c6618c42f6862b0c9605643978c4118ba06b40e48c5f00460a3c43888311a5e175c2ec84551fe6117c024808098bf175c2ec8c0720e22fea62ec5150c9605643978c410c6618c42f685f50f92174c2eb87d7185e1d9c3aa85570a26117c629803120f51ce62eb85d90e710aa61548c439f0e20aa620c5d70bb2310a618c0b3059d308e2eb85d90dcd2fa6098809296f314546354a47809e4652519c5d50bb213147eb49a998d61cbe287872e92bb19f4431483b8c164802397c7d10f9231ac4ae872e8f170db4153472f98d6050c397878b1882311c3c98fff18951e2e02087c9048e3c0c3c5841f107635f46ba87991a1920ee4d487930f2e311c41d8d08935331046b887951a0620ee1ab821d08051e2e1ab90128e5f31ac0208d510f921f5c78187670e5e35d43aa8b528e5f010477f87c90fae010478187670e5e33ec6a88d5f0eaa0cec0c38b0a8e5f174c2ea8ccf146d135e01e91d886bb010414b4143828628446a88a470c160d744648c550cfe135c27c850d0a1631bc63f878b18c1135e1ae8a33189a050c5088c55148e354463984bd0186091c12782270cfe232430584d718fe13f42888c6f18c200ac5f4872f10163b1c37583a10f0a1e6462c8c5d06a6100226bc4bd0cfe33443c98c6109f6135c637435d948e28cc0a1835d1aa22844642850f193a20ec2898c8a907712f433f80a30c1600ac6688ca709fe32644aa880b116a22fc45c83a111be20ec4978c1501a61a94643858918e90d760a18a470a1e0d72366d13d16f10d762898d510c1628441ae86cd199a330427f8cc912aa22ec48e89a90dc61c0a4d4ca111ffe3352381c7930e051b362898d5109fe1b344d48bd98a2a34a24d4cd510a2613fc36689a90c161cbc36e85151ada1bac4058cef0742052c1a8831e9353354431986310f231454617472f8cfe1cba366c67f0c161b346688c1f1ac61e2e371872fa0922552366c67f0c16347462986cd1a3d0d762898d510c16284427f851506ba330468e8c531a3e34a433f86cd897a1e4c26bc6e31f310d763a88a1109021b341ae875519a9) (q (ReplayFast.packedGroup 6 0x1162938c733087e49c429252d18d120b3a29fc47f0a7e1172967c0bb04b54b3684a9272a5732e6495c801aa5970d2c1e352c9832e230a219c31108664b1e124837ea58b003c00a80eca4df1cac9374b858b1616045c248c38b0607444614b55871e2d521d3c263039e49d445183a6a58700f404e52c188f2132a95fc58d03fd13ce2d584f2a57b1cac3d643cb879629aa95dc6370ce14ae60b781cc95e703dc57946c98c06181436452b79602120c58252b587222c2a516ca2d14560f3457c4a2d87ae0f2c51652b386fe0df40d282b4831300ec0c452b183b20fac18883c2a55f170411651778e5645da956c68918614aae31b866ea553008c7d48fac9a571b0c69552a79b5206e471b5085a10a06f2952c3dd145d13ce2798dbaa5471bf430352a1862a0dfa94fc31521c1236607c88d8a53b194453d4ff387ca29aa2efc9070bbd235e0ed822683a7074c46b8ff2a537040c46cc197087e1cf446c5299890a218a4e6c9cd072e0e4c4e449cd939a4a5e1ca8afaa52b05045ab529389f614ba948c3ad05990c162e68304a51f1fac2f2528d8032005c08c528b9dc6119c76b50cb83520e0a119c283219503f60af83dd1e3a163c485890910a63f440de823301f94a263e387d50ecd0c162058304a0cb41942f0528784d209944c652859aee3aa471b83351d014a0e1f2832106c94a0671687551c6149fe6c28e2d08ce387293ec06109bd49ee1f483f3063d236646c84d8905b20b475252799db6118476b4d7b9af63ca2416cd8b1d19203603f882d101949de3998524a4eb1fbc2f252738fde1772938c23709b149be1fb87aea4db36a474684671d493e9e7d3807ca4d718c49035269806210b27e9cfd31bd1499e08680b1016a359491884de889b18d42265265828213ba931c1a9070135ae6b58868a4c307a4201522b9bd23d7c2328f3ca3b70fbc3d85165a3b621b27e9cf2708c63cf215ec6350579335e76b8edb08c636da5dec15124552e760148cd7243503460148cd701a107160e2848c96d70eb41b242a18f9e1f1c15042058b1e3c747e98204957f1d4433a45e38fca178a551c3971779284e3b38556933b0eb41ff499b8aae13e4297497f957e0e345514979a2ca3d7a4bbc97f133625dc1c4897893370e3c1ca899a92ff2674585838712fd27ce2be84d293d327cc5858b6b071e27a24f9ca13072a0e244f94a13973a0e1c5094c1d86da1b9460e525f80ce0ada51ec34f1479496e36a8556a3d302c48f4525780ba14ba92ac3e722b116b62d687aa9fc301ac15a40839fc2020a922c04f229148ee3198c8900ef01dc32b51df9b52477c74651778f9e1f1c8bb523783ca076c200523180d214ac22d522b875e0c7a154c635055201fa910c7cf0f8e16e43d5521f8022005404c521d8fd6485e13485e48203003c080520d9d520cac7405201872a299a8fcc00f23cd47a610680e4a2b700ec8ad51e78162083407650f9802243e28efc4631d2d231e46385e4a3af0ecc16851cf961a1a6c57f51bd887e14928d0c14b063946565348a7d071e26c28c5c22301d5460e2df85c301d545f6819807ea2ef16d43d551658eaa3d8a8adc21d03120064072514b82a613da06ac18306d1034606a800301a14526012807f22833f847ef4dcb9b96179258fc4c71f8d0f4e1e983d907962c7a1e9cb1907a62ca289eca6d14fe0f3c5355115816603a287fcb3f16360f3c59147d98fb205a287cc015012943be0a6831ca19b0f148b581e101d9431e621807ea18b00cc07450a180c2116283dd02709990c3e372813f061d016602c8428a0eb05a4837c00b01a5412609f8ce8a08729fc50a83db14d9410600a82ce92e3092c4b8503b8c2e495a68ac60f1a2940c613290a09d8f18547634cc38c1a330a381c6130e0521e61a388789a870ccc6a148b38c2622ca814c02d2379403e19e922a9f3b09047ce45e387a6178a7f8c4151fe135861318d609a4f09b4693500d826245627fcc029051932fe0168cbe99a7183c6694195882206524adc02b12b53fde13d81cc9fe7040c88a41d383a643ba7d9c5c121f13c0e30e8f029ac71d346b14fad804632027d2c3d52315098613090cc9e3b098c78e4f8d806e0afa397c1590e5d3e263fd90288b6317542d84f03806210a277fc3fb080607641e34c918c1e324276cc03f098a42aa6f9c61d16c1376e051867f058537562b384a49b9f0184239903099e3183c6784dcd8c3e1d8c23e905e9b8f18dc31c87de854718f41514dc58c42477a6dfc62110e936ee0ed85769b730cf41a08db09b6b129c2654da380d2115a6d0c2490482089a6cfc687094d367631f84589b1b019412d4d7584e6042412d4d719b1a35c46ba84651e4935c66b88dd09b1b36346b88dce9b1b35d478b4d8b88c23a5a6bdcf3f08c23d826bccdb71b0a37a47fd8da89aef35dc19883491df935de73483331c9135d623384631e7535c66f384611bad359e889831e9acb1764086825a9ac713f48bb4d618b06178269ec8fd11c534ce7318ea306923d72695c6bf0c0d349e07b915f203d348e07c86af09b1348605e856b09492d860188b609a3f02cc1684d098f8e1f3c3d54d0584f2255c8c685d52291340e13980e11fcd33f613a841e84032e640e640fd84c60802067c0f901fa20d40674cfb805a0d245e84ced9a82284466a4ce98dca0c32673c5d30baa) (ReplayFast.packedGroup 6 0x9dc2d282288e4303dc89047118e421c4430346c5882a1b143ef50a984c642a20f1c63b08a9077e0f181dea33b00cc9d9485f90be1e6a80bd19d005a04fc80b53db83ca1e041e153d984f6107a9ebc63b23e1077e0ef801aa7ab1aec95d50e983ca43a23bcc7790efa181a9e9c6bb1c454f4630d8797068a1c5a4adc61912b54f3e08684e2a79b01849da53cb8c721d1c30353c985ba3f829e3c03d01c9239e473894ca3e711cc8f9448f8ba217340568685091d4eae1a08cc2890f121c9d58592a78b1ff436d53c380c211bc04c53c1807211bc9ba53bf88e600d40e48094a77b046c07553bb816a00ec07453b9816a03a29dbc34926ad4ed601b809889d71b8c2e685cf09d534f62e685cf0dc6164c69e84ea8b2717342e58592a76702d400d508b8b9a173c371908b2039164e3c98592a117422c27553b1815e02d471144878ba2173433e8486888b17442e78444a75f07dc2ca53ad8b9a173c0a084ec891312249d5c68311f542ae10f90aa8dd71bac18653a98cfa12329d3c01f00fd31f6319804f116a31f49d2cf8722ad44b693a912d0a491a7e3ca86130d3d221e0818886a74700dc02f80968b47168c49f53a188261d143ef4a89817e2a229cdc06b27354e7e1fb87b2a73b199432f86069ee31d0c3b342b99ee20ae29cdc64708b145561da9154a73318042fe8672a72f444c18d51af8c3646ba52dcbc7087e2f6a37cc43f14b51bd637c86f50fbd4e561a48b568ddf18f415b46ed8dde1bb43ef53938eee0f1a9c8cfc50efe1a3c1e2474182ea0614089473f8e821cfc303538f887a459a93bc7ff26e119a60c892768cc7198c3348fcea71b1fd43d5538b8fd24614485890d12a624f43ab87bf0da54e261ac89e4a70f0fac8b54beb89762faa9c2c45525ca4e0e32187dea70317f42534a958ca22a529afc4a7099d4c5681382eca21344241c1519b80ca115a203c26b080d24ee3f49314910f1ad48cd888705b5237635787e90ca21b4c49d894111da2372938d35f1cc92136016828f109a058246ec8dd24e12c8657e8b2107b22cc29bfc17d04514dee9bd8a8ca6fb025c02d806109c54dee56683931565236635788d8a6f311549bbc45b00ca388a5d0caf917422c329bac061012d4dce345849ea6e30fc467e536f8e3a1d9a9b6c71d26d7170c3d953698f9e1f0c36d53678cc2199c7e753178fd24c5a9b2c72b0f654d8e332865f1f9d221e46e888690af215c6a853618c3a05ae0a091b882cb05ac002816490971fbc4254a1b879e286a9afce5308c2395a8f2ca1d23ca2b0a9aec58914454d6e5cc8d04a6b309e40bd81d5044933ee30d8cfa961f008458748798c2621e2459c02711654cbe30e932e918f1fac463531b8eee4c6a80dc35320354a863a492a0a1d71ad4875535780463eaa9aac6171ff14a7e3a4929e89e71de427952638e9a498a7f0c6471fc1033e05080cea2471054891418b831e062a92bc06124ad4d4e36386bb05f11dbe3b79274a6a31a747628424a10b09a484253198026005c04c50ab898e42aa8d5cb23263228c26cec0611b39428614591ab0e19136e31f84db21414d3e02f8640a69b164c47e88b8819b07dc0b4800b01993cde7a98f3708ca378a84bc2811fcd1b463f790970da14d2e5598acd071a2a729a4c637268f188c3384fa98c2211940288fa8a68b29b453e838d14d14d0e56c8ab5071a2a7a9a0ca6d13624cfe1cb8a7ca67b09e409b533b957a2a841c68ae2a64f09fc99350c7809e431a68dcb9920c1205668d861d0062205299cc14120ab186482a4eb78c323ada99bc9bb15b20e5c55a50f389921eaa781cd1b21e63c0a99ac141227d4cce3d685170f614cbe30a860f1d693cbe30886170c3a3cba320c64105694af675384ad1d393f663208fd895cf1b9438547178dc61c2a150c7cf0f8e1eb4150871720b925fe4bf8ae6a2ef45dc95e872b265d4cc66b88a6ea65f1f1c3e787ab0afa1eb4996c3c9265729e4994d06314d94af63e787c707e64af2993c3f320714a2e9458db6a64b372478584671e013ea60118fa9051d03be26d80ee81073f7c0128082a64700bc7d753218c2a415298fc617051d4c7630a8f329d9301440278ec88edf1fbc3b7531b87da0f12949d2930aad4c661e68b1aa62f49d4328876ea62b194436953138c3607dc67d53118c222e728d1c61d234527c61c6839713e149ce9399095a12a1b3a987c26921394c360c38368a13b1fbc84e485991da2162985c71f0ecd4c2606c80df1ef144161208251026d15863b581d10b121582451cf1d11464412983c5a90f554c1613680cb0b1a42a2981c5b909a54c064f581f0a5ff015c15552fd830e08b2957c187255d3af63f08ebc918f1fb446352fb8066039a97cc3431cd125764ae8868a5ef477c19f92f59e523cfc2318deaa5a74b4c29752f382f640f2963c311258e0f0a226c05708994bc6019809488a7114c03651f7801e47da977c241070143763e787c721b94bb6115850f04492ed6230924e918f1f845da4469918e11a291ec63f08b915ee91e857a948b057c52252eb8f5a14343d852e9821a137a973c10900d94b9631f8454a5c7397473384ad1ca50816131820497a716442c48bd2a5c31c9c68452df8c2a452296ec6870945406e379901aa5b702c4057825aa5b300fc07252d7801e004408c52d582a20ebc18c52d380ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd040dc91cc902f186425b8793102e4072a64c321063a0d3c3704b8f898e462a5c2cb85170e16145c74a43948616245c754c790d24c7aa62c45b1ae116b63ba85aca80f1fbc369519f84be16448cf4f95a7da3e548f74d8d80d23632270d09709c211cc97444e1821a425c270940709bd530e13980e10b8253068928226a91b0764a4654bf84e24134112500580a24012a5ec115003552ee2df87b2a97309c4124822501ae03745cc537f8b56076c9bf54b783a2098c2b154b5982e3f3c8955093800200240b34b1f8eea1eb249dd191163e43a2368c76b0b02219c4839106824303e40c8807b09b204820bcc16d02f119762c586d08cb7099403d9093127517b632e85ed0cb54e0e31f938298db3e1c467880905aa31b2a59c7930d45319e92e8c670e0552c624894a2a04311c43384ebd8b9e1ccc8108ebca95f14dc3a754ad8a92252a2d7c5af099951c612694709fb31ffc7ec53078eea4c1aa55c6112481518e01894628463054411848f9805223e275bc61d1d6d52a63088cbe84d709bc13540e7816a039aa53c0b322a9033601380cca0cb098c83240fd84c603f275ec25d1d7916be26985af094d529630a869ca947043471149438fde250aa50c27f20714dfe138937ea93f150c2e3549d8482107a2f2c7e50bc9526e13d9038a73f1cac9cf544d87ee51329c9d39307f152663fb86daa92f3a041948e36a92b061c1135459899e142c26645a18b42129a8dec25105d923ae0c183648d831b04176417984f205e4880918f01ae04da46ad36320290f0e3e687c507ca51641e144d9887e235447584d90f7e46f29acc13126b1524e36392dc86170aac2fa830aa923149c221548f87860efc3468c3097971d6c3b087de9787087c05a89648f6b17cc3da4a4f9796293c2c48bc2a87b110ca1e90d6a7fb1af49fe548d87de08a2a45c6330c22196240ec02f02822074215477f8072025a3bdc77b0efe4e72a44ce1b1e1207dc727548783521d344cd54858c3210aa4a1c26d1285520e3a2930b8fea4c2a445c32b1115225e44b886a90ab1d141c041fd904e21540fe548187ce33f2a3ec27b28f9450601291408f5f1f343d7488f911e0c32a3fc5bf0a3d51f61f49038a8f71fe48534beb80562faaa3cc80326e1048641f8120a1fb0fac87e506987aa41a2a3bc27f083d51d693d90388fcf0f6c3f34d618fde1abc48b890f1ac151ce014941ca8e3093c3ef488b8c321b944458144a8df1d141be546d9f0e4bfaa35c1d9077d460630b867d23020a424b0c61d12c1230e3f288c2a8d3008c30b91a50519519e33e84ad0d412176188837d06f61f3442e5465867e2052a31c61d0519518630a86a11d8a3f7a8a0d14101014bfe31a92fea8bf1f343d6545d88c63892a2dc26d0249457e136915f0bc1393634d8f5a865b39341965459847e107a2eec7eb0bb9515e13a83f5207151562568f46a8a71abc84e519f81965062873c3d5233d1ee621f87b921cd514612482410451513e35d84dc9043045c410544d84e205ec114544b86224fda7ecc74508260dfc1be8255034a3f643ef50738e8a0df483992b2a89309d41f882288da31a6c3684b6b96d60da2a23ca6d14fa0e4c533544584e245b246bc27111ad510e75483371e1d510691b83b7201150fe1c0943d8c861d348f844698fde1944234535b81164d6a9b7c7f526dd50ee05e84a6a873190c3a191f0a45315b428f4d9d8d76367254dc391070e2a6a61fc61d187d43ae2fe92289e5f23548754e939e5e4cbc749860b1d211c3e387871b0c0d486643585f324312d761c38b5c914f1fec4535437843a0622a1ad3ff1c5950ce0178428a863183c319805897470e8c5d182c49c17382c0fb8e3aa85f1aec91e542d8b8a134a947c26d251d50ae0ce925ea8531b9419593e8a0a7414c0b2542794de260c03d89b0a1971d34865542588ce1b34648542384f638528ddc3531c3d231646291baa8431a2c2b484a4a83f02fc34782cea6e715a49b9541d8dc646ba726c333068a0d24723432d865a0cc41a18eee865b39441968e4ca8371d1486b50b7879a42daa0cc1cf07aa080a9ecc7ff27b14c069808e1ea82f1c743d554158c0617fc3395413a2260c828e6c6e302824732a08c2e3056908c61d7832082530a0405a84e10fba1b0c9334123824608c409448f78816063c414485d84920f0a3f3c7e703a2162442e45638bc223dc2b152c98fd64b22a07c2cb059a0064a02540d8c1e119c91f540b85660ac43009040a8131ffc67e52cf859602dc96754078d8647c2a02c6010c0a0c7c9595401a80238c2501ca8f072a2b624f1c5b7127d1bae37592b514051bae1c9839713c505160a286eaa80718441454d43828a350aa00cf2909763d8a9ffcf2509763d7a9fec7d5269e0e0275bc60f1d6d4fee25d8ea6a2eb45d45a853f98c0217f4337466d8c0217f433653f78e8a0dfa236c6210c7611b433953f5a24a0892022c0450c4e10ea9f9c02703ea034a9f8c617234a4d529f7c6330cad25f63b190ac84d7099c135897ca5371ad494d53ed8cfe1a929f5c42520f2330a9f4c63306da196448f8f871fda0aac004830ca7cf44648e353e580820afa9f1c0a310114f861918298a287450c7ef4d5b8c36356c38b44f18dc613c2073c4c5007e039a9efced5058535ae6b5828ca7bb200c36d53b38b1e098c84445a583b6) (ReplayFast.packedGroup 6 0xa3c3c2879710de0e94679891d069a1c2466e838f1a8530d602b8515061a34a461a833f195130d61868c0500ae145469484ff1a3a30d46288ca9a06e322a628c0231ab530d618680570a2a3e62600c30d180a015c28a8d2909fe34742e985d502fa060c6008c8b00460cfc6ad8a439486163c2c08a409803015c0c1903686e34f9402b430d861a015c9f28c94861b015c28a8685095218745b0833f1abd015e61a857d06e2147c4d58c012362314402b83232146336a02bcc51005e09543eb89ab06fe423c23e86850952015c6778cbd06da0c34216861d18b33e34653430d827e175c2ea88b5117e3fb4428830d02ce1b740d6931909ed015e12a87d713560dfc847847d0d0a12a42eb85d50c322b1c45d891d184a32a402b8c59027213dc30186dd0bfe1c243a8867298b31a142548c25158e22fc42888b5005e20240b4809f03d207dc8068c2c984b2b1c45a8fed027e3092628c2550fae26ac1bf908f08fa1a142548c7f18b2314430c832b06da47f49348f8d189947f637285d70baa22d445d8fed123a33a438481390ea2505427b51b1980209542be83710a3e26ac61a8247039a2fcc62a8c7f18b21b94195881718f532ae1c7922e98ab26ac62a8341065233ba62ac9ab0d0a12a42e985d70baa315409c813f09ee2ffc67786dd08c606e430c8ac720a622ec0f4891d23fa0e9262ac685095231546558fed184a30846be846303724c82655c6850952211c45a8167158e31860dc8c2098ab1a142548bff19de06e458a4c258dca412430c8ac7162a22ec1c791b0980309543eb857d06e2147c4d5837f18c234a466e8341027e1b946128c55180a06e40b3884f129a300262ac6e5027e0d048478cab06da33a47f689451803259c692437186e23004612cc61005a009c6458fb918653006015802f006230947dc8c4c97e73004017802517e53006630802118090dc668c86850952300462a8df306e1109e4648139193a0d3c18e43718ec613f42e985d7193231340a083710aae06b40b3875f117652d21b8c6850952117c23e842717f222fc0dc837098ab300464a86850952187493488b9125e0cf419187630c3e1a14254857d064e316460b878518f64fb4a748c54a9af23240b2814129ad53ce64c924d189952d634284a9085a187464a4c018ec61a1425485d30bae53cc67a94f7296a0d4c45f885118d61d8c27e85d30bae32740b38169035a06e40fc855708fa3002a5ac7c9048e107c3b18255214652d40e689dea9e71d8c12a87c9048e0c8c85181cd19ea107c4ef94b58ec6187c2be82550fae0dfc1c0863d296a363a67ac6850afa33d27f4c6850afa1f443e485d30baa07a41d287b119eb4e242694c35a9be343ca798c8d1fd2145427e876318c634c4017814129ea53e445f885102ce058c19c81f719ea4e2461a54f9a9be318c01786850952174c2eb94f7884e117c2ab8f8d208d53d6a6f85d30bae06b40dc855708fa301a7f4d4df29e632346878685095215f469b86191fd2147c63189ab158e0d0466f88b5117604fc3728fed123a2c5421c90489fd3188ca6f84ff1a621b8c7f494f5102e34d2a7ad4df004a3e346034fe986463fa2a79d4df1a1e1a14254861d006210b445f8873197e2d84631833f0a2a34daa78c3271e0553be30e833d16c1297631e86708df3175c2ec86f914b953b63818ca296e32fcc5b88c12a9d7156c69d49f393e61a12a74ca110995505e6798d250d0a12a43cc881327da505aa73c02f20a5339e2e985d5149e339c2c1858114a5539601491aea9c717542eb94d91f86536c63754e1a752002c27854df8bae176423881e295cf186c1998ae6a82f34445088cc09f3334a43c98d2494b7296c632c51318f5296e342842f0f921f442be87ab0bae17542ec86170a2613ec63f8c5118de1e4c31a86e318ca296c5f04c6598de1a14254855b18ca284462a867f1f312f7621f8bdc990f1b8c3728c87193149be30b861b1af933ae2eb85d519d63f0c6b451ef868a47ba903c87328c547be145886f10da2474497870b0bee3ff2643c9ab190d469e31286f3234e0c7285fc651144d292e3078a4a998f2ffc6488cdc962b2b1c0178b149877354442b8c2798fa32425d7cc2718992dde01692068d0b174c61d8b3929be30ec2ea89e50d0a30eca2b8cc7217e1bae3758baf13ee0e545bb50bf8afa1f443e49416998f15f46634fd7830e5122663c7d10f9249ba601c04f18911a1634294de976304c45d4c0331806025a52ccba90b022ec24f2cadb0b022b4a450c015012d1a1652c81ad187615f412a8247049e17542ec817d217e07341148fd70066152c43b813101d2445404f8c6b1a76331c697868513ca0c8c1fb81651142211c34191ef0916160421f8bbe93cb538419e8341192a27946af54e18bae17645c18b81087e2deaa6fca59187628c2a6ec54b0ce9296661d85d51f9929565ea8a590b0229525eac5830b1e2f525c5cb851715536e6b683491931536666d8c7f189a0ccc62c4cdb99b633bc1988ca6a9af07e467f54d5801e300aa69c60d0c22329aa68c9ab19b930ee61d8d57096234ea61dc5d50bb23f5c6ab84bd187552762df871d20ad04861328120a45315a491450018afe40021e1c3c3258e0dfc3e1949c8e271c8c3898606a99f086404e54cd8dca184c3ca867f0e16251476a8fed174550de0a59436a997)) (q (ReplayFast.packedGroup 6 0xe0402b89a91aa2183c34284a9085a22fc42889f303ee07e44fe83a519b24e2461649fd8fae09541c08353234d27ce0b18165027204fc0a083230de23dcc672443780ae35443078685095210b445f88510842051422f84370e5e26a446489f30c4a13f44fe905316e20c8c85949fd8a963fa24f9c45f00ae354430781450d0a15f48c389ab1293252443b89af916e248445a8f870b9219643aa8cef1a6e25a61b692fe9293015c6a88c2117fe1d54a1448c980ae26a439786850afa215c62491870a963154455c2550fae015c397857d0d0a215c8c389ab06fe1f6e8368cb4886f117c02b8d510c1e1a14254842d0dba056421b87d1828a2fe402b8d510c1e1a14254842d116e248445f8851116a3e1c2e486590eaa21dc6538c8d09fa4bfc1c494f28dbb117c45b892100ae354430785c918d619643aa8515194d10de45d891d00ae354442b8ca70eaa321ca76414580ae1a140a289a9086e10bc3e88c8b004a1b723e8c0570d0a10dc217845f028a31ac01186dd0fa2013c8cb8bd88fa3310442b8051232e34a236ec0571aa210dc22f85c90d0a12a461d8951284a464c45f87550db910de02b814518d6174c18685d70aae060c28989a90a2a35442e48685095210dc3e88755067e509464547d180ae051463585130a2a354434284a91a52119c4a88025232622fc36ecc2f106648ba21bc0571aa22c2c3aa8d29194e119c40a430d80ae1f243eb82598a2a1d9a0a2c0570f921f5c0ac814504b210dc18684fd0ecd10de342842f08be05640a282591356008403780571aa212a41b8882f10661d7c45f8cc7074b04fc194816686e300840408c5318050c360ac837084b3091c12a806f039a015c34284a9019a30ec2888d1c828b091c12a806f02b2073402b8d510b921a14254857d0ba6093c3eb85d509ce03340a283710ea24dbc39294250a220e944d7822704520cf49c48c8a828b015c6a88159048e095403781cd09ce033442b804f0042117c040882b02822024342842f04b2156c1868a11095247fc61d8c8b1982028c0a28c3286e3091c12a806f039a174c2eb8556861b015c34284a918761444688425984aa091c0ac81cd0baa27020a2c6250afa174c123824f0baa00f49c4822911560a6a066c0570d0a15f43e485d30bae1f5c3b391870aad015e06680570a260c340a284371831051612c80570a22144c066830d0b3605141b886dd0df306e463546dd84b21b8c2e9868500ae10bc2eb824704aa144c06681cd0aae1d446048a1114662ff46338bec8b37318463f4437837231ea186c0570a221f243e8857d0f560c340a2c1450f26355a186c0570d0a15f41278513048e174c12a80cd039a17541d28227098a0964a758a0c84b3091c12a80570a2603340e684fb0a221a1421794df0afa1f443e485d70bb234c46378c13037209643d58a05140e10fc4fe425980ae13ec2888d6d0f2635a2066c05709f610dc0668f8d1931033621b80cd04b20dc4186443780ae13ec289851129be10dc69b8c631a620d0401680cd1ab510de3428057085e10dc21a86f90fb61b74066859b04b11b7601682870fae09541c0805709f6144434284a929b635b465b8d690c361e4c14791ef10d221c4437886d19fe3e1c427891d125e4bfc385870d15ce4fb436e838f19ca332446483ad02720c823edc68500ae10bc21b84350df2144452d46f980be417c2a680988b370dc402b85110f921f442be87ab0d0a10bc254859b1a8233b419e8a330cfe430c625459b8282174c2ec86e3069233ec4b381e9128a339c46f84f109de160c5ee437180ae14443e487d10afa1eac2898685085e537c2eb85d50bb2156c5ed8bc717c210fc69b8c6306821b8c65688e712cd0c3602b85110f921f442be87ab019a3e3402b85130d0a10bca6f857d048e093c6468c8f1466089c5d786f919cd096606680570a2614443428d7d18f61b8c1a08f8d1946186c67d871703ee251462388df098a32b469f40cd84b21e4c0668f8d1945096606680570a223162066c0570a22096493780cc84b3015c2898685098a0514371879318f634fc01689691959051602b85111abd033602b85130a2203340d6814518fe0cf40b541458f2640646328056818f1a0c46f80c6819b174c3428057085e175c2ab87510afa093c2898247044e0a1c28884370fb6096412a87d7103e487c98c8c3d02360e040a2830d06460d941b4832107420f941d682ed019a0dc433c939d05f103364a28ce3108e20d402b85130a221a142548c7f019a312a1b8c0570a22537c76a8371189633548e18d7c86e31b8c3c988631a6a18d465d430d80ae144c28885d30baa290c18e94d8828b1a142be85d50bb218149af40578ba6175c02b851509fe0c3468e8d290dc6300423e81c9006a155c3a883712146322c30d833f0e1225147f68145195e166c3cb8cf3043a27ca2cdc0571802072401a8371061a13fc68e85151a52428c645833f0dc6174c2eb847d0aae1d4430d8709128a3fb40a28caf03d22524497894d12021a14254859b0ab634445088cc127da34921b8c5d300ae30040e485d708fa155c3a88515061a34a427f8d1d0dc60c8c1b88c8b0c361c244a289491fda24bc0a2834d282d051612a87d706fe33748478c710289300602b8515061a34a427f8d1d0dc6174c2ea8c05180230d4191818706e2322c011861b18a2) (ReplayFast.packedGroup 6 0x4dc12d82e1007240445cc801b0132053c2379191279e129a066c63b23e5015e02b84250b92316c6a84057828a17642eb82470b92117c3738425019a015c6a685d30baa34bc6358143005e357c30c84f91a8e1b8c0a087c90aae1d443848945129a237c45e921f24ca13c421684410952218c25084851a751f260a28c6b00ae353427c8d470282050c6af86e3084a186401785c908be03342ea85d9035a153480c8b1502ce325425488470c46237c9cc867309e2127c31592991a751cbe3798a3c8b9310942e4824708fa354430780571a9a143c635802f0a1a13e42158d5f1a8e22ec37186f9923a4eaa2e4c4250842091c02b8d4d0ba6175c37c85570392143427c81ad0b911be60a1875100ae353428784f918d610940668d5f26461b8c6a346f19f2600a48e046cd8c0617fc338468590d62484927459b8bfe19ba21fc4c91b7d109e0118a46848f050c3eb87c90d0a1d9ca6f85490ea2166c02b8d4d0a1e142c5f984f9084e03342eb85d9137e26f44dc8247087e318c6988d0f0c324732342c14300ae353428584f90a1e166c2e984270bae155c22f85c9819a31ac6af8d47267234622cdc0571a9a143c37c8c0e886f0d2c40d442780ae35342879046884b015c6a6850b1a310e960a093e286e31b8c41d430d8976468a14dc023009e020212ac01905a1091e6108d2908c634da066c0cd048e0c8c40d424f801e0ad2123c0cd0646354439789a90682091c42b8c49053234a42308cd3117e20cc7bb859b06e23082123c0cd13520d046a8832302860a646948f77184231f44a840cd80ae35340a1850f0199051602b850f1a99050e02b850d1a9903360668ca706823132066c33d067e31fa02bc0cd0a2a033418680570e5e050c0d68d510d0a12a42e985d729a6144c27f855708be091c0a28c8b1932329c37193ea828b091c0a181ad0ba6033418685d70aae117c27f851300ae1cbc6a894d30b921a142548b611a5234743aa86e3028a1962123c143035a174c066830d0bae155c22f851300ae1cbc6a894d30b921a1425483950cb2249c45e842519160cfc694414580ae03343978d5129a61a142548927124a22f448e8425198634a2066c143035a05140668c6b09f6091c6948341049d091e0a181ad0ba6015c3eb87c9028a1d9c2eb855708be091c06689ab18d606e46a886850952183c525802f12922322127c143035a174c02b87d70f9205143b385d70aae117c06684fb048e26ac63581b91aa234a46028cdd0c1a1d5445586e527d1091e0a181ad028a03344d584e700ae1f5c3e487671aa21a1425494e306ca534c5858755194e13ec5b08d28828b050c63581b90a22091c1c3838f028a093c43b8d1900ae354434284a90c1e292c5b088b724463232127c0571aa21a142548c0517f2183c5b041458286091c1c7805710ae0db41c385110fae095414e83811aa231ac0dc86850952175c2ec8145180a2ffc52583530de60c7445b8b0b002e24842a491b508ae301a0a2c143035a174c2eb824f028a155a127c0370c4a1c9414d42478a22015c6a88857028631ac0dc8247049e322c6028611197e21dc434946d1a1d093e123824f00ae354442b814318d606e434284a90c1e292c5b088b517f23e1c43b92ff1919093e28880571aa231ac0a185c90d0a12a419e83951916292c62d86cc848f14443eb825500ae215c14e838118d6050c2be87c9048e093c67a841f04520e941c88a44874b15f4123824f0a2233d411487d704aa015c42b829d0702050c0d685d30bae17540a285570e4a1c745218b6e828b1f24123851119ea107c3eb825500ae215c14e8381028606b4a56414382862de43eb825500ae050c42b829d070235441d28611197e0cf48dc88710272213c3788c9d29ae1bcc213414380ae35441d286110d0a12a42be84370286056419e90290a3e2d84a684143874a051402b8c6b02861f44191833f066e0c9c6108c4b19de34340e494368fa3015c6a883a5086e1f5c3e487670c221a1425485d30baa2d8469487551616060c0c389ad1416160c50746dd869a50da21bc0570a2631ac6a883a50c220cf4a549029237221bc0a0891d1abe1d54386879319d50e960a280570d0a09543e485d30bae091c3eb83a5192a1cbc21b8c05039a10bc2888a12886f015c64a89a9074a09543eb843710ae0a741c086dd03ee009c4f988471f0e14443e8847300ae215c01b8d0f25fe0db48128cdc8fa3015c21b8857074a32544d486dd03ee14443eb8255053a0e0401389f3108e3e1c61189fd1a1e25a466e46dd886e144421b8c950c4a0e947db8c32886f015c64a89a90e5e0e946a8857d04aa1f5c805851f1a5226ac1a0837f19ba1b949d589451fda41241b687da874b051402b8d510d0a12a430783a5005e26a45fc8b79086e308c6468461084a41e4428443780ae26a46a8860f0d0a12a422f86dd08490e9602b8d510c1e051434284a9085a22ec48e8437074a2fe46118c8d08c2214442b85150fa1214602b8d510f92174c3eb85d50ece329c3aa8c87178a2f242c08e8a874b015c6a8860f0d0a12a421688bf10a210840a2857d04aa1f5c39789a9135e32d442b851f074a26ac5ff837f20d926be02b89a90e5e35443078685095210b445f8851084215f43e485d30bae1f5c14e8a050ece147c2ab89ab208e308c1d28cdf08c226ba502c7d704aa))) (q (q (ReplayFast.packedGroup 6 0x15e264ec6050641326e60580e90356252264cc68b0909325e8429216992b389470e84611c59323e1d9825a82df090c128816f039914b6034852c991b498c2ab4c8b8a16133a643c2710449320e015805892333c0478584611e0905a648c816898ff49e47714c7d8e7e1d9a63dc1c1038e096a0b9c173231d19263248fce98e314ac23f4c6f901e389a631cc630f9a4c2a635c0b3291e0b2a633c0b101c931962fd82b698c71c7c630c7f50f59316e15b91251ef2096a62cc535088531561258c4d848608a2625c7cd0f861d9a624c21b041e096a623cb6f1c6d24ee059868f204e24ec2534c4182824e5261dc271113517b6a55910f0bd91c6638c83688fa71f4c7874c379e0a37242318f00986b1cfc2ea49a9973226a2619c02117f530be295845680b3183c02c4c2d809e18cc9294c238386072c12d4c21929203a260cd12504b5304e0a5801a981f04cc095825a90bf07443b5885e9813016c93e49e193c2486a0abc24b04a2055a060c49b0181301e7e787aa96ab1de458b49d996162d544ec4c0593ea2bdc57d838d16152676201899d06c92f865f0887098071de42b94be1804e213c41c907496df0cf41a08ea896871e643cb8f62957f29a45378a7314ea4a6c5324a979f3e52ca4fdc6e32359071633e81c491b727ec25347d38692393a1dbc7df063908c686b941b0c7219ca0a1c50b0462005423d8dc5076e04d40988a970eb2050c9cc84cf2406129a0a1c3b7026a08c454b87590f961f4c208840f026211ec6e285350a22133c3d58f8d02862d0c55f88db186d2afe3e987cb0f56104c20a8d0b1a02341c3c98abe96870feca4a83fe91b71f4c3e587ab0822104c20a840f023612a41e488db168607ec55f8a1b943628ba5a1cd73199635bc64d834501461bc254bc24d0c4211ec5a18a970f9a18e43538b6e96871b5c95d4a97849a11ec54b87c30db21a9c33a4a97849a0edc0988231002a37142428a97099e2c5e34584a6952f09342428571099d219691988aa876f11ec118805f0072188458b86730c7225b49cc88650dae1b6404d8017002a37141db92331f1a21442888513039622ac54b83bd12d12a5e54b836523d251042678775094d2a5e74187b3152e060c1b143b7a4661e1423d8b1727325054310867310ca1b5c36c809b0462017c02e805b002a371401c8851076e0bdc17682d113521e048ac935e876f026c13d841f115647a41db84cf0ae21e0a5a0cea71d461e647424b1788f62bd62a6809a957f2d0c5988b4115ea4a6c58b486588f62fe404d477b88221dec24244e78dc632b224cc02717a10cb605286f0846313ec273850b065a08c48518be10c0211ec3bf8039013209e46e28c970931139e285832d0462428c4328c9b09ce2f84300847b0efe00e404c82791b8a1266098812d099e1264a1d8abe90cb142c19680391b8a11ec3bf8be10a2208c431586010262139c851809904f212a4267812d0932129c50480bd157e320c650867f194a1b8c4324abf8386096a24cc1df0aee12643e9935a90cb184c3c9886510c624bc4a2869d0e061b2c55f45f98c2619f42ad86e310ca17e44668e2129c10cb6196823114cd2fb68c7801b09ee03640ef849901810cb628580391b8a11ec3bf8099065a05f4a61432d8a2208c48518be10c7218f431b860308f61dfc01c809912da153433a82f5180a300c5cc8c0708060cb418d841117d9301e0ca83f90f65300e17a80191805301617a817118070c7473f83f9032a100a600c0bd099d2ffe19e83271c912ff675181f71c0d08c6288847b007202641188bf98a9a19d25f9c58f0b0229325f6c63904f204b441d825b1a0a40245f4c1e103ba006a118cdc508f61dfc01c8be10132060ca6186390c7a180c4b68be90a1609e417a82bf0db204b41b283690462096c20887d30f560ffa5f4c25303320afc41d836506d20ec41904be1807211ec04c854d16dd2ebe310847b27aa00e45d7452d8a5a44d25eec0bd09492e6e1c5839717352f6e42b92c497b3463c09b4bcb848643c25e2c413033a096a0bfc2730fb505be0b7817f02252ebe9e7937c87870c441f283c296f341442664b7188d652425b7c62108f619ca5b0c3ad13d52cbe30e926894c3044c1764a5b85ba507a033c06700c6096a52ac24b1faa3bac35f84e2948f009c0fb8a20948b18347c14a43826a096a51ec619210528ce19a90489427081c12d4a11822e3f22507c7450ecd28363b683d52765282e13a81d907ce0892503cb2f16561a6c5984a05869220524fec4a309421a2c2bb49f382a246324dfc6170515015e02b8d8c937b015c89b49af80ae4e0a46ac05711a926b602b8bca9357015c9cb49a980ae5112353c0570d4d25be02b92ce92d3015ca0946c580ae1b124a8c0571acd252602b92da8deb015c37a46ed80ae1bb2464c05727090ae602b82b89157015c84c487780ae4e820dfc057037d215e02b8d7490a3015c6e3483b80ae40520cac05703291f7e02b91128fb7015c8b647d780ae3ed20a9c05702a51f4602b91388f93015c891475980ae4042175c05705d5176602b896e8baf015c81f45d580ae3fd22e9c0570eb1172602b8fb08293015c0a4423980ae08e2242c0570fbd096e02b825a8883015c37a914a884b00cc5f44247a6e20a520a7c0571b1a11620a2ca6114a9050e02b941f0216409c90a868f017e) (ReplayFast.packedGroup 6 0x47f290dc61727d92f562c68bd4a4231bcca644c878df6321a5d7cbaf0285483e0ce92f29787131c5e143bd8df60ef2905c47527ad175e14e85d6a28700948a14d618b9a35828fec67f28c147ce20592c896ef18cc5bb4fbd80223ef2477c8ef023131be2548c6e8b4316842664d739ae613328f7c4cd094e47962d384d2914300444504bb7870e2a7a463c8c70fca2eda8ebcf7906fd47465478ab507262b62622c4770a3d2af6300801505692ac655e8ae3072e270a554c15104b5286e3fe876687b32a3c1ec8ada86cf286c1b34a9995522a641c68ab0943731148f24367943628a207dc0fb06cd4706302868d1a3a1212196c4b5065927de13489f6972f4d8c5cb51719bca3c8c2338f5897430f6453f49cd939a275495a8b26965337940dc8e6294572c345158afa87a70f4c5d04a37946e4a94594516f8076492269dc04106a20a4a158c2b31a760ac2878c36507da0c82643c3b10635236e05e84a090af019c15a43fb8cce181a1ebc8db0c0d0f2e3ca8dea85eb035c06e801a85e7155c27f81f082ff100c0bf83fa82f30bd487883c914da215c1798c8714fe0f5c20983c923a205e453381d907950bce4d882f514da0bcc1c88a6685e70bd453682f314fe215c20990f107920e5c53e8c630e8a2352179c85705ea29b417990f107920f641ed83cf14ce2854535827303b20c44a47917090af43c417a8a6d10ae321c53f83c907ae43c417a8a6d10ae29a41e4916f070a299a8b7c17b26b252e481e4c8784f20f241ec83db079e299c50a8a6b02f610440ec94b922dd0f5e50a83cd14d61ddc1eb91c114cd215e53489b105ea0e2c536417984f206745e28857181e04b40bc8c86a3a306749ac92f2a3831cac5cb516f981e45ba622c3cd188928ae1ed8a2aa36b1ddc5cb51b18eea12128d6c27301c204da51bc3d907ae28da8d3d3690f5945b6a1786daa1e345b487889b1234e151c53c516da2da469e17a9193a13629b28c3c53314e945b62a28a78a29b3c3470d84bb1e011a463e68690a297200436d513983ba4632388c6db0d6e1ae4388513794da0e444d85135978a2ef482d5125a726100a891d2890db543c653e82f521e1444e71384cd14e1443e5e280bd23192fa62088be8a1e30e5c53650dd9fc250fa865c5570e9a4a4a85ccb2720c62d32859ca7914e24cac2c5858d14fe0fdc50a50a38a1a134a6bad1251ae942665918b1307162742847d1650521421653689b1071629a2841c7fd0db61adc35c87138e264a22658d2e12105175e65885d6a107437482e5075897637ca836d0cb1fc207c23a7c6010c0a1d3c2e45053841a303a828c9af1985412636d8f971b3d3bb680d8eec97e711946d44a4f949e2fcc5298583178d411e15a801516a940fe140813697d302645f48c2283bf077c2ba502581ae0374812445da76211727eac58b1fa90ef61de903782a20c822bdc7810af540962098f790036096c0a8838297bb077c5ee4cdda20a418212bc0e104e6095c8828055026e215c66e4cd980aa095c7f38cd8a02b100c1ff9011862243827fac53708ad3fa69849104862f06a470f860725420c5c1fd4fd58b22288a6fec02f1bf93ed601c93c29f6342e42ab4fa78e3a4e323f3c9a7138e26dc3f389c09f3f1fdc36d87cf26653e6628687ac9f07008c7d34f73944e28641c68a1c8f971f2c3ee86da80ef18cc03b87289e0b018423993b496cb1f145b24ec1801e005476082969c93180422e4bcf8a422f3a6e3d4870aad33261a58cc89b8b144423f4d8d9f523d7a60bc34f182d35f61cb8ab69aeb2fa41ff424f852a0a4c2fd824e9ae7129c2b584d29adf02f40ef84a69adb3cf479384611ebd35a62fe8c8b991610ea549c0bb1525359e01094ca9abf13146df4d578f420ffa6a8c6150f264d426a6c4130c0e328c3ef92b29a8f1a342424d43859a0b3c0f0841120ee2a4e611921e95232acc84d8aca95032a4c5438a8125362a426a0cae521362b0a69fcad521362ad2617c057185e096a69dc5fb246934de24f91d1094134d622a84570bf64842698caa715860e345754d2f8a260da2694c34b06fd349600790ce9a3b18e43a74c47855a006a5cbc7f70f590d9e37687df06cd1d0e3a181aa93e3483c5cb89f113ed2e5e5cb920a96df311c5b78d19867e39a2688cd1106560d047244d119cd20ca477e4d0f92921e72686c47d17952d761ff92cb0805277605d91d693b70eb418d86051a3d0ae68268e15057127664ec89db072a2d724edc9db13b9342e12282530399341e05d82d09a030df44a54cff81be036468d4cf58c32187498e8eb899e7187c376872c857318f415c4cef83724d82676c1b91ccd33ae18883fe99bb041c8a646918d224f2a0bbc1770035323e3e68cdc92df323c4b74ce78eaa3ca2672cc2321f1337e0a984f693b70e244ed4ccb8d1a332a66ec6911945326e10c8c9a99b725240764cd980ae117266ace1f0885332e1da82cc99930f1c1ff4495892a388a507c7ff141d331e217847e9987015c22d4cc184e6089a65ec53308b92e6e3d18b9a997718444264cb78f9a0ec41bf4cb587fe45dc1fc4cad98e2096a632c7f510ed2da61498295001e31924f3c9e7071e2da24bdc26912f52e6e3d38484972f2e6c1c78b969953088c04e4ca7a2ce2822652c9af08b1328e3a587490c0d328620a82c907662e6412d457983be)) (q (ReplayFast.packedGroup 6 0x32b4528d2e105ee252c3e38a50995b03ec5b28aab0e960b3c99b84cd18e3409c1d68d0095571d2c20d841d05e20b3c07d8f970e9e29c2508c24125d923be21780b919591d3e36d86b7099a1d3c05e8d728e9f11fc3e58179085e015c63888ef04b51d2e9a080fb16ca200c20f8241070246521bec175040e015c00d42cf81f60b3c3e287c710060bdc23f89cd1296498c3a5837d07020bb4188874e8f6b13d46dd474fa04e06947248d1e86f713fc27e8369045d0b3e07d8533059e0be41bd820d043210be36d847f00ae50ba1bdc0fb0a660b3c0bc938325c10b3e0bc80eb020245b4663424788521ed402c40fb8cce03ec14a8d3706963ee423886d70a6610bc12390b5059e0dea217c5330cce03ec14a8d3706960c8c23886d702f21b2c21782cf1f920dee4a5837b05ed10be333829506463ee423881790d9610bc3a78a1119920bda3a7cfb9085e199c14a8323057e004436b81790d962aac664874e9a6f1b64238866701f60a5419193e51f720be433086d70a664bac81682cf1a6e4994957c95914e149962e386e123a534de9c192fd05ee4cdc2d58a111a6e389a167c2bf00223ee436c92651c4e4cdc17882cea05b0c8c26984cd255e14341b187df205a0c448e9c1790d962f328dfcec5294903ee9a080fb02f21b2c95d832307e23f261f98cc987ca2f3207dc2f105f211c433386610db21b5c975841f19fa090c7e48cc901f64aec24d8b5592b2134c538449b8a1e14341b440fb847e05e436580c301d646fc95d832306d203ec28686070996126c5aa83c5179946fe12182410a1e1c1c2ec4cc98a66507c6648e2721b229c2664c2f90db21b5c61891c1237e4aea3a7d0b5263a3322167d1d3059e0f0c3a7437ba37a0dea975d36725d543c68788368a06b40d432b54878e2a1c9c30351a5a8de0e124dac617234a0a424d9c9b513652a5e03590ec9517185c54b828c870b0e145455377a6ee078aa36c79517a145968b2828c88bb106415781a908ba3de2a09c0172825518653d8a7f0d3629c244bc39f112e0a3aa22d1d307ca44ba3c1c68d0f0551062eb8856a87f4554428543b85ee042c81f4643a736190aa1bc80121a1502e13d8803083d464e8c98a78a7631aec0bc93b122894c5615682f68f7329e45348a75130629bc3dc8a72a50f19fc9f8506794fa29a41c48a66a05b181c68e8686998718ec66140c1803603043034fdd8d8e208408b9314979b29e44c18bc9942a29fc8718a6a9783509c53c89b113064a1c53e8a65243a03dc8334acd89c6045486741778166347c0bb8b6a953b08740754643a4c611546d186430701263e363898e93732a744dc4a9f871e2a7a528c74b05d926865e08bcd179226848b18a50931f045c176497592ea263c1cb8988953b2a741c78acc957b040431d902d0ce64ec430f914506d11d2e93182511fba1d2c1c042cd85ba502c17b83c3059a2af416551bf85ee0f0c8df5429899602d458b54178e0e4512a05c2dd2815504e00a81e700cd4fd6651837ca0830a8c16e9040a7d70bdc180810b05d94fa6959902aa7af4d6c17d4cc999920bdc12582eca7972aa419053c383ce015a93dc3b903cd1c3605980ec8e0f02d42654177807605da2f8c70d0be21c1a424c84902c942463118d8e9a47052c93d4aa585e23f8211cc12b047110be2179126938b348c07c9090936b2a6c4e2838913692a6e1ca8aa4870b2a6c1c253ab81664b4617092d0a74334aca515397834221529cad0cf002e501217cc40f05f14276358909ca70b1ffc9c246718c7619c29c9ca67271b26c41c38a68a70b1ff41805383900633f29afcaa9063d44de89b8a66a6b709fc3ff841ea6b334ac26e4cdf8b8e337c28f4beb9ae61d6220acf011da63c345f58e1a85f3105417bc2f905ed4d468138a169deb3bd477884611df12aae55591eea63b134c2668569162d3cae7958df31d5d4be698e845a9de70d1497c47d38fa63a12556c6db1f2e4b721e7c3cf1559192668486489d1f3bcc7474b7796ee399a99cce9d096a3a9a999c61b1edd4cae0c393f49e5b143c1b44ef39e5a0ccc77952e1a5c20c0217cc17905f14c8e2d984d2a64337fc148531da01226ba987ca89142d48f69a9923c9c93285c72452e1a1a20bda2afc1d10abd48d61249234a5b7285c83852cf8f422142647c219041a096a543c7d5191d26ce5858a87071e26ca364c31f0d922542554c14d15514b2e26584e32875280e50189ba870b26d41c289b6a2231844888828c95b31a1c24f4a9596162a545464ad7958a2b5c3288ad8a5931a1c2524aa5870e2a9295dca7d240348044d852b59d1a4fec70351b18fea1d9a64cc7fb23611a1e3438c98a54b2c5c6cf8876a5334d3c9e752979a564f3a4f0c67f13c13ed67da8bae95832b041cb92b495834a5c5605265a4ca507a6ffc0311bfd31f63fa8c7ca4fb3c2471581f51cc549e68b38c6ea4df4b74a10848496f31d147f54aab8c0217f43028b78941b2b3c5558acb141a287a934c6010bfa19c261ed21f187a43b2932d167101d33ae1b48ceb06c937f60158dfc9bff00a40168dfe8b431684269459b8c06166a068c61101a142fe358930e944b42fc5124aaf955e288c1ea8ae4a4a734ac2715249a012175a91ac24104491dee3fe877a848f200c1235233867e3142612c335184948be2c194b6a4470cbca6651fd8976) (q (ReplayFast.packedGroup 6 0x10be3458fc687b7084c61043bb94321a8212aca9b139505de34683bb04aa25a207dc1770a9a03ea129c6d70ef505ee3fb91a682ef03ec129817d01f6094c1388e1502f6301407d825302ee1c1c81e845f1a16066c4018a2682f703ec129817b0f960f6c8228547085d0f6e2be80fb04a61f2c3838d0b207a066c0bb89a10a1a0f6ca5f83c9137250d4a008755217126e612980fb04e21f2c0bd8e152685268622f8801144d0f6e129822301f61c1c138904d207a066c0bb8c8d007a4ae405a8d0b08be0f6c6b847cb87e2502a217c3c92165094e217825301f6502c3e5880f9f12419a370c6e1101e15ee0f2857a8f97416c86b87491a46508a3a7c04f0c6640d2217c42f04a514f650e80cb131110be17b87f702ee43421edd04d17964f4c61743d7a5f2005400b93c284a705dc07d870704a614f4400842e84a70f5c129874f142a29fc2c883da84a70f5c0bc82f114e2260c50a8a7f14f2094c532474f967e28c459c8fbb16451c1e4dc8a6e87b7285453f8a6d14f20f6c83143d787ae05dc07d8b6521ae1d3c9a287cb0e0d1d3e07d817716ca435c1eb874f13724d2a3a7c27b10060bc47cb874f14dd1c1e22f880315550f5e1eb8179228a03ac4d0870695930d5c20143d787ae03ec0bb8b65143f435c9a243d781f626840bb904d1a16200c0bc80eb26d22d942658f970db602d482486870d724f1c2bb83d709fa18a24d0c0fb134205dc3e5803b02f2319c8a280af18f526860bc8ca1231603ec5e584c727a6152c4d0817902ee040407d8b6521ae32e49a549a181f605dc6858179194204042638bcb27a6152c1e480c31006289c2a385bf0b4e268450f8acb199e2b2265ccff51ae1328607d817716ca435ca05934497331fac6e587578fd61d5a3dcc7b906820cac72347b99ca20ca4777427da59e25f2129c0f722c1091613e8e1482f709c46a3417781f6151c07d87b9048a05dc5cc817b1942143c0cfc95923a105ee07d818301f61ee41228e15268905de5cc817901d603ec0be817701f609143dc8ca082ef05e407d86d70db209147dc8b9901d61ee4979920f02f6094c0cd819f02ee343a646c49b045105de8e08d1f02ee143487e4b99848a03ec6a380fb048a1ee45cc8ca1197205e46464ca19c2a30125ccc0fb1372091436b8d370f722e6468784cd1942134a5ccc0fb1372091436b8d370f722e62646d145016a323269bcfb90c460afc1ae867300224e645e5863b09c647ba650d215283e1a3c81382df093627746508c7b008d2e665cc8d0f85ee05be0b782ec973305e408086d90dae475482781cd1c2a067c8e081771aae2e62317c62f10d9091612287b9288d091636b82430f720bdc17680fb038e26e49cc8271048a1b6468783c91a6e355c7e48623057e19cc008943e9f932dac81384cd1c1b389c69f4d5792fa21441da8d569a6f3ee468f94a71a6e2daa687c24305ee0bb40e39399048a2e646878623057e08c433980110c7621442719279263a4d0a687c36906be187c4be82310c76214493c83bb20f64d0a5cccfb91a3e0da41af83bb1a6d1ee607d8179081e09eca0587b91c2a0674687850f16a91ee683389b901f609ec20786d702f214dc0c1904d1796330c27187b881c7038c06d8b989a8f05f47ce81cc957b070454fc949228926e62a580fa9193052c4a847118eaa18346b345a1953e26ea217c45f26d23e5c3e588c91ae103ee55e80fb0e22383421785a108be20043e58a27002a2ab4477ce2714e1168622f8801099a3e5c5b287cb144e1a1c00a85a0885f1c4407d880102f22d94970828311de0e04124842f14dd23be07d88010e2205e497082830f96351c7068a7111de26e2724c0b51559383607d8d471c1910be40085390f9610ba638c79318e1351e07d8711286e1b5417b47118e222af62a280fa8e2303ec3888abd115e150c298817901d64e6436b82f905ee4cdc71389591a423fc42f48cc324f12af638889cd01f64c8c7dc80fb0e2220042d99323099616ec0bc86d70a864e642d985eb048a090c08082f71a8e2af2706c179115e03aa6a3c2ed294e05dc69bc85112f92af67dc80b50a86451417b8abd06d20bb48b384fd12752f367068f748e2303ec8038801050617ac0bc85430daa462c53894271f8103ee07d8bcd0ffa448c07d8bcd0ffa1c42680c50d04592e865338ba114d9326e07580e9002a326a3c1c3bb0f052bce7c08af3024d331e3fe877b12a1114e3f29030834f069c2294bcd81f61d7436b87fd05f212145e682f7198e51bc42a87df04920904128939d0d1a1f22663d085179b03ec33281790cbe1b5c3fe875d05f217543bd86cb05e2331c42a8d4d0342501419192771799331e6639392999330946e04cc781f649dc19186d70eba1dec17c86650cbe17548e94cad8cfe26d2646c50f0995272e4e589d507122722638d1bf20392f0610f896488a704542294ad9a3aa351c68f40fb95b203ec646894a95b303ec0bc82f117812aae51384cd0db63e5c8f280151b3d157633f855c94a302e42524a27a6d235c47cb8ca494333b1421443d987b22ad21e7cab515b645ac1e7474b8b823682167ca27071e286207dc2cf15b203ec0bc8a5108fd0b3e56c8aab0e960b3c07d8b6518e2389a56ccaab0e960b3c07d840f083a106c477c4a916ca25647138f9715b249bc2b588ee95572aac07d817908fe) (ReplayFast.packedGroup 6 0x4cf4045829302f215342a58675012202145f481c30392151c10081ad05f2341460282ef060a143427c8707169d02461e88091025a160e17c8c2287a3024417c8cdd030205c48c78c7a81770d0491640918a8e0f440c1853702f20154048854d01760d64191808b010a080414b85fb0bfa47c42c18bdd1d6e389c46e4583812205e410081ad0952133405e918d027219d45128f251ec22c5473243d180aa3ddc05dc3d1017601547c484f582f20244124854d0646093412582010b06341427a43d180aa267c2008055012205e45fc854d00aa0f4410092af0f52072404881ad02f213e441143d180aa0804893899f080102ee1e880bb00a913d633a81450b8e256456b8f2a8177022c042824d0496092413c82f7133e34146ba8cb50e5623ac27a81510f4e2e6c05d8a6106ea2e4a27ac1830a6e080447584f50a3d160e10084d3099a143405e89f311d50f4602a899f07f10c164ac84d315fe2ce45788b3b14622cf45898b1b166e1ac43f7873507a20c121d7c56b11b50c0e58c83d1145d096e0bc867483c3110c176898f25c907761fc83b303ba07841d78c472211080612d830301ae03740be827902620802181c27904b60734045808502fa142ca6041cd82fa07342858da084b70c0c0988303025a024412d8045153214440c1832302f219c428585470a9a13ec4bf81ad166a160c537929d1ddd2a66181812d04b60c0c048804502f219c4288850b0a8e1534289897f16de2a5451f8f5884b70c0c21a825b01160a5a549c313152525fe0e192031a09096e27d85130606070c2a6850b011602142888279025a0be412d897f06ca2aa4600801a92ff05e40488671012206b40bc882396de2d3a1d3d307246d0c0e181803f104614440d681790a96153428984fb0cea289459a430384f244140e6c51303990aee15d830302f20f241d68c9d05de4cec7b9897f074e2a6264ec3ad193a4a42647c2f904b52ffe17c8c8e97a71844306860b1d712ece96281de968b0be466d477d968a407459c40bb817649ea2b9d191204e0b443be8572969f2a5459acf611ea63a9480c8e64966704dc08582f695032a045464a2594fa4a745374957851e4c7c999459d83ee167246ecb35167a2cac59d88dd166519c6310867089eb478c27a458394de4a742c18a2489eb3f0c13c84f512ae4632338c671175d2cc68bd8b4e965b3c2473183431d45267e0f0913888232cac5968585166109ae135841104ca267a5c8ca7f0b1e29e25c2d049142927e69b39368882309ac20889f88b0329dc53c858114fd1b863708cde969b505c0754b47967e28c44cb8b1b21c62ce257ccb85146115be2b784a094bf3c247ae8f5b1dee488c7704a5981d6086c6104583969a160c5a3497b94b2162c52f441184da25ea1dbc411076d28fe51f8b0683a72c0457f8aed160a074c57c43db81d600ec1ed4b8b9de23a3479290291ca52e165898b37167a47cc59a4a6397fe525a52bcdab1bea0ccc6e149cb94ae272a39fce631eb23a8c8148ef68d8b1c3c39f86c494bf29642bf8bb294af2e2c5c2857f172128a67ea90b5145105165e9814514ae298c2c28a5ea16b1634572415785da055c530444f889e494a05cc0b924a542ce23f90259fc203ea040c831001202026e5c89907390ae686a82b897b72f6ca6a45f9896217e264cd11f0e0d2f568fb8dca97a72f545e948a7881e3262344c3e9114d0ba634482e89aa309cc812485b84be216a368c5cd0da11a463ea8690952709e488742b99a160ae242fc58910bd02de05b8a928d5b12dc6a846ab8d561ab44314b4f969e4d745a2507ba5a23f2281ec6c708a3114424a49d7961a40f44eb5077923a17c2651c31519460e045b691bc88a3114472350719e463c0c75142cf859e269a824c3dd14fd41167808f031d0940f61ca8b52a06b4b442424175830a05d400d4189990a06226a3cd4724f940b612492ec8df7052c37d4a118492284237dd1a10df60c62550cf890601270e5718aa1071e270a80ec58714693fd60658a709f9305dc2424fbba61e263a57dca2d15f50ba617490769e630b9c17e4a458eaa29123a4c6030e924aca779d44306760cfc7424eef9d463d7471594731ea1339e6738f2497af2aa418c4bd397a62f5a520c4651e7128fe51f857f0b1a290274ace2309be1b0c22d46fd8dfa055474a477f80be1dfa75bc24b17ba137a320ca171fc2190274acca11a56388a513ca250b22289a748ce91004e00b47034e919c6e00a47004d479a8e5222728cac724e12aae5558eb71d2a18347484e479942138a208c4110631125600d8ca10929372e577919c9473015c51c4d57804601f25f1ce531cca119c6ca437d84260df25ebcbd70b0e2f8a6a3c1f903f63802626c4e314aa3132424c849010134de96d847e8c83137c26e81150c81348e29390709a1f26e48044ccf9ca630fc71b4cb98d62245a650c111297932367b08f2908ce37aa615c707185639fa5c9caa912d11ebe3e287ae930f261c4c04217842e082c12d48c58dc62312591cf4908ce3772565c6331ad51bee37d916a87073de41c14aab9d6e186c3088f309537492415a4a398a9e14ec22b4a27a2f22ba250cca391b75272e5c28b929373076c2ba4721881a1c824c3c99107aa261a4d0c0cb02451f4e0158e068f97459c20c898e8e0f1f4c7798ea9068e38da346c17d2079)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c55e4097812e020c04c4a43810a304243ed3c1175d20de0968a4281a7028c43e8837125e470c06983d527d92a66305865721ee3dd254ac67f0cfa3b7a455c03323d2228409788aa95270d0c5ab4a919b2a36146f588b31bd109ae092945b04d52a366268fc694bf1f14a2f4a5782f2417c529c09b01f51bde37b939b01f5293e03d898a8c7f18fc5bd4a4d8c2e4592524c013002e302ca604a018eee476a4d1c9a300f62802294c52920a128de5b682fc946b312c3d54a318c8607c2517c02923ea3fe24e4d1c722324fb232dcb0b13922c2457e8aed0cb6264a0f3c3e503cd14b612581d90a5928ae01b93748e8721dc3a149f78fee21dc3d087828fbb243411b90b08f0731949b18a0e82d31b9409f81688cb703dc358865a89b3151451a447581f23e0426c883e874b2c1c2bf8b04853f1e0c57087e915c502160428475241605e429a8674810b05e423e92690106487c04281311f6a1f745158e27094619d43ae876505f22564a10848526a6105c8b3934f263204d469087d11f1a4ad43b19401067e37544fb8a2d074e1d44990886910de22646ff946114ca0e6c7aa8e2f1dca3b3c733829f074928b68aa90349457021453849f782f211f493480850106487c7da813113ee0bdc8b38a2a87232ad44dd8391151d1f760bc847d0cea1d943ae87630106487c042812d145a138c97487dd1a1216a49644a2d8262021423e8083243e05e47da92691457128c4774a2796de2bfa042c17908fa49a4041921f010a3ed409891ee941b198c63049ffa34a27324fbc17908fa4d6c33a49f3a8ae0bda042c47d010909be6ff8dfc810b04b4271808302623ed426985c102f219d42a2857d0d52192c042426784de2eac13389fe84df09bc4fb499f9f0e531a4bfcf271e3212c4791496d896e5152475c0f109c5236e7bf8122866b12dc6f9430f866a0c3a445c2dd059a44ba38cc52b0e31212e0098017012d208e52987af149100766f6801d1b0d134681384d0901b14ac2ab4239810608e22b2ca5f1cfe272a03fc07f206615923c1c7eb0f05010e021843a8f5f16442c28a4c8f4f370477c84671de11e0e3f78b508c7f2d9c5c08b8325362d6a21dc62108750896070827300aa0892196ce2d1d4a0cb47af40ef8c7e03ba39fcdeb1ec2119479f471980d206aa37bc5311a6917e631885f88dc30144a0646a58b1a1df2181ca2d06062bea338c7df0f06121232cc051101919263d590570c9115c631982aa8ad345f432c452d9a0e0bb227ac61721824d52248c9af08b5104e95e8e8c87fb0db44454181817a0604a38432d865a3d221ebd3510f950f467ac8de51e723ea475143b9a5060da21d3ccf51e650c161fe8890857701ac00d42799e7a37a46c68ea684033c047858dc9184e3afa0eecaf9167107563b18674830315c4252408594f228544258a7a8107021417c812d0106075461140858106021406b80dd02fa346a042c08302fa3372041c0850262020a0b8c7c50f9a3e6488d40838a9a05e4a6e808304f20aec0b88181231e2f140ce8085082625248ae81830402152c0ee830500d64cc2182d05b21ae1f1437b9135083d07762a581810306067417b82ad03ba506c9bd8183264a143c28a80910f5e435a15dc08304f23852041c0850262020a0cdc3b917ad06662318e568213184c3528ec5158d024651b8a2a8107020c042820104f205e429b854b0a8e1534048818319fe2f2c685904d172a4b1433a8109007a135c14b92b906c617ec2ff80b324ce0c8498d86e082134b145ca849b0e320d7c1b4832106f61cac8c89391028a3a546178d71140e3d6a048c085202615342a58083040205e433a8a6f24da4c9419b8a66810702140988091081e04240b88181030602141008279035a05e42a585470a9a0704287851519b625242548c790cea0664555840f0236107460792d5074e079c1f48a4f01062a320ccc179095219d49368c8d067e2a546f98f24812304240c1809082130214098854d0a964184042820102f2042401e8675052e17ec91893308213152c2a382790a6e042415d854d02f219d4826840f14de0fcc1f29061033606645e58201035a10746b886751b4648c482883d71d2a180c24892290ad20c8437f8a0d14e21cfc5c58a27096e3d7a15dc54d0a9614dc0848085040205e433a9061033641345e58279083a33fc998840f0a5a368c91890511d2a18fc05a92c9114e1e042004109810a04c4048808504f205e4830904d0336042401e92b901660aec14b85fb24be4faa15dc7cf22ee2d72084c54d0a9641840cc80910a8e2f2c29b83c9010a08040d681790cea0bdc67f8a9102123dcc99d934311d61634286873e821305e433a8d7105760782048c54d1809022e01292428107295c0418e8e810b02141288107021245740969060810b4cf404881c307a2104c6828305253e152c29b81790a9a19d4045808517d207242a3820104f213d462f8363152613347138cdf15ae526c8d58f0a89eb4cf404883d104f22f14182854709364d9427a43d1860a152c99e808b012202145f481c905f2308c1e88719206e0d7a1e8cc5f0f220d8c2ff9036860b152c29b933d060a50f4209808b052602440428be903921534100827902f20f4420f82ef0f8a25b487090d30c064d7a1e8c2f722ce0f44383850d09a6256446e43d18cea2a5457d8f0a860b) (ReplayFast.packedGroup 6 0x18cc2338568993b24bc5854c9982f203ec335809a82c304fc0b04c918c3a00c41468871117a25520f1c52703c531f60dc8b4c8883092c0ed8440889748242254c718c7a4fa223dcfe125310256042847b012923660dc88d898cb1ff48684163a0de058a630c1b5035e3fba62ac4b51f1d012e02580a7101131362339430988f131c791430582820c12617d16705ed30ae70e81f51e011c2e7a68f63096a38c2084c70b0bee0422613c087012501fe232805100fd308e3cb8e70833306646ca470b8c261c2c83c89549823409ca0f93db194d30063ca86130cfe4fb44958ed51fda1b945d1446f80c211bc04b4bf3810e025a5f6c01123dd2fae3ac93b497d300f4076447f9fc2433c23f4bdd8bb238dc0108da8978b05e408d898f14f2299485f8a7a976b206c66891b092831d442f847b19f9e1ec2369c0a30c2a19fc0f781eb003e3b1c1dd8fdf22861f8c45a811d1daa376c35886d3128208f409d804d27c52ebe264918a975738b425e850b1eb1239630b88e493df0d3c4f74b9381663e8a040c02d119646e4040887097170dac6e54b83867a46e25a6d1b900123e0a59dcf4909623d647a484ad0a163c92474c891075223a2590c08302f245ca58bc0831f61071630b81c4849b092c126409985f20262585c61528cd2c0e3078bb482ef1f0c0bb47d785f21f5a580c063282109be210826e8adf02f42b74af7810a026a40fc085103d2a7e01d80e51427084c17c8a1283130be40c44a9b84964b2a50cc4211ca1091e3058246940f4e54815427d8f4a09f21ddc61507751b463f286d093d312dc63849a38c764dda0bbc7cf02ed263e4d88083130523661a0905491a308d4982487d942a3fd44c140b9894a02e424f48459d4a2fcc74b47d1a9420bda3bec391266e520c84c46c58fea1b1463e46fb8a1624fa352c3371e05079e1f881e6881f09fc207808701061e449da921f201617f45f5466d84e2530232dc127108a501a2ecc023005a3652135c26d213e09aa2d9c5c118a915968058364839b09c40e6452f809e185464884670c6622d48a094251f0e0e3c39444f58c462972279c55b09623e520e2c4b5014a4d540e2867d096a28bc2c484f488a323444398c8087b7021443e43bf80664ee21c1c3271df90df67058eae84ab467407d42018b66155a0f0ca150efa1a947e641a78886263c8cd81e0822b144c2878b4d0a2a08749b582f90426081c1ed80db02ea019c287821d223a1f4428980fb0aca0be4109820707b6036c0ba806700760df4287821d223a1f44254817d030e145428984ff12ee030c26581a708be152423f811512760804530825527f2129a12ad191143215dc3e683831932095482242018f9e36ec6cf411585f2084c10380db02ea019c10e803b08a240f408a92ad12dd069e1ed85130a1e132c17c8213040e036c0ba806700760df410e911d0fa212a40be81870a2a13fc4bb81a7040204542ec81a528120e12100c5350402464450c84f30aee30ac3e6838311b108066cf8b170d4e35c4a048b210401069e1ed85130a1e132c2b282f90426081c06d817500ce00ec1be821d223a1f440be81870a2a13fc4bb855705e6069c7bd893b0bb214bc1df87410e8e30ac32d456585f2084c10383db01b600ec1be850f043a44743e8851309fe15142a1893f217644ec3e187c71b76391c2b2866d1b6915960c38d7126f50f6e01d80e902fa27a487c80b50a1e13fca6a81df05f20f6c88a8187043a1454289897726d6268c89d85650df60dcc07d49a38a2a08749b5803b01d202d428784ff29aa077c88a82f907b6061c4bb89a30a6206a437d8564934708744f4850f02fa061c54d89a30a8a27324d1c515043a4dac01d80e902fa27a487c80b50a1e13fca6a81df030e144c4bb8ef313963d6c6f28f2312da473c4d18a069537502449f855693d305f40c385150a9208744bb8ef31675279e86780fa93b3200c1788a9a822b0be41218251015e04540ba8a9e92ef25dc8a2850f0a2602d426580ea93af1e4407d4977830e404a4a1c5fb056909563d989d712ee27a44ec82551616279c693879912852bae6c793f927e92a9e4e38aa7071e2baa4f2c58b12c125be3f88cfd27061f1c53082fa8fe30c0417b86bd05d90f863f187f107c1236657e8b0113262bdc58488d916050f4e3c283d28aff15fc572858515a915fe2bf89e489bf3e3c05291c8877f076437d83be85d3137417484de84a71d74129424d849209344b74b6d9fd20dfa589c34d16251bd617c86f496cf054c5f64b5b9a8e28525a8d16723dd2d3e1a58f76967748045854b37830e0d921dac745281e0ed41d68fd8810f1524043808d810626c2043cb35010e2cdc535808307864652043cb3b01064aec50a8b35026204d4043808d07e24caa59dc17914fa2cd459b93270a860a7c177853314fe10243b68a7b14ca29d453c86b11d792cde04192ba966b020c2a493408e931ea48d84315862a1d2258dd40b05f5283638f8a0d18c52c6638f8b969627052c0418bd9042a32ba164c01900220b245304b07958e0d0483b88ba960b402c07d4afb867a33ba57cc61f248d2bc60fa8a1495db19d482f80fa95c70d0458a4ae18c36008c9204abd80420d246ad4ab580a2118c9d3468580be1ce204cc1c7013108e63088fad08ca1a120c4c23903112aae3a291b09553087411c915a8133)) (q (ReplayFast.packedGroup 6 0x187c376860682d307ec222847102d218ec4be416b867a06e40b541fb9a9e07ec0b48c9308c231a4a54886911be4eb4247444d88ce183c0dc833903f2539a0fdc1690c4a3edc0fd4445888a34b2223c0af01623392222c169091e11142888168888b345c22293ad08c231a2222c8e1097e111477b844d02d2111c6a78dcd0a2a313a223c44708c22fc2222c8e1097e111c606844511c212fc2268169196637346a741fb82d21224634851b1aaa121c2108d4b1df212246348c3902d2255445d88ff03f633e425985091a8912ce2438c3912aa22d446f81690b9a173c2768c75027233844f7872f0742202c662448982d21224247c4fd1a89122661c8487275a388445d89551aa9121e68b8c3902d2145c0b4851d18d2352c6aa81f7097a17342e5859502d223ec46f93ad0a0a35120fdc5cd0b9607ec3cc859888c314540b4444588c21114669433380ba016c5094169890e05a461c8d551aba0ccc68b803f099212246a284eb11c6237c46689450a3231a443c8cf91726088c662848f1db234e2244c4870666140468b4333890e35746aa81691872122464985d100621734275908b173e12a447488e51a7231a41998345016a2f046708cf901061b72244c48702d230e46aa8d5d0b9a00f427c8d4509d612245cf8c69215634e2244c02f007a1734275908b11be2e7c25489451a7221e405a8fa319f1121e6ae8d550c2605a461c8d4b090e345c25b859311fe22ec2168b2f158e00946498c69181a04c44bb44879a9635546ae81691872122463484870b9a12cc3138c9311d213ec6a244878952131424344b390ea477423c8d4f10ea17342e78c0d09f611ac6a288c51a5912260b48c39007e352c6aa8d5d0f2617342e585071a8a34f427584a90962238c69c88fd016a2c742cb4487890e34e20b4cd5d1aaa12cc6a2895b1a961e4c25c8d171e5623e464987930972345c9f084891a721e4c25e85cb0b3a23fc498925d198a02fc3478901129a07dc013861312ce05a42fb8ce11ffa2d8c67c490383ee232c1a48be091f312cc6a28f33120623fc4808873126225347c988f924ba2b9c1918cf9198a2d84670495b9aba355425985d189f23512259c4b31a2e17442858d4a8ba312f469e44b3805612ec845444d8ba2173c2264489814a17442e684b30912256a799c4bd0b25256e2e685cb09664eba25cc5cd0b96256c25c934c9e57141c63449398c3252147d788b70bea24e277ccc391a9612e468b44459f36111277bc46108890a9601586150549111e2e885cf00a2118c223430b86da0c9c18543bd9a3a0ef4242437986f203ea76fc38527ee273261ed16918792c268e78b089d8f187c762c7630cdd3af621e90e495cf1e4c5734eb794862bb2747cb3b1ebd29269b48fa082db09c4041816d149139fe0ec83e7045139463aa92252955391e3e794211c453856019820f10c9115e02b84569c17097c42f4dfd88e211dc566847d01f5372e139808701c22cca6e1c2bf06d13706198901692af185c860828c8b730b9417e41fd8a2207f221acdc10f6508ce7d5895683fb07f46e58dc283fb37f42dc81fd086a43d411987f90f56301c2f5863d0a26090c80587f102ee0d926fec4351b8616e43fc8dcb20ae301c2f5863d25dd372e91094989b8708cc87a830083fb16f42dc82330ff207f46e0c3f90eee1eaa0fec5b90f6506ce0d981b903f936d60988f8b015e02c42c18fbc937b09240e189bc8883367c17642f985f211025f5c2f917d5368e17c93ca99cb0be46724b6785f22d9a554c2f9155114a617c852894730be451c483785f220da516c2f91459124617c849083370be40cd467185f219c25ebc2f917ad296617c8a5890af0be442b4c9b85f2326a6d0c2f920f5363617c8fc8842f0be410b48c985f2232213ec2f904f9312617c8c4898430be4610417785f205da6c3c2f9288135d617c935e99870be46614d6585f2504a69ac2f925911b2617c86c88d0f0be434340b785f202da693c2f920a52e6e17c8b9a99e70be46794c7b85f231ea652c2f9194930ee17c8c3a986b0be461a406785f2019a5edc2f917b5316e17c8c5a981f0be4607414f85f2053a02bc2f900ad26f617c89bc935f0be44d748d585f223524d6c2f9135926ae17c89aa92d30be44b4495185f225424a4c2f912911bb617c86ec9a370be46b2489b85f2226a0dfc2f9037d214617c885090770be441d47df85f21f7a0a9c2f902a51d6617c87588bab0be42ea45d385f2174a0a4c2f90291121617c84849a170b949a749e785f21fdc3ba885093ab40bc14c800f13cd1ce6030873893a7275432889d289a3347c2684d0584a24b4a67fc26521f533d604182fa998f0abc17b4c19a66e435c9a146a785f21a9a5d3c2f90dae331a565c611159522ae3578ba68bdf0be41388c1888df0be44554343807211ba084c34709761e540844289914a22a476a886f05160a242f78003058907b61a1802d03d933be22f94c492db146c79144ab92da3d2c2558f5a85d3459ca0f82e8959b1aec8b38acc947713149dc4937947624da66fc19515b13376041817915d6252a3e8c7d105f5336e17290ce99971c94986424d85f20b7466582f70836107412694409973103465c467b8cf60b6265ad4a910de247419e87550f2617c2657c7551cd1329e30d808186920202408c0a5102115a602780250c1e) (ReplayFast.packedGroup 6 0x2ef46ba80130342303ca6748d79796144c07d48c58c76408243cc31b1b7236223bdc47115f119c6338938304221dec7bb829901f60dd44e6913114351dee33883510ef648d4108887916ca0e0243cc67106a608441ba8a1b27064d023bdc67106260d4c9c18211007a3edc17b85fd0d7a044c68f82ed06ea286c9a046718ce21d2e0bc89772026135c1b1467194224e0c76f81871a020d8a18bcf5b0f2a3d7217cc9c7072e2b0a159c1790cce1884529421185661b6410893712681084615986d70db220a44e68cf3136609d4a408cfd05e20c5c552863d10ae4c04108820905f244ec6228556862f0acc4e689b324c60c5c40f836188ee03ea18bc1790aae026c37d80fa85671b6436b865f10f205e43bd8665062e19ac04d881b0ec60d8415980fb0a2619c49428a668ce31b5c3bd86d913564e5c5d3436185e2122218bc82902f21b6436b866510f2197c242877924ee231418b86710ec61d2c1b9836327ca0d823a5c6d90dae21e424288c5062e4a849ce868b19963ee480591128ce351bc42a867104a21fc218bc8c524ee197c33286d70db221e4242877910520bdc18b946f10aa19c48de43178cd6231493b865f0cca1b5c36c8879090a1de4414831711ae3ee41ab82971a52402c008874b254a23ba18bc24d16020bdc36c93d3159a1a1c18b81a691af1d8c59b824d0cbe2c0493b82f705aa0c8c0bc866b01360dcc5ff88cda84e35e2462d277210921e636b87cd0d4d219e5cb883d94be46c241acb1918c520a6a2b882907ee12221c2caab070920a69b6882881bb083c06e80d71ef2303a414c5c3273e515c4e64827801e005498a90ec88eb0644132807b08e920963198e5090174d8c35341bf806a2aa4098879d23d202bc0df47b184da514a040c60d01010eae483890d113a21048cc83aa8f4b4b34a03472fa2d60242390c76f21362eb238dc015152d1bb611183eb07ee343a35cc8db251d19de2c58adc87b30f6469f466d813611bca0542b38566281c6a642ad855a2de2317c6311bb1123e87c848f229e016c54f45d78c363e0a2e4c61711961e4c31745b9890a1de469a44b98f262932255c4b71d45125e7848f0f1e0e0ddc74240e3839a1a340718874885b237c2734377805a0dda063c0c7106a47b21decdeb0f2637a21bbc8cb10e2213c43488df0692356c448858914410c7687c803325e247a4097875886370cf468c41c7895625fa031c1c1038e252404c8a9f00c6440213ec4971805077628a850d08fa14443b1861f12fa505452b854704fa1cb40ee83230c7205e441d831b201205e4365846f23ca256446b8b4686370f2445083eb07ca40344ac84d31a7d077623e8763282a187c13e872d0a22295c2a384fd12fa14dc0e58dcd04621ae40bc884b0a2a143418d831d06be0c848c886d9077a21942c1803301e2256426981dc863b187c3b185111b9a143423e897d14ae502c31c8fb912b2134c60c431b88fa295c0e5863926fe43f4804883a84fb11f4288861f0ec6295c6e682310e5609f4a4d8c0485d7186421641a5816645620cfcfdd05f5046637987a90f4a1e840cf81190106429c0d2872704aa1d3425c8d2b09fa28c212acfa70aad069608c819f0de60d3c5de808704aa303c09981a9029a06941bb947509720bac91e8dc485d705e430f8763255509563d2811902f21e8412a861f10a23b1212ac119010e1e943d486f3069e2ef43d08255182a33046e289af0a660c6c66c42558f521e847d3834f0f52046404183e9010e371423584d312b21baa08cc119033e0d3c379831d182a0c7c1fc8013002e0954a11854b012d09563d4834f02320fe4379831f029a144412a895909a62ef43d287a114061d1442a841b05d50c761f4851104aa1ea42698959069e0c742a691d0863b0fa428887a904aa2564269819f069e1e943d086f30dd61c6c43b905d146d067e2dc834f23960fa43d4831d0a22134c0cf45b98de60d3c8778bbd181e095218ec7a90f423e9a18dc41b07f1095618d83e906020c6c3d282550972172435c948684ab04643d0831b020232145b286f3069e0c741d6861f10760dd45438ed904a90c6e379834f0232321418f42e78bae0ad208cc6f30cee0fd41fb83ef182a0c7c18d8019002e068433685b918162ffc262811909720dd417383008dbb3d547538e671e4e2bec6f442e796ca03ec2128d0d08dd046617381191e6119b6379867707ee0fbc18d831f03420fd433684b907020b9417b466d8cee0fbc37983f7063e006418d81a10b722ffc1658727150d0b2e16f82ca8b7319dc1f78c150de60fdc3d4831f0026005c336831b03420fd439385b906ea0c045f786d38a2203ea2dcc6f309720e0482e85b88cef1c9c33b41198d760462322c3750c8a0adc00b89688cef1b4c3fb85c3140219dc9b291ca8cef170c36987f714023054a28911b0f6219dc66383808da70c0433bc275207117160418aa0836717147c5416982d206ca313c169197117460b48c608b9f05a436945cd82d21c822e5c1691fdd16760b486768b3305a4412459782d223da2cac1692241164e0b489148a3b05a441e423d82d208f2284c169104d14160b4882889db05a448d44eb82d2245a25fc16910cd12e63d287a1090912ce95b8afe891f01748a742eb85d6361a244d1370a9a511a243c19d0bdd11863e187f71dfd1116596907083f7))) (q (q (ReplayFast.packedGroup 6 0x36b46d88da70bf23692088c02d01a237d46f08df91b7a02b4258855b08a24ea2068c02d0dc60d240688df11bbe18bc8c040d186921b8c067c9670752253a050ce691b2e364c6cc85f91b2101ce38680ed013e211439f80730142395472c8e430f2613ca050c4651cc901ce0a0834900420a4443488711012213c03990928097144c288804523ba013402580eb023609e47338ea706923d8a025c0a104a2090443a85ff0c1213ec28585130a2201148ee81e928a20344067804b0f0a0fbc1fb8d7517ba4a147338bd11ec503468ee804d2455012e28981e910ea182427d8511008a4774067804b1b3637ec6208dae8097477402285110a2613ec28580cf00963ad43768f6c80974774022851309f60284067850b0a2651440f488750bfa18242888045009a034419183eb1a3e044471e8eb1193e3ae474d8e7d028200845e886e3144218c4028878f0f12112c42388490fb2148c025886301561a042e8411180464d5c434886f10d6230448e8921252a39a463b8e711cb61b8c6ad87090c620144224924f0f1e1e243a986af0b39034628988750c12144402280d11d7205ac73440d18a16144c27d8511008a013406887111c7903460f488750c1231047388e5b06363ea45bd8b7f023616140a189b916f9033e7568e6d1ed2307c6f740a190ea182427d850b0a26144402291dd007e013406881e9020a033c7a18f691bde11943d980a0820b349c10c8c20814302840678f651ed61e5c56740d1807e034407540a181423c52069c0d3104616242c38bbe81a72ee43d78bc681a304cc5a240cf819e02840688345068e38f2068c0d11c7a366c2838c5081a34a547588c331b5d033e75c8e691e2a031e0a08a9281433c4c37e8e4e80a713ec7aa404d8a160134235804508da3a9a026c34308d6011428880531d52142c029846b008a3a8c235804d10ea17ec918803f018e13ec0268053014211ac43a86090a2601145ee8e3717f63a12063d1e717b6303c22c80e901d604445ff40a188d60114750405388d60134421850b0a2613ec28880531cc23d5c7a88cb51ea5014e0298e691ec237ac038c14123fd014e21e8045018621d430480530f260ddc9198d9480a717646998de51eba398c1478abd0dc605045ab886910de1e548dc825d11be247444884ef19c60744334885904050136421850b0a2613ec23580450a2210f46c0864f111201347ac8d331d4637947ae8e2b1cc635245e98fad157a1b8c0a0886916ae4064777878d0f0e237c0f581ef035e1d4c27785250a4223cc47684430a0a164c765811d0142014c06782d70209013634b8d81009a184c371879300e23a9471b8bfd01a24f240638e751d3a18cc62b40d1939239e2063c0bf0ae62a22038c7930dc64c4c6ca87031cc901366c08ea91cd23d846f5804d0c2e05040fb8fad1dce031c0688b5916ae21a44388f4d1e1e35dc9e480d30d1e0eb4768807118d91c0e7d6886f1516247446d870289d723c427548898a1613ec7a8851108d6011427d85130c9e38a47308ea112063d5a327c50b09f6193c7a884bd1c51193e288846b008a144c6c0850b1112193c29884431c563a8c9aa886910e2213c7658d331bca398c510804f028248e2444c4bd0d2f380471883771c0d193e288846b008a210c5d58bd30a26360428588891eba3a8c6998de50dc653943a8850b0a2611ac7d6886911be239429084431ab61a5c43185570c66193c0d68ca71c81239627781411cc522265e98d811c0638cc70481410dc60d248dc88e5235e06b4444485f84e65302421c46b0c4218ec21d8673001e14d44f646ed9ede0ddc739446d8a223d8c7ad84fb0a263d541bb8e66887f0d348d04383867e0e0a12dd00b1a5d08f630d86131d6107ce4a2894f1daa21cc1488e9d122239e20a1c03f1475025623b809501c7357c31093d503e6268c29a846c812b210c11e94a7012a050c3108d5f087e00fc12d91e901c61bb41f983e50ce6402427d85748ddb02bc82f87f081c71f0c3e68875007e4b6485d80e309f6155c3768f7b1a0a2ffa11ec0950c4219cc11e8674812b050c7dc809506461d4421f851309f62f7442f861311f2253c439931f1b5238dc6b38ea091f3184c2f887090f261b8c7a8485f9bd23a9c7338f550c3605aa421cfb91a5d1bf674483771e21141e72787951845137678684d58f263c2211ec639107507ce9ea84dc812b357c21f8fb91e9a3d8c7ae8ea903e6141c0c18f57012a37ac011861706460a448fd88690f32237c7878c1b069a3bf204ac03f0286302404a41f39f723aa47b186171abe3d3433e843f1eba188443a84a9007e030c1918e69047a00b41e48291136a47ec1b2886910e21f8c341884f03e637ac0a184d50dfa2dcc7ab41f38c2e06e48dc8165001607cc42f93a88de313ec7ab423d9ec63ee47548e69005a0c8c7878477087e357c7ae924b1e99058e7c38fed16be455a069c839109e07dc25e8162809b356447c81410cfe185c051802905223fec86189b50de221a4438886d01ee1f8c76a93e31072034c8e191c70eda07dc0f781eb0f36258c421823d009a049a47cc159063523de6b282b68cb709b432d48e99c02394c25d8e6691c74f9c7ba48e18c2e28ba444cbcf09dd13b644484ec812700dc17b8ec1288a2c6c04948db8ca22caa18fc2751cfd0b2e1d68d1f0166276c30282cb063e) (ReplayFast.packedGroup 6 0x5e4633809d092a2d743e192e0892b05e47dc87f725c10a868098fb9092a0a84a4c4495a01600f40bc80e5015e32140758101092a319c04e90131f721d2c7db82f70fe217ec35e82b706221f241b39437050a072c992853f14dd06ce0d991588e071fdc66f46fd8d5a17dc40b44518eaa3aa2195c32b08a112d625a88e0892b1aec24a40638106018a322c7c50c891bb612089bc8d2f185c7ba4681804a3132294c7cd0a5106063438180889f04c47df43f58bf6113a137c26f07e9075623e81d489e719ac27946778232305a32cc63b0ef5092e007871a8337092c0cd445d83fa4c0a0afc17902bd01a6034845c8c9f295c33a46498e861212294c7c50a5111be3fa8a34889f180c227423f826211ba0cdc23f03350ede1db8375027518be90994a88b2705e453e887d250112763ba86bb228e3e8424e948713ce164a2fcd1f1088603ea2e8c75907dd16f63fd86890ee61eb22dcc549266d16c6028919687b31f1440187f71a7e0f6487f934320224cda2cecad515b601c42c78dbb1429164e65894988b132edc547401d803a378c6d48deb1b2a36141de9312845b08b45ad457fa2aa529c00880bf191515ee30d86171ec515d6395818707ee0d8a2b9c13101d5124e19e83371c9d0cce01981a5113e0ccc249456d9d86148e97f8f168a3b3354a3745078f9a32dc1bf834d11910fee33083fa89e7021457a41fb8dae07ea272c4e5006200a470e44e58fa63a32102cca10036081471144998122100c24b43f59bfe38140138e34876b1434944425787ea1262102c0bd191d078e3a290ec82bf1af435d928c825f11c40f140fd802a003c097813123d21d6203cc38714d213941ca84f30a0e09a42ed83230f0a117c53e898314ca4d6c0bc8bc507920ed453d869b28c21ac43b7864b141e33440af8257142a145410280fd0bc6391403c89e084af0e5453e8745035a30f412b415f872a29f43a281ad03720cf40af8da9187a2852283c2ef130513ce27287e500f6461481880fd120e24340618a15113a210467f8235046e325c0ac83290672282c8c48a6a89cb0c8c24444b3964a05e44ca449993f2400a24bc5131c9e13ec28585110932494424b44999c9e3c3c70d8d471e1a3c1c78487930c260d0424c4493a09e02cc10382131826006c63582df029111b6249935888cb27ec46541d583ba0752228cfed1f0e0db467480090ae1112e1e880832745112619f875524d510c62938fc32546478422a849d0af5085631d8214885f1d5449c44118c46423216cc51d110a0b621f7cc27012d0f4601b904b00be2fca1d8c00f002e4b145ec43a98d4e4fe21d2c03128390c961928339067a0ca47768e86864b393c19b83251c76406c72543858106252a1a3c33b067239a216bc73d032e4e3c8964279a7ba0bda12dc0170ddd085623892308413082410a8c8e84072b1452789ba83c31fcc81841df90a219ca0d5c7650eba16e20b5c4a5284215b42b98ff082230e144e640d781ae3de45ff40a19bca29047ac40718afe2b4c33b8ade8097012c23c8bb0809714440d5900b014208745b7822323ba0134025807102d6046c0bc808304f20f442a181df07920fc41fb811082d700fc88a8071009614440d5900b014208745b78223020a477427d854b0a8614cc0768c9b02d6077e41489ca835714440d5825b0a26402c77980a103d2013423c850b026221d49b584fb0c1217f40da81df222e272a0efcdbb13721f3c54641b59d46398c94a8f508357096c289900b1de6477402580710a16150c27d80ed0f66272a0b5c25107e20d941b987f082232d2c84d897a81db398c7a88de51eb21c447ae40a1a016028407540d388f2111a050c0ed0a2600fc38691dd009a046c04181310266012c038850b0a22150c299843101a6479c9628b95168a06ac088841d01420dcc324814516de0f4209dc48507622542050d285014104460bc8403224a34241b993ea81db03ac09880ed0a86012a076c3230a1601c48ee804d023607841e840d38e0e012c2a1850b00e247740268a3f01d6046c1e840d18e0e3aa471b8ea71d0a51b475040718a1601c2039cc0f15dd01c6026807109f636ec4dc87cf00e610ba038c03f258a3b6427d81de80970134285887509f617f4038804b137236ec05a84a30f9e01ce9e7814280971444289850b09f601c402581e910ea18240228f511cc63a8c6208f5c809721d42fe8fc5009a1444289850b09f601c4039804b008a47740f484111e6e211439f8793169233ec056c55b1cb901ce43a85ff0bfa011401f8d090f6616c41f785bd07ee0fd41e48219020a3f1412884e51aea4a1403983a51a7d01ce2598f4680e321d42fd84fb0a16144c288804523ba00fc026870d00e234243d980eb23ce4b1476c811b226615d4607807316de028651f83d080e705e41f993eb056e0dcc2b240719db213ec285803f176600fc02588750c1213ec28585130a2201148ee804d00e6034c0388ded014237d40688daa80e3034c08880711cd239ac72c8e391cbe1b8c318895d1f5901c6069870d0186008405680711e823d9c7748f4f00a203b404092a9027604f40da85cd18e5044659d8b2a81db03b404f93bd0cb102b60108eab1d663abc74f8e7b1cee3a640a086e30c6202b48024073809621d430484fb0a16144c288804523ba00fc0268f370e1a01cc05081111b56)) (q (ReplayFast.packedGroup 6 0x35c422f855703e20f449da926312960174113932704c2266c3ea93cf081e09a62438d6c84c305e44ac84d315ae13720f8c1f104ab020c8ca41f1905a020c22f855702f2046c6b892631b8e07c40d48d6305e6342c41b831b12b2134c9e7856f15ae0cb20afc31902be2f5a11bcfe1159908d63ff8f70845300dc17d81130f2217f45fb82750b5e25bc3ed8d1e83ff020c0ff87270e5613f4286911b0cee08a4177893f044e41b42ab422983fe14343e6872b0106277c3a6947b04a907fe8998a5f010607fc2ab4227810626ca0ffc74d0106252c04183f31365079636c87651b1d07461c1920c837b0d1c3dc4197832e1d546fb81b91ce5065e73481b91bf506468ba8b3c82db402c07d90b3024b349415f4121850620142f585b50b3e16dc09086d502f2527c88b412193c60a0c40285eb0b6a167c80382830a8e151437d80fb02420f9495d41219aca2762081c2991eee093c07d40a9815201c4a2b80f181e202a40388083105103c60548071105202a403882f706021af43fb84a90afa05f4138816d291a12242ba83f7289a4bf43ef832103ae3e2c90740718afa01c449f80f081e70e5453e407180e203c60798a7e80e301c418088af0151035e2a48a7c80e302a4254857d01ae01c40ed810315ca020c4e3826902f22ba40789461213a0bbc54240f181e23502081c0d701e7162c53c40d78afa24fc041854514fa0be4054857d0b0a151453e893f0106035c4e083971575035e2a28a7d127e09cc04184a903b6360c4e68187044e16947be897101ad03c613983c90452061c5d040a9815228a42be80f3127e03c2079c0a9145216442a2857d14fa24fc2a382f881e328742a380f3134d02a60548a790ff215f485380f10b0e29dc2d1857d01e2161c2a1830114ee040c4c48ab30a7a151c29889b71572048424e8ab6820703cc2a389b081e7151499f40f18152288c2be80f1127e29f42a389a7072e2872078c4d90153163450a407580ea29e42be80a914da418c2d49042815301d42d480f3130601d450a8a7914fe03c453383dd01521f94468916081e3285453c8a7f1e3a243442089091fa21f94079898300ea098c2d38a7110fa45848cf89a122c603c411a80f714d629cc95f8a65078607945348103037226c2081ca7904f6226c1788a7505ae29ea079c075142a29e4131817914f616a453f82ef14ca1ac432e80a98b4e29c203aca1514f2098c2be8a7703a202a403a8983131e05e40418a7b0b7e29c4800890912263f4445880f304fe1fec20f93270792454c53340f394da42dc2449341210a29ac3a2843280eb046c0548a1514ee29e4131857d0b7e29c443e80eb00ea1edc3dd87f30fd61fbc5368a7d14f61c74079890511ea177a079c1d1090629cc35d878314d203cc42d85950792063c9ec89b081e703dc11b407594f216fc5388a7703a2098c2be81ff0bc2241c484890d11ea234c4208125024644a407a80f701e601d45398a651f76285c52d84811c26157c26090db0cfe4cd416040a994ee285453c8a7f0b8e1f943b5922f142a29fc240810314f21f94131857d0bc2243442080a9024a458c07b8a73142e2992054c4810186436408180a914ea1dac53c87e503a2098c2be8a6f0bc2158c485890d122612044768841116209845368191136206f4093806f032e29a42879422846f0bc453241bd846e03dc07c8a6514e6208421e85250e66153453e419184c61f942f0890711ea1584274890d1082242449a890b10a607443b585632062064423a8cff00f6032407a81bd102207d48a84103815229d453c82630afa260c3438a69220e244c4588261020502a62548a790fca0744131857d0816260c4c780a9242e244c458859704c229a4081c67114d902a60bc8a7b0ed629e43f281d104c6485c2b18913121e02a4458826114da19c41778a6914ca2f1431381030d261a6439b873b2219102e3b58a790fca102c07b80f914ca29cc50b8481245d102e53c853302361f9413185e1121a42c429b9426832f065c2058263220e230c48580f701f223b45328a73271e4392343c1970e7a102c3b58a7904c605e453d8d61220e1b444618a7312161aa407888ed1d7a138a338ca7902f229ec08d898f05de299420686b10ce229f43ff876b03a209fc3f280830e8a51dc1e4853514ea06449d990a911861bfc06180f10ece207c09b467184d24c5c3688a6f0e66461a29fc71d1f424d8c52444dd890e05e433a8f5e890f05e4a3043eb810e50ea1ebc4dd1e1d0cbe1978c00820b181468e8686813b415c0ca406782f200f403380e9015e02d488a94d51f72404c841809d28f24da49c383d7100249447db82f70fe217ec15b84871f7a0fac0d481050ce10fae69b855687af05e4809809d1f7251e497040679f72404c84183d71f6e17fc2fd817912ee404c03384d706c6402c35e809d01b651e47dc803d16ca4da41f580fb059a4e1c24a8be7064112564138fea87d73edc2fe900b007a0fac138854b10ca1ce470a81db15350fae01e83ef104e252a1ebc09d202651e417b4067a4a2019a150c7f3118d019e809809d06960fac10c8223007a05e48f480db28f23ee47db82f70bf617f435e82d100ce298417b8b6526d2132c8eb83d70f6a129a033c2e300ce316a04ec03d02f204040728c67015e02741788fb72016250c07d8583089d02767dc82a1007a) (q (ReplayFast.packedGroup 6 0x106c1fc81790c46191482b83650bd231ec14240cb8fee1ddc0ca8441236a09341e3837504b60eda04ec01d08be417c31086d72732032c04e8d2111dd032e3fb801d08be417c31086d72732341c16b8237159a285c3e584430e9a0602022c01d0c7a117c1a3939920be42b45808621017201141088271191e032ca168a70819712a47758e26817318f4a158210808b2ffc62487b2803b00740bc845f008a22840ea823f03661eca022c01d0dae202c22f93991f721fdc07d850b1b7e14440718095013a415c3d981fd21e6347c022855724c626ca022c0fb08be144c86b88d70a6e321c17692851501007636b880b02f2117c00e862101f6212c15986d7037a11ec21987f7008a4c1c29b84f6808b007431080fb1486117c36b81bd08f6147c00e862101f6117c36b8179037a11ec9cc91271142011422083f305a20bdc7f888ee808b1b5c0de8b9b003a1884159845f0dae10cc2fd80fb039605e422f884b008a51d42444045a0b652ba00ec1bd0fee117c0ef87a3003a134c80584cf0ce618ec36b847b0a2611743e686d708662dbc02292930aae06a40d190f114cd01163bb902707b61dd43e693990dae10cc86b88d709c60bb4253801921e214dc540401d88be19cc31d81bd0fee077c3d187750f9a4e6436b847b02f210cc05c801d01f625643278eb710963e3486b90f1144d007622f8a7100860f6c21d804509f61c2c5b7801d01522ca411e8e2b1d46398c5a680cb036911ee3fb861f08ea1e840ef41bd837a07760ee86d288eb4d8c2e941bda976117c5cb939914be1ecc3fb87ad163e05e428580fb1142212c04d8a43094a435c7138771037a0d8c547444b8e1e42b2220c3ed236910ce30186050bfe30d4a0a440f84da485c3ee8c9688173a947b08f5306ee3d621eece851b923afc7858023009e2b2a1ecc4fb1d410ef67c383b59e4a3b0c6448dd0875f38dc7008e6526223912036c01500da28b40d343a586ee38a21c6c981131a163c4c840a19eb202849278f3886070c0c3bb80908707402c289837186d21c1c53341fb8db207ea1a3c5c30a7d0bf61de8de48433417c81587fd062a417443b420da33a4b020abc219041a0fc47d9815705f9058e1b681631e350cb63488a871a390ca607c86af0cb50c6e40f847d17f109a65c28a66845329e44d88a6714fe01e4537415f82be26aa100c38d054d070e1798c9482cb025c05e830102ca025c61741659ae22d9422f80bd0136072c04b816510ca160c96b8c6505c6287a0b2c45f1ae202f404d81c924e20594416833d03860bcc1008269045215049e2908318ca4ff431f4229840235c405e82f3012e117c04d8269038608a49fe86db10020f62137d0ff1a7d08066b886cb08be02f404d81c924e20594416833d05e609bc45084a91ae619e44da8d6c82cb35c462f80bd012e0c040b28d7b017a117c6b8809b039600dc432844b1142025c179908316ca435c10086bb0d6e35cc114c2692685080604b845f1ae202f404d844b16ca435c0e49271293235b410089190f2a34c20b2cf771ae1025e05e8d7108be026c0e49271012e0c6c19e834127b220b46688d7a812f117c17980bd1ae2026c0e4927102ca080448c940b0896072c20f87c7006e025c02d84e327b2070c42588a103e238b4a1a81f5142a08a453841f188be28920b2c82d05e613946b88d6d263e21c4427845f017a026c0e49271035a0ca453e81f119ce059470e81f70a1a3c8a0f8c82d05e613946b6931f10d6248419a81f10ca21d545818d7b0a1a3ce20f8c82d1ae235b422f80bd0136072493881ad26c20bcc272931f10e222f4a1a8f5309fa07c2194cd7108be02f457a431b867a0d0419c8329105a35ec48c8ef50633189433b42f385e6117c05e8d711752111c01980e50632072c42586851c2a219426581d903b6409c17d8113033e110218cc45f1ae202f404d42f388be35c405e82f905e649c217cc1c9091d0bce22f80bd1ae22ea425482f300ce3a4c416802d067a0a3c43589210d963c9478b86310caa1d4422f80bd1ae2111c01980e50d0a08fc376938316ca0e049a242f380ce53bc4164201817a35c422f80370896026c5c68b4f03961e447bb88a1109608fc04b88651af63bd46b685fd00b627743f88f89083a0f941f8820121063e5c6b9859284030bec0cf8a611ae64a241348191184a339a0f8cd7b1432339a05ecd71026208040f884cd09a602f42d38a08853326741b440bd823635c409881f109520a646b8813103e2134c266845f02f2080409a808307a22fac20780bd0ad628246cf93ea83e335c422f8201026204d404181f117d60b5e538826992b20ebc71341f185ae35c410082691ada04c40f88751105a3a4c2728a7112b250d47138c6f26e6128496e8c7f135a159c1468d7b10d221c419f88bd05e60e941b886311e2d0bce79089551c510b5e6b8845f0106487a134c2010a8a09a214cc82d1d2631fc5ce8c9484034f3c35f86c31ae204c4041817905ae0a641008d6d25121c3ca3042d79ae204c426993cf0d7e1b0c0418299076a080214cd38d232a1c4c53342699ae204c40f89133264609a40bc81911ad909a6991853102f2117c46e8959286a14343aa8d7a840307c40418d7108be098449f82ef100a0a649318201226609a214cc45f0106487c02f847b05ce4c74a1088ee84c3020c9a041f18106) (ReplayFast.packedGroup 6 0x7ee79480670d963c9c7f281fb1e32389c1088f8f05ee040c49594791fda28540fe8c2b1e02394c3ca93e5047907ee0fd82119e5208447808c791ca60d041788f2709120d2c77886e5027e090c5b28a1b268243849a2424385aa019c70e82bf1f1a003c58282cd0c7a0adc76b836b111e376a108c2f11e4e3ca40338e1d07921e54244823d057e4f947c6800f1ca60d8c5828af10c7a0adc1b9868d042108f65b28a1b02f6339c5a941fb9fca3c9c79480670d96507c17b81031dae51e433f8a1503f61a844958fed03fa3c04615832f1ca634ec77841fd98f20d2c7298ef114660dac1b682b11d8507ee0338e1d02f2077e254887c83bb305477841bb86760ce47948fff1ca505a60dd816881830abc18980c081a7034c8ac41d59d4a3aa475087111c6d072e2058e6483670cfc91341778ffe01140a2841f0482090c2a481b305e2072c40d84f5268e4d241b1885505da05dc42841cb828a01141b841b38ffe107c1208145008a06cc42a93f70e8a18f415a800f002e4f5c6e18ba683674f642a48af726b606cc81580fb05f506f67278c371e023c348a68cf71b923b4c70d85cf082906d63778da105d905169f28045036a49dc803832303664f643a881cb037a326441a86650cd6197c17882190ef2032c27f849b028a3bba0e5d35b022906f602281bd0a1e1eca0dec045036a4d6c93b900703664f6450a850f12b2134c4e88997167e2ce418d858f05fa2d04791807b234506d69ec940903123bcc0d9850f12b2134c57f41b3808a0e0a0abca911bc5041634786c081df524c07740f9802a00441f740e98b122742071c617211d027697f8c4318a5011627e80e908e2144404e80450a1a132c26982e9127502763b1809d0c0618140fd859a813b13f428a85110a1a027402287630c3e1bfc26980e30e5a03a42a58543036a19dc07c860707f62bac31b863d0792055c180841d10a21da40d940f98c3e1d8c07181b501d2150c2a5853308e21434022851109a6030c26584fd03aa0274300846d27f21a2c13e80fb0db220ec580810506f22ffc08082b505e225d455882a101f229f46be87e681f303e413541b58ec603a4299850d008a144426581d5036a06f49fc80fb0d161b6441d8375020906f628680450a22134c0da861f0ec6038c39680e908e2132c05a8515013a181c1fd863d0c6e0bec8b38ca305da129c2d98c85242106d6071861f0ec61cb428680450a22134c28a8fb906bd03a628881b481c71434022851109a61cac26580b503aa02743b1861f036a11c4299854b01d2038c31e8d8f160205c468e837917fe040415a82f1139906d60ea87630c3e2bb2074c50d008a144426984cb016a075404e87630c3e11c4071863906c23f2a071c0e326ce20ea071d2ab27f20bec1809167114e129a04ec0450ec6187c0bc8659013a143428884fd0e2a3b1c9558d8f27f2038c94b863909960364253893b114e4faa04ec0e902f20272074c1790cb2021402287630c3e1bfc8f586750a1a3b1c2cd8d8f27f2038c2a19297099618e47db80e101be036487684a70e5613f48c8851501d2092412082510aee368c3b4835f0792020c0d9caa7059e4ecc4e140e9a5ce35bc60740e382f201143b191eb214502763b1907e808b01143b18675008a25f431e81dc808b1434071804508ee13f44ac81b308ee011404e895901c61d8c23881c701d602d452a80e9036a00eca2441b5a10e43ac86f41b388e211dc17b80eb22ce071c05a8a5513f90276071809d26ce11dc0228959036644ac3b180eb07ee152c4e641b384ae03aa04ec04508ee1d8c30f809d0ff63b1c95589590c72071c45380b51a690276071804508e211dc3b193f912b20bfc8b3809c834733b46f441819ba206e472940e382f2011423884770ec6187c95593f90a1a4f3c4ac809d9f8e071a022c515008a1d8c30f8dfd1b1e3b1c31c83f514fa094468683810b41011623e847108be0114071809d0302185428a8bdd085222fc419819509263c0a0cacda91d2e314c71b4181813a038c23e847108ee117c78b8dd11d1a014430b900f0a2a394a04ec0450139038e022847708be3c9c78686a51d4e02767dc8fff0a1a08b2022c76308ee117c30f867719a201147938efb29e23a9a022ccd107921d8c23e847108ee187c022809d053a363c568888715060bc469f8551266d027633b845f01c6185404e8f030a2a298a04ecda91d2e39d47408fdf0c6a0db49d288b4808b33443b1861f0cee11f423884770c961204022809d01c737447468ec31de2008c1b68327133e15b204ec0fb0cee117c071854b0f5220a44e88a15013a097428a86eb14c624fc5c48b81215e2e1a071c67708be152c4e8809d0a2a298c8e78b88813b0c8c1ad8f03254d01163b1861f0cee18f46c7824d03f618141968c7105e2152c2dc401d88be007431e8045089642b435b8474808b007431e845f013a2c04022824124be50ac0d490a50aad02769b186d70d4d011600e8179008a02743fb80eb08be417c31080e3159a4ec4a48947e81c716b42df94290f55027600e845f20be1884893809c8197433c11b80152639027600e845f013a323c0658a5f0f66038c552827b0506266a071c7b30fee1eb400e804508be417c310862314e2453479683028197007422f905f0c421b5c0658b9b255d032e00e804508be417c36b809d0196))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0410e879d142a046c0b4807c80d7006474680210046185c14688691daa3f8c035867f05821ac416280a7013e001c43788a91fda3e1c46080270256387401d8d13066e0f840a88ef1029605340a985f505563b0c44382db0576220c49b8f1682a7006474680230c2e0a34437891d10d23e1c01d886302a63c94022895f1e51054e2b886311d860aec78b414d86d638640a64151866e0b14053800b000e0b045d1830906160dbc37484ed05b5053600c8e8d0792008c30b828d10de24740a6412b80323a3401180210c2e02668e18ed510d20a32035c0191d1a008c01380210cfe185c1468a4d28d221a42548ed523860b1470e809f00d601ce0bc8a7a80d72a745e08f010f323c8a013c0210cfe006474686171ca600b4013833d03020a444348ed5058a002c5c1402780323a34729802d004219fc30b833d052221a44388ed51f0e213c8e182c505823f8c70e80070016027c0558f190262009c0228f2500e63c04806806b03d2264c426826503621732039c1311ca601cc0f481f9188e2f52039c0191d1a394c016833d052221bc45488691f0e21341ef8189071615c4761406b80323a34729833d005a0d3c8068ef103d204ac0b04027806600647468e53005a0cf414888691fda3e1c7948027061e3c8477881550036018402f856d06d608bc07e83688043006474686170742008470e809900e601ac0138f2113d647841b5801906d23a347948e53119621bc44c88691f0e0cfc0a8839d035a06040c48131063a11cc2b6415180320da41e4836b1d1a3ca472988cb10de226419f8ce702a206041cc8417136209148c9415188fa08fa013c0191d1a3ca472988cb10de247419f8026829b3c0479480191d1a143c27f8f2327a23c82035c0191d1a01cc794833f137e21b449780990cfe05341a68f011ffa02a4035414d80323a340398f29067e299a039c0191d1a02641d08c151ca6011479286f30042387430b833d295221bc4368899125e054c0c881e907aa0f3490d84a902c60e641b58321029a054403941639ca6006474694a910d624844348f87035a06040c4813102c62c420c8c0990742305472980191d1a0cf430b9295031b13f47904189835a33340c041639d86117c239948b071e15b20a9c3a1182a394c00c8e8d067a3c044f7834f023205542008f2103d24a5204cc0211c3a006474686171de20e8c78080991ca600b4198829110d23e1c6e0812b835a06040988ccd063a3b0c239836d0a4502660108e1d07463c0400c8e8d0132008c6e880ff837e03f40c184248133008470e83a31e0200647468617064e0a44437891d01323ca400c8e8d0a1e2b9c7914099843a0d6c04c818880430084794851501fd044e09c8b5681ff008479480191d1a028c9aa88711072394c28680191d1a00a40618f2312b23842010c0211ca6006474680290c2e0cfc148886d125e4974035c50f1e45008600c8e8d0c2e19fc01480a306923fec01081eb03de01ac465886d125e497427c8f2280d7006474688cb10de247443488df10e621c41a48d131e421b8c80c81411122338c43088190e2e1dac3f087310d66063407f85ca804f406467181ad0302207c673402180323a341a488cb10da24bc92e8f23005221c44278a21042100660dd811300d63bc400c8083023606ec6688f2900423b0c1b68a33112622344188f91161e3744782856c804301ac0108e1d004e006404181fb07a24414095909127ee41aa095c0190042020c1e891051ba206ec6688f2900d6046c7928ce70c1a29f403f93f708323c5a035c019004206ec5a7834b220a206c792812b1ca601ac0a9824f16d20b8c66882ef155605fa0a9c1bb0696206c792802100322d3c0958e5300d6374443d910502363874761804f161e20ac42a822f23523c841d6814127c63b5a095c041162500660dd8019022731e4729406b83760d2c05d83191e5100660108e1d004e06ec0fd830105f60b5400c82bf10363e343118437118a00441f28dd11de23c9c78b813f00a201a476b82e105a245541d44069814644fc6ed401983763344794834103f60bec16a8301082e008470e802702b23c94673860d003237440c08a7d12d60e7c5078f17112a10641de4019837633447948f2519ce07ec180841b05f6008470e87911eee00dc5a78f270bfa0f941f98ef10dca1bb4034801917de212c2aa847316a20642034c2d50226323c6838ed71bb61be443f4021837607ec7dc93890042404c180841d07e2106c9e38101190a25246738a7d18964a242a686488043404c0958133026237447dc8f2503764e24794808303fa394c3888f2102a6339c010860d030225ac78b8341007a0d2c778813f02c63b0c0358fb712863f6c03482051a4507f61ab8aa8837706ec70e8fb903fa394c4bb8fff19ce3c040fd901314fa3c9c631935b28c2038482141fd837638747dc81fb03fa37440988c5f0602339c53e940927b2113a0fecf27037206ec70e8fb9007a3c048ec90131e52339c3ca8a7d18c615344e341bb9e4e3c040dd8a6703fa394c9f2835d1a763ffc7928ce70c123bc479486e50f2a1c144a28ed50656471476182cd1dad07f678080c302b22bc411681fd1ba2317c79488b3042313e479041fd82b201bc0dc94bf136107ee0338e1d03f6317c66891311ffe03ec78083531ca60b340fa8ef11dae0e8c535946b1429) (ReplayFast.packedGroup 6 0x41e67188e709e1036e3288a7c80cb0e9c0228e9280af373c06d827300ca0bdc599810b00ad019606d815300ca041c0ba40db828e0c0417d82750e82036a0a3c1870a26373c0be80fb154a03ec0a385491399051e22185351399036e0a983011b9e0bdc02b80db0292323c0eb81850a260aec07d40db82a2373c0be824904820854295910501b6155c294938504b1036e6e791050602051c0be871908d603ec9e483731b9e44141808215048240b40c3846125c1015e10982070076052402b8c8f00360bd43eb82150a56036c05a87f1034e012c69b415384ea05240a9820700ae0bd408a415384ea05543ff841d205a085c0c3815282ab05f413a814902aa502410482150e321454507415599fa4dc411081538a2605f44ac84d3140505464f18dcf05ee054c235815102160b8c07d830082a309dc0aa80570292058410f82f502a1058613b815308e205841f585e725c1054e13b815500ae054c91e82f71b9e115c0d38cc3022e1f5c84b914b0601054e0aa82771b9e14e42958153191d05560eb81d904ee082c10381610a6205520b0c3eb02a1055617b81a7204e4b44168860126f1054e17b810b022e0c042dd86f682a3440c180407b80f6103a0a6c0fd09aa3c3a095cf0b0f2a3d82089c345214103f65a18316816f1d546f340ab8c42417a053c6210ce502663c38598812b182c753407d8a26000a035cde907963722013c0950911008e262804a80430bdc40192d10db5006604382fa8007008c889801900063b5c81383ad01323bc200ccf2700323a340118e1d26aa21c441c88691f0e01ac53d80211d263c940018ed71e02009c7298c2b096a3c64a0f8a5b204e0b5476183a1119e07b4003869b27e5009e79380191d1a008c70e807d004e3bc404c8f19038a25b204ccf2700323a340118e1d26aa21a47c380211e4a000c76b941f14b60b5476186330f15009e013835514cd01f679380191d1a008c70e935510de24740108ce700f9009e00c8e8d004e0cf4729402780323a3419f8327004e0774794402380063b5c00c8e8d00460c8c04c8f0105960c9c778409980320cdc7464023816e14340018ed70156006474680211e4a37449ab88691f0e026434780a7016e088c30285fd0c0203f4011850f1ca5008e0ac85bf00323a346e8802300423a4c0018ed719ce26740c080ff882e225a07ec22300423c9400c8e8d23164b1408d93a11f523c5c65e8458816f000c76b80ab00323a340108f251ba24d5c4348f8701321a3c05380b31e4e3c8c265916f1ca602dc65a8f28816f000c76b80ab00323a340108f251ba24d5c4348f8701321a3c05384cb1e463c6400c8e8d00423c946e8935710d2237c05b81191de2306c0c640b780d6518479340a780323a347938f01015637440118f19014e492c79140a79e4e3c6433e8f01014e02dc34d80191d1a02ac6e880230a1a3ca400c8e8d1ab6084205bc0191d1a3c9c05580211e4a37449ab886d125e3ff42868f28813300840018ed7186208ec04c40ab80063b5c05980211e4a0064746813100660694862833303d2394c0558f01016e132c107821b0eb2006c09c8bf5197502de00c8e8d1e4e008474980031dae131c8138f2307421e640f640ab80063b5c09883331ca606940f480b3006600640108e931d1a03f4089801a814f01ac53d409985aa0ed2035c09900323a340108f2500d637440118e9300063b5c16a82dd1d8618cc0278d6a80d700845b281790d96000c76b80a7204e01ac9d580b315b200cc86287031006132c89e8ca91e01029e0108b6502f2000c76b809905aa319416e82e105be0b241788ec314fa029c01981a5135243b44a540a780423c943198f2700323a3470e935514da21a47c3820081331b2c01080031dae507c17b88030db64eac035cf271e3219f400c8e8d1c3a389c9f8402780063b5c00c8e8d066e0c9c78083ad1de1008679380191d1a000c76b8021008a3ca419f8027275626fc437891d12821e5478094a70d4d009e0138a7b1e4e011479480191d1a0cfc01087511c3a139403587950f1a1e1c78091af008a3ca400c8e8d067e3e4c43486830c96000c76b8d130dca1b7c7788599075a1abc81384051e3101ae79380451e520064746833f1c3a3e4c437891d12820082013c02109e601aa010c021008a000c76b801908fa290c33a93991a8602dc17882d116d61222010c0191d1a0114794861b1ba2008c01086010c5618ec31e8ec91d86009c16a8d6a80fb3ca47938f010f2a006474683450be10086010806b81f601140018ed705ba0a8c12682cd05ee005478093830b7a09a2010c66f0bfa000c76b90410041009e0018ed7283e30c488940219ba219d400c8e8d008a3ca45708871106221a47c3802308be11c453e8f17195615b2001cf2700323a3433f8021004e01ac6e8807d1e0202640988337014e3ca40228f2528060a244348ed5058a3f8c001809f1e322f0c791879912ae0f8c25481e925f5029e33f86170f2a029c76a82c50006027c148886f10da22a449783e31ffa07a42548964814f1e54452892b07c63ff40f484a90ae5026603e8f01004200647468e1d23863b5443483371f2501f601080191d1a185c03e8e1d09ca026203ec06b1ba203fc013406b804e008433f80191d1a185c689802302563874146886910e23b5441882c5000e027c05380ab00d6)) (q (ReplayFast.packedGroup 6 0x1294528849f1142459c7e0818d284d032e254800102f222bc43e408b864601b4065808b0005032e0368179284e0bc400a804501f618f4a1592f3268a02e60bc942705e229bc00e818319d50056022817909e61ff400a82d50d7a03ec16e814b1af21534a13408b9f82022a00ac4f3002a40ac07d408b9be636a200ac7450cca13cc02280fb019a433c00b8ba709e603ec8678015008a199406683731fc208dc3fe865f09ca000c365831504320c4482e86072216411c3bc86791c4e14d47e1808b0a0e1b7405c83ba811705dc17b406d808a05e43118f8d00da022c4ea80ff201603ec57680cd046e18f47f0902b219e08641a88311002a442c82380cb0ef2389c2a685351f8606f4101815681ff3e344ea8623008a0d2c80580cd81f62bb481587fd20e502e6001855d19ad022e0368f8d02d901b6178806d0cd6152c9a0406d8c46402c4eb863d20d60d7440d8f8d0ce61d44129854d0eba23540368d2901720ffa036c003008a05e4a138fc100d636545838dea8003022c70381eb00da38c471780010a2a380419e9361066a38a42818e2a80db022c703833f03d6022c7038001084201b443888bd165e256427c8e2920320772036c1eb0116381c30e842109ca0a4200cc0cd1c6201b40f5808b1c0e187421084e5000200646c2811703da2b8471288711fc220c4707804f0536355c22f927f023619d417f875101fd045e0668e3101160cfc703401980da00640668125010a045a092c0cd01362fe408bc08b1c0e38b494081f8819b033425481eb0116258470340cd9c5e033400081eb08420c6c7168117095e25640928083010e2c844e7879f02ca274c26d89ac824b01b417d411780da000467a89d0819b07ac210804524fe0552036c1250ea207940668d8503d6022c703861d000210841008e31067e2b840fe886f08be49fc48e8899042a1d743b281fb073a04bc2939491236613fc1b581171c1e01b41bd8e0103de385a100c751019a36140458e0703d61084022927f03fa145419e8e0083fb022c70381eb0c3a10842728001084e0a3c707886f17161062066c08b1c0e00040f58dcf1c020cf406684fd26c238a2066c08b1c0e0cf40f5861d084213940008e3103f2473471680cd1c51079671281250ea2022c703800103d607940228e3103da36142a6881e83db118c2d841e59c4a07ac2108e2d02ca18c40f5808b1c0e10842729110824b049422f81eb02ab022c61f8e06824b19d45128e2c8117022c0f5842102aa117c93f8165024a020c9e64155800207ac210815510f600bc6c28e01039226c20aac1551c6207940458e2d085e07aa0f2c323068230a4700415583d6022c716860f00023ffc8988e010646420427e8e28824b022c0f5842108be49fc04eca2b02c9022e7c68d8501160494045888b1c26011471881ed1c5207ac9f28e010c7a00bc31182d505ca0a5c00781e523661bd4712860708c619e4a4288d9116a002c9ef408b82aa383c9f28e010c4607ac045836b03fa361404e8e250c76085423888550ce507f6311847d0462207a045ce0f0c46022c3c88d84811707ac00093e51c0207bc70b862303da38a40458e250c7611c4218408b8c32118c0458c5283df0d0460e41eda7ca38041a081eb0c3200046b390810ea2117c0fe409d88c60272000c00103de07b47ff93e5250107f6208945c83df38040f781b91b0907be0d6881f03da000462f928083db07ac0008e070c3a0e540d68df3015238ac0f6816903b907b60f580011c0e0e546f980a91c5636140dc81dc800300040f78c5f03d600040228e2d0c1e07bc0d68e0703da05a62108cbf067a53bc43788151c4e247422f8169013500060f781ad103e38b40f58e310c3207bc0d6842103f2381c1e88e0f03fa291448f8927124a3e1c45e891d147a380427f81fb08560e1c000857083fb117c9e6816483f307ac7188619084200c419f94ab10e221bc45e891d03f613fc7008ac709f225620f7c1eb084236140f78e07037238040fe8e2d24fe07ac01281f9067e24e20fece0703d618740228e31067e2b84437891d09fe07ee7188ce31c5107e628a8e3083df07bc6c281b91c024f940f5842114fa312c28784ff0a8a38ac269846f035d07be6c281b903db145470041eb9c3a144470e81eb2016381a0f5ce311c3a144c7008e1d0a1613ec1d28e2a83bb143c70041d7881a0b620e2c5370bf106ee450915883630c8c2018ef2835f02a42ce414b86462dbc0e88ef302960eda0d2ce631eba3a8c7a881918c3611920c6c2711876330a0c4d41f1dc5020630681410dc60d249db8abd01021194434886b0fc206bc3a988df124213c427786570ed6149431684ea81c71e540714187807217420c2d46107e6299a0c0ce671eaa0ddc7ad41759c0e3a9c25e8ea282d310844ac850f11d212a4041921f28420214a1a817914f602f406d865109b613e44d694010be2119434d8f5482c73cf47f08ece82c310847f286150c1e01147af4155808a38c20a9ce2702a62e940aa909b1775055604189d1174a151455141539c4e054c0aa817906364414325808304ce05e456a9099266e1c8442a909b0c8222ac5d64155850205e418d8b3282a7383471381530a6213820a9c28102ca054c0b28643010627c20a9c53b14721b9c02a4147828e147a0a8c9d1167e01e459c4149804a10aa0a3c5351f85) (q (ReplayFast.packedGroup 6 0x142c288867d09523a8c75487930d3a022649588df09ce0f62040c06d08be1ce2036c0c300a6192c0338b6526d205e40e188451b16050c037807d289e38dc02585110a16034c0448ea91d463e842dd87930eaa02ec5ef89a517ca51e4150819280a7019c0298ea680cf019c03640538142000c02985131ccd014e04e8de900a602840018611050e020404a8ece813b014c0508003050e192c0bc84790a221dfc03e897916de2ddc76740538142000c30881790d96117c03e8e67005a014c6f485110efe3d8c4128ece80a7028403e8e670c2202740298ece81430a1c0518059084205e405080fb00660184239844725e2006c9df80e5035a04e473381e9067a32ea050c0590142117c23386851bd1028614380a30062192c36580a11ec625e42f640a39e7a108475380590186192c0e1802b0d96493c903892881433a9c02c817914de11cc05081151ccd0286210815909fa1b72040c02b1d4e02042888f628103354c36588cb140a21ac0018921249e3cf40408b711ea90276037864b08be48ac233949100063d5428585111eb60ddc7b14053812a119c001850b0a223d6c7b1837700a5025631986cb0c5d024e3658029009a142c05040598002324402c809300523d7c7338de908ce0cf440a405980b201140008c911ec5024e2108029006e000402c8093008a025481292f4812b0c347b1409380b21084014800101260c3428a8f62812714546464059a8ca00dc210802901f63f8437f806d00023f4c97b9074805300a4521809302f200a402c845f013606b42799399114201b41ed84e50006011401b8001012a02746f98e36813b1b2c6f98ea71d52042458a8e850aba04fc73c8e81075a0b4a04ac029008a01b45b7409382f200a402c845f013606b42799399114201b41ed84e50006011400084a927f612ec25789592802128c6ea84a50d764df47aa8559006a23a41a48304811720540014059805211f4537402b8c220252014c037005200ac22f805916ca000c0448179222e01bc0bc898314fa29e4136928f121a210457981270d7623aa044c7fd236d01661a18002805700dc014842102ca117c6ce8278805301b401b86cb000200a40158421265e4fec25d93ff28c621ac49080888057000c23c8a6e805301b401b800101161b2c014802b0126468c75383bb0be60162049d1a31d4900a6365800300523a947af93f10cfa507c7a44029812618440148c8110da21ac497892127de195c2f9862b0d42434c76740939d4e182c049892d1242493c1a18e9681273a9c7c7808fa83e3a72045c06d006e1b2c000808f00523a940458e78811f023c73c8ee51dc61844640921927e1023e0458ea5250e3d7a045c08b1d4e2a64315863321a639d2045c6111ff221b4435892f12423dd4044d24f27de058a036c03702f21b2c000806d0112022c80580030056058425d808f054a22e44978f750126402c00183bb0be60164771408fa01605e422f809c811701b401b900b02da03ec7f0816514dd022603680372016040c841808918be25e453e408980063d7c8598de908ce29ba01bc04300da402c0018001006e256425d80890a1a25e2044c04300da319453e40378112010c036900b00060584000802b0d7a5264632936905e20b54045845f085222d476a80371116023c6ed80a31dce1d5453e40a399a2406c1e0913d1da5023e021806d006e222c805800302c2000401580890116117c21488b7124222d476a86bd293231949b482f1011e25e4668901b078244f4786408f8002010c4458ee501460224805800302c20b5436586530be60b0a01bc04300da402c0018161000200ac044808b08be10a445b892113ae189401b8f63148a3b3a01bc04300da402c07d89d70c4a000c0b0800100560224045845f085222dc49088b51daa31945b282f105aa376c60c84cd006e3b9c5228eba806f3ddc01b80bf092a4d12045ca6f2016000c0b082d502f21b2c233816514562c146f4888b25162f346ed4089808601b480586bd293250dc63282f102f200040448a6f02ca28ac05340899ebe402c00182d508be0a9445a8ed51f0e376c771888b1d9a0b5415e8f3b111611cc582406d8c9601b2021c043011611dc044408b811e022436c80451fca1394001804308be1af416a800101560d84065842b116a22fc76a887301164ad40a5829081971b2c7b18deb23fa3b9a055c0890086023c16e8360811f022423e80428117022c7538ddb1cf1022e001845f067e3c0a044c0ab0d7a52645b280430116117c178934109124d14044808f033a3fac8088323021e17bc80a8367092e453482240ab8d7a5264a1b804301160bc4053d34123264d140ce868d2085022e3358c648087032c02180150d7a1a9c3328045011615fc1c1408b80861af406584f30d4e011400a842100fa2dbc12982f126c644f416a80cd0aa6464a021c043019629f4022864b0d7a0bc436c8a6d072e26c41c98a670116188405580a70a261594118816f0c723632021c04314e2032c1ed8179013622849cc91ef22ce18ec0e240cd82f22332065cc650d7a5264a1b8b6526d20bc40659193227a2e849639344819750dc17883c92325010e35e82f10196010c632949916ca4da48c98489268a0f24963913c8087032c25482f1019a010c054850b265a08b2066ce27095200549cc89591a4200040bc81df0b56) (ReplayFast.packedGroup 6 0x5e41e480210052000a015c6cb21362c9c35c84b2805329b453c8a7f13ca418a010c3c9007e050c5d7803714da29e42c09062803f00840008053003e12f4254800d00b2192c033802b1ff221ac49080930005007e006802100020164033802b003e3fe4436892f000600a402986cb1eea1a8c0178db704723b6c02684c31dc21e4c2888ee680db192c7cf800d00a6019c015936902f21b2c017869701ce13141e78ed28043020403b806d0006008400f800d00a6192c033802b02f21b2ca31887110da22f44978b0b011e12dc8bf84a901d607a4001864b164645c42338b8f09fa37240638de2811f518c436892f23461a5c94540818c96030c037806d00061b2c006946310d62484581817905ee260c532880302463e5c41f8f2f14e501de0368003003e0034029864b02f21b2ca31886d125e01dc04091a30d2e117c94582f91c8902060018179095212dc0e393bb1cc501de03680030d96014c006946310da24bc585801f0c96019c0bc807709521f0472e83bf17c6333a03bc003001a518c436892f00a6192c033802b02f21b2c8d1802f0d2e4a2c26383be80db144401040378af24324080402f9f1e1a5c76e4021803e0034029806702f21b2c01b8021028600bc33f806d06463bcc0df8b6e80db01dc81d402f801a014c033802b0d963b9c76e867d005e125c34f834524b224ca017c421001a014c0bc86cb00fa2ebc0404021806e0084001800d00a605e48d184a9095a0efc07581c7043e00ba01bc021003e003401b806d011730fc001406d80ce01b45ee800d00a605e43658143010219fc52682fd00ee51a2040ce451dce3b8476e867d09621722036c07d001a00c402981790d9601b433f91a3149a12a454e814c80db3b9c77084b70f26091a01bc50f004200340bc8037175e462c00184a9234500de0338021001a1c1c285808a805f000c9718a051e99008600f864b00ce4da40bc8021084200fc0a1807d005e00dc2be84c9175e296407590cd0e0e09442d5836927a6074a01bc42100fa019c5ee800d00a61b2c01b806d1e9a3d746f58a95096251a2036c34900da3b8465680778952012a036c349097217dc067403780ce2f7400680530d9639a472e8e630cfa12e2017c45f003e0084210807d02f2050c006864b00ce00ac365877f16de00bc01b8baf00da39a471f8633036501b6006805300ce00ac365802d00da3b9c7a68f5d096232b2036c02d196a39443198eca806f019c9b48369092e05ec586872f07a500be0bc866c804300bc32582f308be014c39c928b0cfe0082017c64b05e6117c0068739067e3232010c00d000600c4029864b02f21b2c646928b13d2038c6569171264a12a48c5401f8c96007c0598020803f507c00680590d96019c015805300023fe4436892f18aa000c0148ddd04723cd4a2c804c801b192c033802f0052023c001800d108a0134a2c864b00ce00bc014800d108a023c0018da9009a12a403e8e370002007c01b805300561b2c261941f17fa238c73c400d80ce023c03e8e37000600bc00080291b52007c01b802b0d9600340ba9339012a140448f8ea10282507c73c93e300a2013c040400d80ce01b4047807d1c6e00bc00080291b52007c01b805300561b2c04a891f1252248c341892f1eea39e4126941f1cea3a740278c2d00ee48ec3a780a50cfa122c006811f023a063c35a813d03ad023e0368067005e00a46d4800100a61b2c9fd84670d0247f473a824d1cf101b6017800100ce00a46d4801f00a61b2c03693fb08ce0eec2f98c8280db192c0338e85005e00040368e3703ea00a46d4801f006e014c01586cb00060274422804d0952238c26f808f1cf1027600180671d0a00bc01b805300561b2c04a8923125e02745a087950a2e3aa204ec0671d0a00bc000806d1c6e07d40148da9003e014c01586cb0d4605d4280851701a101b6033802f00da4ad428c817480db01b403e4095a49e4fbc040ce971fc239d2036c0671d0a00bc0148da900a600ac36584671fbe22e44978f1f0d463aa428d8b40805f019c0178e3702f20452017c081005e142c001402f812a019c040806d00a600ac365802f013a12a426394331d3a327445c40a1815e160a04ec421006601b4029806702f21b2c1df9115082639dc1dd40958c96019c0508003012a0274254841310063922050c0810992012a04ec64b00ce36a4365806d02b22f7401581b90e9e39d4040936902f2108404a84a9082603ac8c580b5155a296c742916b0fee44f204ac0671b5201b401581b9010245040048ae30a1a3aa2040c15900da014c033802b0d963a8c04a8003005e12ac21588bf116e20cc49080811d42050404e80a11b5211340dc8d15048e0654742881d06461e14552926081431b2c3258067005601b404a8003005e10ac45b8921013a4da4050805f05e2200c17340a18c96019c0368095000600cc0408ea100562d940bc92e10fee1ff405081ad2102207419c89f503d2405474240a1939a252c7de8494813b4fbc73a408180ce3a8c27e8080812b019c7518511010301b40298067005605e43658ea90f26025400181431d3a19f425880810d3a3a84216892a812b3aa40ac802f16de1bf2040c7930cfa12c4356869d000624b4490924f27de3a5c5b88e7480db014c3258067005605e4365806d010236a49368467028601f474e8e37009a)))) (q (q (ReplayFast.packedGroup 6 0x155c26b903e806b44c48dd8442805f020c4e8845f003a05e428a8be303722b5ca778dd28057117c05e80830056155c9318083008500ae22f80bd0c86043400e8281207e00ac3e287cd0e9a14a48538491041e0ec2015c0bd0496117c321810d003a40fc094817914f6036c01580a922e2179c723848501de3a3a015ca7d003a40fc041817913a2280c99b83951fd6401c0c2803b032d007600e8087010a020c0989319025a00e4015943900c23c141f7803500b2017c01786290ece46c43ff807100c6019c301923102fd01c617b836506d20f240a98b7500d714d40d340678e0e2bfa017c05f00b2020c00e8087005e1c743928b2b02a22bfa031c083072203a49ad841d0a3a190c695813a80bf00ac043801d18b204c401c84d30afa00ac04384cd09b60164041806107de00d4782801d287204d407c802f010a046c02f935b05de1074a0f83c90e921d9c24283af0dfe1da453c898f14fe06dc844405f82f24fac813805f20fa01d202fc083145a0eb43b0836513fd0166041802b00c20fbc01a8f05007204c40418065256a000c0b488e88057021401580398a220d0c00e8083026a061c0178535010a021c285803901f231740f1900b025a04c43a8928918964f3c28984fb16de3e9c0d281af099e01648138b6b0766066c608405985da2afa017c545003b021c5378085003a02f4098807301b650d4017808701064d048ca8a7105de201486e81a9162d010e7f082ef268100be12a801d005e010c17782608087021c041880d21b900be042802b80de0594013401d803a00ac01c80870106155c27d81ff24ae0fba00ec02b00b204c401c900b010e020c0bc8807005e14442ab92630a26142c02f885f19d60072017c059070900ae89980590262402c043808318ba273417b802f025a00ac02182ec80b31bec01c900b010e020c98c834307de0174288855721964a4c28982270e8e0ee2021c5110a260a62017c135005d00ae041813500720fbc3ac805d025a021c62e87db005600be3e3920480570bbc0bc93eb0a5a409c6b44027804e00ac01785131b2900be015900b1b5200b4537847708d6379c6eb84490a2237aa015c02b0106421401580270006020c8ca938d26b600bc533402b804e00ac1918003008600be01784a9010605e453780a91bca37a47e08223030a01d42a79340808700ac0458da90086018c13f841f2942016453f87c51fd201ac1a9837e80c73724031806714e101b611281732359019e5378dcb2085018e0419341141a29ba021c4a900860166039817902360bbc80394a114ca29e44c79461217d010e041934114de03c42a78de51f82037403a402f86463c0c6d4835906ae0d2c6f58cc91b2900ae53780830053152495d4027810e29ba010d0c70e51007e09881ba8017002c04f8f8501c9007621a8498802b03f41eb400d80420034022801500fa007c0bc89830db2019c3658027003a08b45b78a6707e64dc41f28bc8803b05e40068983004e0bc453280f704da005400180c328b6210448684770bca29bc00e8a7e804f0054001800d008a019c013401f802a000c006804500ce007c013c2f7004e010a00fc57d001a00840bc898304da00ac53f9107121a210400a87e50bb601d400182f114ca03dc8af81270186007c23b9426803f0f6c0e6401582f200344c1804500ce007c1788a65002a29f401085db005226c4017807528f205f4029cb6f14cd00be00a8a7d003e00843f5817913060bc453280f7084200bc53880a912b2030c8af402f801a05e44c1801f05e2299400a8a7d004200a44d8940b04f6108436c804500ce134c26580b50f3a0ae45b780fb14ce4dc4806402984ca03dc21080670d964874483890d11062104093945b19fe00940618059256a3a9c1dd91fd0cf50056006801f084205e44c180670cd600bc00a8a6f024229fc061854d14f2114c4d8401f82f200344c1806705ee29b402180c3005219ac537801f14f207842a689b0806f459c5394029801a29b453e87ed00ce0bdc02180c302f2260c0228489268200a40918841115a101c1e480d4805300349a093450912019c17b80430842011403780fb241e018c05c8ceb048a4d9c03a8fa0801b00340bc8f5f00ce00a417886bd00863194a1b9499006e12a459d83bf014d01362628002806f00a463282f1001a019c7528f5f16ca1b2c244934526820c8c86b82dd1dc619fc81d4029801a3d7c01b804d005200340338ea51ebe1b2c81d946927e20c8c19b833d1bce000478581bf1cc901360068f5f167600347af8179097a12dc7168143000500de0068f5900ce3a9401085db00ea0bdc9c194790442299c19e8e64805700842ed800d00563d643fb90d113e601d2015c7f70042176c022801d00560bdca2b8a6f0cc2199c03a8c06805f0114344801d0dae1fdc033866b10ce27dc20d83f302be074457e402b803a01140158fa126ce29ba015c06700860114015822326d500ae0bc85bf01d500a633e867f03123d22010c021024229e2010ca79003f151c2a29340801b192c9b4801f05e21af46329499001a12249a29043256244f2006c0210c96007c03380430d7a5264a1b82f105aa003453c9329005601bc7d683dd005201c443682dd000624bc036402b8c96007c17880670086030c6329437005629e2010c64b003e019c02186bd293250dc178800d26d2) (ReplayFast.packedGroup 6 0x3c1778007011a00e4001811b08be009c032802f03724b7c922804908fe38fa009c00f05de001c0468179005e518499387d1006a299a007c039001e2cd40419085003629ba007c08326821524007808d0072004c00a80450eb64dba00ac00f0072023400987f5000e020c41480150b7e10d200ac7f50b5a45dc1b48365002a1d745cd8146802b52749854013a1ea020c0bc8ac10cea29bc2ab872b017a149ca3f400f811a05e4017946105ee042c0038039003a020c8d69341210a00ec24487451fd2015402384cd19d64a8442a882706fe296c39180c0800f02340bc8007002a005c00a808d005e003c0418013000e1df401c8003097600049a0908509ae2aaa009c015003a001c046817904fe0bbc00c93270fa20fa43fd8293202644c40098fe7005e1b246888184803300540038019011900560418c791ffe34ec1ae85fb00420bbca50947726b61f149598aa70a1e0052010cc79001e001c0bc826100b2518463c800f04c201643a8801d0072000c0b0811b1bd23d7c786802500fe410c02b8f3c802300841c78568801f188c40d8007007200740bc8fb9057e44140078011005613d431e906b2122433c66d81ab0d4e0bbca25854f1c4e198c137402b803a01140bc8623118a4f9401c8003023600ac6ca8e6903323b2430c923e80570074022862302f223147dc881b011a00e400181b91bd600ac8bb932700864fac17b834b24f23322015c08d27ca001c00cc179002f51840174007811a00e40018179002e001c31193e51f7223140178019054a22fc419802b0372009a015c0390006007408d8d95156a395a003c02b002e12a404680390006007408d816100be06e47ef88b51daa01040179149248a001c0288e3f1cae222c3238fe11c8a2c0416a82ef0cfe46b4163904307420ffc727404180be00e4001801d02c200ac00b84a9023631e47ff80411a7630a41ae806d09fe01847b18f611e1e14bc8218ed122920bbc024894280c33a0c01c800302c212a47ef88bb123a009403180611ebd018e01c842f0005018609587171ea5017e00b80268057017c021805f103645dc01c834b00561a9c3d18fb909a500ae02f8623007200ac66e405f807200ac041808d003a017c02c8ac112963fa40308353297501860b8837e80bf00e4015808319a204441a5805f003a020c3e287f516da252a02fc083007200ac668811106960fb48bb8c7905ee042c41485ad00be04cc06f8fb70bf617f42ff8d1f05da23dc6b28e1f16ce51fa02fc039224d00ae00e827f29424c9c3fd8cd10526404c14a80111fce13342d69380802f12a401c8061002e1e14015805f294100ae00b803900c2020c3c2802a80bf023401c8003003a31e46688be3191a06e405b8b06802f00e4001845f00c2007405e84a900c601dc00b923100ce043403e805f00e101f600e809102fe4c9200bc0770072117c03080bd003a018c918808304fe0bbc7f38d1b1fc2404c26b80d900fa116c00b808125124d6ca5881e68103020c92d407da4c601f203bc45f0072000c03080bd00c6019c25480830c86115422c800f00ee476403ec235232901de03b805f080501de00e8071a0864c9202fc01d00bd019e00e827301c2340c02a814e80c700e40308179003a17ec7db835d00322f8c0318d031fce425c578827f2325018e01c85fb0c023edc5f6829680c3117c0418179057e3ee4311864f26921a9c00888c5279e4c7202fc34b15920d643d38be3184a323202cc83d0e3e44c2021c1790fa2042ca50801d008a0afc9f28fb91036188c52f800f002244148bb836300861fd42ea81b50c7a2152021c01d1f724414311808302f2252c6c78380806b00d45b7403b81be00ea01cc05900721884289801d02f2046c23b804514ba402c5ee8b6f00be010c6d48e75161e20bc3af84fb249a3a82021c04508ee05e43108a5d20162dbc02f801d00c237ac28580431bc9018623b81790c422974022811b00c23b44027857b1f05018608d861b1699017e00e811b1b2a38dc71f8e69009e175a02cd00b0a2600e402c8e37008a39a400e8d950a1600bc59484fb0f2648cc7304059808a00740dc8da91bd6142c594804389f60ddc6f1403b81b2020c17b8489210a4d0498482ad10a900e6805801d0a16144c28884fb01da00e46f38de91b2a37ac65a8da88073144c8058b6f003a2f7408d81d50af608cc437891d18fa399c7328e690eaa23e201ac11914c500be00e81a280574d042448a7f2906421200dc17908be006c33a8a710a8a00ac00d8133005e18f401a82ef26b6433c8fc8856806b117c0bc92690476000c21180731f72007402283a70eca1d4417b905905aa052c29a844325ea3f4c8b3869b1f8e07cc2f8402f80e605e400d802b1f72007402283a70ea2215410a91df25ea3f4c97b946114ce1a6c9938113232500ae00d801d220a215400e863d160204dc139903f14e201d44ac401b88be02f40158c59005605e422f801d017a1d14125851d0ea2190c086836b24c621546778e95220a06842fd86010c561b0c05a8d5100362fa401d926d1d262f8c65f833d10d221bc7c3889907360e7420b81b905ee4fac16a816b204e2dd415386c510ba2c246d9402b805602f422f8035005e00ac00e851509fa14340019171096e1b72017c02b017a007422f8035005e49b201ac643021a0074041803524c6)) (q (ReplayFast.packedGroup 6 0x8422f8039201a0f24006800100de009416a8a1500ea29ac00e8a79002a0df493a876f0d724e2c48687bd067e24f41d58ffb0d9d001e53e802508be007c017817d001a00840058035003a29e4018832904da00040248a7308d24e2c363843d0dfe01640038370806b01bc018c17d28460034012801d14f229a4136927507122434533893d00ee3fdc3678f9d00e100be22f802b802229f4012806d004e379a014c1cf0fc6163c2f1803a804b1d44034401b8e56006a005c003141500260798a66800f10741f88a67076e4a12001c05100063edc01e90130bf60f941e18007008200c401a802f056e0f1405787cf05da0082003c00320260f9401e831f26e21f0c2e0802a8007000c18f8029007d000e0048543004a00a4001804b06e1000e004845f0052001c59880250952000c03a844480130084014800b03b20c7c2e08009142e16ac9c84009800e002c18f85c113c6003403880088017009400590bd00d600a402180070006285c263893f14de2cc48b8404382ee01b2005c00b087a030c0068a15003a29cc12f89c48017000c0148a6f00160dc2014c00307920f9c1f480430dfe01140148021083a003402080250186285400e8a7f14de1f8c7058a770f02059485e8ca4809713f487484c7232100a61f2854b0051010e1f28052807f14341b8400787d21ddc00390028077004c0ad90648067407c48489351fa2241c44e826d0fde1db4a0c90e720d2228c7d283d512e6408c064813f1bb60c1c440887f109e247421c81668027407c4848fd104da01940ae906880030004009401b87e652ea000c0010a96150c00d85c100e9006e01d80f908f2000496084d3233a00cc666805d00b6018c02a801f0042010c18f810509a2013a000c01f1b6a11e4239802122ce00044ac8549127e01bc00d400188e600848b3854b01f236d423c806f0a92150c00085ab0942389c00dc07315aa006c0c98ad08003015c000402da8ae007a005c04502c9000e2888513000639a47b1900b1d5200b401f8b6f263e21a44388683109e002c0018f63009613147a6867d09923d74254848d0ab61bc2001d2510a26012c26284c900063a9c71b8ea31d3a184c3c980891025000e27d804b0992060402584c90af61314254800d00fa1e4c03f80810cfa255c2ec84790005020672e83771e8901fe3c983db17ba2dbc6ad91fb1e8901f669981a51ea235247a38e6305161fa4371867d005a21a4355886312ae19343988098801b003453d4059801a016203bc00d0b8901ce006829e80e30034a30406d801a19d2035c44f201a02c40504069801a07c2032c58f203e242449a8fd1120e227448987e50812439c7d281cf28321db445180c50f361b940c580650a1203d40344067804a0002026c71d0fea1eac331846e801f01340338177001d019e38e883c809b1c74433404389a6010c020820c805700ac86640238f86008a010c00d0041008e3e78506803f0034007401584c6097c00a40058ca249ca001c0130006072c0358067195d000e0098b6f000600147518ea91d423a943068ce30dc605044a2894d128e041c42788bd124215642ad8a471d3a000475386851cea18cc32a88630d2a19e4525804d1f890016009800316de00b40028f531ec2186c00881ad23990016308801300062dbc00f802d1f5621bc48e819111f23d52001cb6f1cd2398c7328e611c6e18346718945129e237c4398fab19e20014748800309e2008c056406b88a23a92033c01316de072c3088755003f3d5c7ae929503d207dc00f800080cb103407b850480c72ffc0204007800e460a004c0070011002e003800a80c3001c92a405f800e0e3202cc007033d015e003887c80ab001c54f4051800e0452027c00712dd0126003884a808f001c4c34043800e3212020c007020100ee0038bee8073001c4504035800e4f1a018c007258500be0038c668057001c88a4027800e509a012c00701d5008600382fa803b001c4c1401b800e262a00cc0071309005e0038980802b001c4cc4013801a3e3400e8a2b0026402c04b8a6e802700741804011800e026a007c007060100264c18a730f6229e2003c0390006001c018800f00e6143c27f8515001202a47ae8f51067e39346ad4009800e00e44b08002800f001c04680390006007408d8da9004a00249368ea50026004473a4013801e13fc00e80131fc20bbc0078057000e0024752803924da3a4c0018da9004a3a840a4851511763aa448e842f0dc63a2c3c281b08027001c0048ea50072000c00e8da902361b8474b4009800e00746d480390006046c0228ea90c32002400990cf1fc201248ef923e8027003c27f8007003a36a473a804f00120bdc01c8003008a3aa430c800f02f2046c750923f08be477c3668675042a1d440a2885507fa10fc7404009800e0114754800f0072000c0bc82d5002639d400a8471042a19d427f87510eca1d7442a8ea100120ff41708d8d1d010056003801d1b52013c01c8003004a046c8ef82a91d2d004e16e80098072000c003801d008a3aa430c8da9004a003c0bc811b0a1e13fc7518ea101520bac45a88df0012452422f91df00d619d2004c0451d521b8c004805109de3a5c2908471034d003e0078013095200740038039000600545f18e37008a2dbc6f94015800e023401c8003003a06e4a778da8801f29bc00984a9003a) (q (ReplayFast.packedGroup 4 0x10f425f86af006d000e13a81d90006002c287822a802b001453f40138a920002008c00514fe00740078001003e26c40068a79002a29ac06b8395071e299c1e18a68801f150c000c00f0002004400f8005136200345378a79142a01d400e8a7f004e2e4411480790fde40c403d80c302b2056c0fa8d7f00263fca000c00f003e0014537822924ee0002007c545000d0016002802d00ae019a002c0050036007a002c9b10b7e0024533800f0e3a415c237804d176a2bdc013800510f100561ea8028800f000453740058a1e01442898b54800300bc2a3845f0056007c00080152846203c039845f000e29f40368a79001a0094002805f2716461453f87932129001600680250bba1e94002890b0f7e1ac44a9875714fe1c043ca8a671e160f9450a801d14d200cc535401588be001c53e802500da0054785949b030609a200ac0150306299a00aca7d004a070420e800d000e0c8c833802300ea007453c938b0dfe1c043d58a7e8003072422f80390002001c53e802500da0054a3e801700c20f9450a807506fa299c5c8833d1cdd005ea3e800d04f6001c53e802508be01b420f83710f8a1bfc1928a67202229e49c580170032098c39a8b98802b0034000800714fa009422f806d002a3c2ca4d8371008e1bfc9c58aae802b117c0038a7d00da) (ReplayFast.packedGroup 2 0x1854d0001000e003854b0003003c53c8011142a0004007801f000a000c2be858103b63f5a001c9b100260022000c01d002226c4000801f142a000c1f88a67072a035a001c011003e000450a94090a6600444d8801f002a28540108a7d000629ac3b68409001a407c483890b11da1f8c53a86690e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33074 : (runProg 6 (evenMask 217) (s33074,get4 s33074 0) p33074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h28 h40 h84 h86 h88 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have good : Claims4 f s33074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3298 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z694,Z5026,Z694,Z694⟩,⟨(R Z1551 u86 86),Z5988,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2530 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3524,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u79 Z793 79),(R (R Z5208 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u49 Z2713 49),(R (R Z7220 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3747,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5332 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2167 106),Z6518,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2978,(R (R Z7690 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4751 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1392 u92 92),Z5551,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2351,Z6714,Z2351,Z2351⟩,(R u127 Z3166 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z716,(R (R Z5065 u20 20) u84 84),Z716,Z716⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6999 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z935,(R (R Z5243 u20 20) u84 84),Z935,Z935⟩,⟨(R Z1919 u97 97),(R Z6226 u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2776 u22 22),(R (R Z7272 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3794,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1287 u81 81),(R (R Z5363 u22 22) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u106 Z3005 106),(R (R Z7748 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨Z2376,Z6751,Z2376,Z2376⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z743 79),Z5110,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1773,Z6088,Z1773,Z1773⟩,⟨(R u113 Z2633 113),Z7064,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5266 u20 20) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z1948 u40 40),Z6312,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),Z7354,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1304 28),(R (R Z5396 u22 22) u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 Z2278 108),Z6628,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3049 127),Z7783,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4932 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1495,Z5766,Z1495,Z1495⟩,⟨(R u106 Z2392 106),(R (R Z6811 u40 40) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨Z2679,(R (R Z7152 u40 40) u104 104),Z2679,Z2679⟩⟩,⟨⟨Z288,Z3699,Z288,Z288⟩,⟨(R u88 Z1159 88),(R (R Z5307 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),(R (R Z6423 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,⟨(R Z1336 u92 92),Z5463,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2318,Z6658,Z2318,Z2318⟩,⟨(R u108 Z3109 108),(R (R Z7831 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4968,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),Z5856,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2477 u44 44),Z6862,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z703,Z5047,Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6000,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6913,Z2541,Z2541⟩⟩,⟨⟨Z176,Z3543,Z176,Z176⟩,⟨(R (R (R Z885 u17 17) u20 20) u22 22),(R (R Z5223 u20 20) u84 84),(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨(R Z1893 u33 33),Z6194,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2739 113),(R Z7246 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1256 u17 17),(R (R Z5337 u22 22) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 Z2172 106),(R Z6528 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2989 u42 42),(R (R Z7714 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z506,(R (R Z4773 u20 20) u84 84),Z506,Z506⟩,⟨(R u28 Z1398 28),Z5556,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2358,Z6731,Z2358,Z2358⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3345,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z720,(R (R Z5072 u20 20) u84 84),Z720,Z720⟩,⟨(R Z1735 u33 33),Z6040,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2593 u118 118),(R (R Z7016 u40 40) u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3602,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5247 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨Z2806,(R (R Z7277 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3800,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1291 28),(R (R Z5372 u22 22) u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u108 Z2223 108),Z6568,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3009,(R (R Z7753 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z557 79),Z4916,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5720,Z1470,Z1470⟩,⟨(R u106 Z2380 106),(R (R Z6757 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3222⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨(R u79 Z747 79),Z5148,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u33 33),Z6098,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2645,(R (R Z7100 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨Z258,Z3661,Z258,Z258⟩,⟨Z1063,(R (R Z5272 u20 20) u84 84),Z1063,Z1063⟩,⟨Z1968,Z6328,Z1968,Z1968⟩,⟨Z2855,(R (R Z7363 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,(R (R Z5411 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6637 u40 40) u104 104),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4938 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1500,Z5784,Z1500,Z1500⟩,⟨Z2401,(R (R Z6832 u40 40) u104 104),Z2401,Z2401⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z765 15),(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6143 u40 40) u104 104),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2687,(R (R Z7157 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨(R Z296 u86 86),Z3706,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1171,(R (R Z5311 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2096,(R Z6442 u118 118),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z7475,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3881,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1340 u92 92),Z5517,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2329,(R Z6668 u118 118),Z2329,Z2329⟩,⟨Z3124,(R Z7840 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4976,Z671,Z671⟩,⟨Z1530,(R Z5946 u118 118),Z1530,Z1530⟩,⟨(R u108 Z2493 108),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z707,Z5053,Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6006,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6936,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z185,Z3559,Z185,Z185⟩,⟨(R (R Z889 u17 17) u22 22),(R (R Z5227 u20 20) u84 84),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z1899,(R (R Z6206 u40 40) u104 104),Z1899,Z1899⟩,⟨(R Z2750 u118 118),Z7254,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,(R (R Z5341 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6540,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z2994 106),(R Z7721 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4783 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 Z1406 28),Z5580,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2368,Z6739,Z2368,Z2368⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z728 15),(R (R Z5079 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1752 106),Z6062,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2597 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5256 u20 20) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1932,(R (R Z6266 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R Z7288 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3814,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1296,(R (R Z5381 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6580,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3023 63),Z7767,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u28 Z568 28),(R (R (R (R Z4921 u20 20) u22 22) u84 84) u86 86),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1480,Z5724,Z1480,Z1480⟩,⟨Z2384,Z6763,Z2384,Z2384⟩,(R Z3227 u118 118)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z751 79),Z5155,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,Z6108,Z1798,Z1798⟩,⟨Z2664,Z7127,Z2664,Z2664⟩⟩,⟨⟨(R Z271 u22 22),Z3670,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5277 u20 20) u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1975 u118 118),(R Z6344 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7382 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1322,(R (R Z5415 u22 22) u86 86),Z1322,Z1322⟩,⟨(R u108 Z2286 108),(R (R Z6644 u40 40) u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3071,(R (R Z7819 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4943 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z5806,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6841 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z146,Z3495,Z146,Z146⟩,⟨(R u79 Z785 79),(R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1852 108),Z6154,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2696 u84 84),(R Z7168 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨(R u88 Z1217 88),(R (R Z5318 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6494,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3885,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨Z2341,(R Z6696 u118 118),Z2341,Z2341⟩,(R u127 Z3151 127)⟩,⟨⟨Z683,Z4982,Z683,Z683⟩,⟨Z1538,Z5959,Z1538,Z1538⟩,⟨(R u49 Z2511 49),Z6878,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z711,(R (R Z5060 u20 20) u84 84),Z711,Z711⟩,⟨(R Z1630 u24 24),(R Z6024 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6982,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3585,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z914 u81 81) u84 84),(R (R Z5235 u20 20) u84 84),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1906,Z6212,Z1906,Z1906⟩,⟨Z2764,Z7261,Z2764,Z2764⟩⟩,⟨⟨Z349,Z3771,Z349,Z349⟩,⟨(R Z1282 u81 81),(R (R Z5352 u22 22) u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2180 106),(R (R Z6544 u40 40) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3001 106),(R (R Z7741 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4795 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5606,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2372,Z6745,Z2372,Z2372⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z738 15),Z5092,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 Z1758 106),(R (R Z6075 u40 40) u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2622 113),Z7049,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z969 u81 81),(R (R Z5262 u20 20) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1942,Z6280,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R Z7292 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨(R u28 Z1300 28),(R (R Z5386 u22 22) u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 Z2273 108),(R (R Z6603 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3035 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4927 u20 20) u84 84),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1490,Z5756,Z1490,Z1490⟩,⟨Z2388,Z6789,Z2388,Z2388⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨Z113,Z3454,Z113,Z113⟩,⟨(R u79 Z755 79),Z5164,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u97 97),Z6120,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2671 u20 20),Z7141,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z277,Z3683,Z277,Z277⟩,⟨(R Z1153 u24 24),(R (R Z5283 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2002 u40 40),Z6408,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2903 88),(R Z7451 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1332,Z5420,Z1332,Z1332⟩,⟨Z2295,(R (R Z6649 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3099,(R (R Z7827 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4952,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,Z5828,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6852,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨Z156,Z3517,Z156,Z156⟩,⟨(R u79 Z789 79),(R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1859 108),(R Z6162 u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2700,(R (R Z7195 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3739,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5328 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6507 u40 40) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2955 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z496,Z4738,Z496,Z496⟩,⟨Z1387,Z5540,Z1387,Z1387⟩,⟨Z2345,Z6706,Z2345,Z2345⟩,(R u127 Z3162 127)⟩,⟨⟨Z690,Z5008,Z690,Z690⟩,⟨(R Z1547 u86 86),Z5964,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6882,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3299 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z695,Z5027,Z695,Z695⟩,⟨(R Z1552 u86 86),Z5990,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2531 113),Z6897,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3536,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u79 Z794 79),(R (R Z5213 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,Z6174,Z1873,Z1873⟩,⟨(R u49 Z2718 49),Z7226,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3749,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R (R Z5334 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z6520,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),Z7696,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,Z5553,Z1393,Z1393⟩,⟨Z2352,Z6720,Z2352,Z2352⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z717,(R (R Z5069 u20 20) u84 84),Z717,Z717⟩,⟨Z1725,Z6030,Z1725,Z1725⟩,⟨(R u113 Z2571 113),Z7000,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3596,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z936,(R (R Z5244 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1920 u97 97),(R Z6228 u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2777 u22 22),(R (R Z7274 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3795,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1288,(R (R Z5364 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2203,(R Z6562 u118 118),Z2203,Z2203⟩,⟨Z3006,(R (R Z7750 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),Z4873,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨Z2377,Z6753,Z2377,Z2377⟩,Z3213⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z744 79),Z5111,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z6090,Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z7073,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5267 u20 20) u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1955,(R (R Z6322 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u127 Z2849 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1305,(R (R Z5407 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6630 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3050 127),(R Z7785 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4933 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1496,Z5779,Z1496,Z1496⟩,⟨(R u106 Z2393 106),Z6814,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z762 15),Z5189,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2681,(R (R Z7154 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z291,Z3701,Z291,Z291⟩,⟨(R u88 Z1161 88),(R (R Z5308 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),Z6426,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3878,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1337 u92 92),Z5509,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2319,Z6660,Z2319,Z2319⟩,⟨(R u108 Z3111 108),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4970,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),Z5865,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2478 u40 40),(R (R Z6863 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z704,Z5049,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6002 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6914,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z178,Z3553,Z178,Z178⟩,⟨(R (R (R Z886 u17 17) u20 20) u22 22),(R (R Z5224 u20 20) u84 84),(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨(R Z1894 u33 33),Z6196,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2743 113),Z7247,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1257 u17 17),(R (R Z5338 u22 22) u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6530,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z2990 u42 42),(R (R Z7715 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4775 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 Z1400 28),Z5558,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2362,Z6733,Z2362,Z2362⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z721,(R (R Z5074 u22 22) u86 86),Z721,Z721⟩,⟨(R (R Z1736 u33 33) u42 42),Z6050,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2594,(R (R Z7018 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z211 1),Z3613,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5248 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1929,Z6256,Z1929,Z1929⟩,⟨(R u63 Z2808 63),Z7279,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3810,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u28 Z1292 28),(R (R Z5373 u22 22) u86 86),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u108 Z2224 108),Z6572,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3010 106),Z7763,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z562,Z4917,Z562,Z562⟩,⟨Z1471,Z5721,Z1471,Z1471⟩,⟨(R u106 Z2381 106),Z6760,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3224 u118 118)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z748 79),Z5149,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u33 33),Z6100,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2647,Z7104,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3663,Z262,Z262⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5273 u20 20) u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6334,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2859,(R (R Z7379 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1319,(R (R Z5412 u22 22) u86 86),Z1319,Z1319⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6639 u40 40) u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4939 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1501,Z5785,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6835,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1846 108),(R (R Z6144 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2690,Z7159,Z2690,Z2690⟩⟩,⟨⟨(R Z297 u86 86),Z3716,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1174,(R (R Z5312 u20 20) u84 84),Z1174,Z1174⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6444 u118 118),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z7581 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3882,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1341,Z5518,Z1341,Z1341⟩,⟨Z2330,Z6670,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z7842 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,Z4977,Z676,Z676⟩,⟨Z1532,Z5951,Z1532,Z1532⟩,⟨(R Z2504 u104 104),(R (R Z6868 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z708,Z5054,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6008,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3560,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R (R Z5229 u20 20) u84 84),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1900,(R (R Z6207 u40 40) u104 104),Z1900,Z1900⟩,⟨Z2755,(R Z7255 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1264,(R (R Z5343 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6541 u40 40) u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2995,(R Z7728 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4785 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u28 Z1407 28),Z5583,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2369 u42 42),Z6740,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z731 15),(R (R Z5083 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),Z6064,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2598 49),Z7033,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5258 u20 20) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1933,(R (R Z6267 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u63 Z2824 63),Z7289,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3817,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1297,(R (R Z5382 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6588,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3024 63),(R Z7768 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4923 u20 20) u84 84),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1481,Z5746,Z1481,Z1481⟩,⟨(R u106 Z2385 106),(R Z6777 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R Z3228 u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z752 79),Z5156,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z6110,Z1809,Z1809⟩,⟨Z2668,(R (R Z7130 u40 40) u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z272 u22 22),Z3672,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1075 u81 81),(R (R Z5280 u20 20) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6346,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7437 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1323,(R (R Z5417 u22 22) u86 86),Z1323,Z1323⟩,⟨(R u108 Z2287 108),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3073,(R (R Z7820 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4949 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,Z5807,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6845,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨Z150,Z3496,Z150,Z150⟩,⟨(R u79 Z786 79),(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1853 108),Z6156,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2697 u84 84),(R Z7170 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3724,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1218 88),(R (R Z5319 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z6496,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),Z7593,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨Z1381,Z5528,Z1381,Z1381⟩,⟨Z2342,Z6698,Z2342,Z2342⟩,(R u127 Z3152 127)⟩,⟨⟨Z684,Z4988,Z684,Z684⟩,⟨Z1539,Z5960,Z1539,Z1539⟩,⟨(R u49 Z2514 49),(R Z6879 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3326,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z712,(R (R Z5061 u20 20) u84 84),Z712,Z712⟩,⟨(R u88 Z1646 88),Z6025,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2550 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3587,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z915 u81 81) u86 86),(R (R Z5236 u20 20) u84 84),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z1907,Z6218,Z1907,Z1907⟩,⟨Z2767,(R Z7263 u118 118),Z2767,Z2767⟩⟩,⟨⟨Z353,Z3773,Z353,Z353⟩,⟨(R Z1283 u81 81),(R (R Z5354 u22 22) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2181 106),Z6546,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3002,Z7745,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z543 79),Z4813,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5623,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R Z2373 u42 42),(R Z6746 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z739 15),Z5102,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u97 97),(R (R Z6076 u40 40) u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2623 113),Z7050,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,(R (R Z5263 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1943,(R Z6288 u118 118),Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R (R Z7300 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1301 28),(R (R Z5387 u22 22) u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u108 Z2274 108),(R (R Z6604 u40 40) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3036 63),(R (R Z7779 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u28 Z582 28),(R (R Z4928 u20 20) u84 84),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1491,Z5757,Z1491,Z1491⟩,⟨Z2389,(R Z6791 u118 118),Z2389,Z2389⟩,(R u63 Z3236 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z757 79),Z5171,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u97 97),Z6126,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2672 u20 20),(R Z7143 u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z282,Z3684,Z282,Z282⟩,⟨(R Z1154 u24 24),(R (R Z5284 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z6410,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7454 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨Z1333,Z5422,Z1333,Z1333⟩,⟨Z2300,(R (R Z6650 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u108 Z3100 108),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4953,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5831,Z1516,Z1516⟩,⟨Z2454,(R Z6854 u118 118),Z2454,Z2454⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z159,Z3519,Z159,Z159⟩,⟨(R u79 Z790 79),(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1860,(R Z6164 u118 118),Z1860,Z1860⟩,⟨(R u49 Z2701 49),Z7198,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3742,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5329 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6508 u40 40) u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z497,Z4740,Z497,Z497⟩,⟨(R Z1388 u92 92),Z5542,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,(R Z6710 u118 118),Z2347,Z2347⟩,(R u127 Z3163 127)⟩,⟨⟨Z691,Z5010,Z691,Z691⟩,⟨(R Z1548 u86 86),Z5968,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2525 113),(R Z6883 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3300 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z697,Z5035,Z697,Z697⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6907,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z172,Z3540,Z172,Z172⟩,⟨Z810,(R (R Z5221 u20 20) u84 84),Z810,Z810⟩,⟨Z1879,Z6176,Z1879,Z1879⟩,⟨(R u49 Z2719 49),(R (R Z7241 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z323,Z3756,Z323,Z323⟩,⟨Z1236,(R (R Z5335 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2170 106),Z6522,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2987,(R (R Z7698 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4771 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u28 Z1395 28),Z5554,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2356,(R (R Z6724 u40 40) u104 104),Z2356,Z2356⟩,Z3177⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z718,(R (R Z5070 u20 20) u84 84),Z718,Z718⟩,⟨(R (R Z1733 u33 33) u42 42),Z6032,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2576 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3598,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5245 u20 20) u84 84),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1922 u97 97),Z6230,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2778 u22 22),(R (R Z7275 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3797,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1289 28),(R (R Z5370 u22 22) u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2214 u44 44),(R Z6564 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3007 106),(R (R Z7751 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4903,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z5708,Z1464,Z1464⟩,⟨Z2378,Z6755,Z2378,Z2378⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z745 79),Z5116,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u33 33),(R Z6094 u118 118),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2635 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3647,Z249,Z249⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5268 u20 20) u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1957,(R (R Z6323 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u127 Z2850 127),Z7358,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1306,(R (R Z5408 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6631 u40 40) u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3051 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z602,(R (R Z4935 u20 20) u84 84),Z602,Z602⟩,⟨Z1497,Z5781,Z1497,Z1497⟩,⟨Z2394,Z6817,Z2394,Z2394⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z763 15),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z2684,(R (R Z7155 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R Z294 u86 86),Z3703,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),(R (R Z5309 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,Z6428,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3879,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1338 u92 92),Z5510,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2321,Z6662,Z2321,Z2321⟩,⟨(R u108 Z3114 108),(R Z7838 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4974,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1527,Z5871,Z1527,Z1527⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6865 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3319,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z705,Z5050,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6003 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6922,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z180,Z3555,Z180,Z180⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5225 u20 20) u84 84),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R Z1896 u33 33),Z6200,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2744 113),(R (R Z7250 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u17 17),(R (R Z5339 u22 22) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6532,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2991 u42 42),(R (R (R Z7716 u40 40) u104 104) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4780 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u28 Z1401 28),Z5562,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2363,Z6735,Z2363,Z2363⟩,Z3188⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,(R (R Z5076 u22 22) u86 86),Z722,Z722⟩,⟨(R (R Z1737 u33 33) u42 42),Z6052,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u49 Z2595 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z960,(R (R Z5249 u20 20) u84 84),Z960,Z960⟩,⟨Z1930,Z6260,Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R Z7281 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3811,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1293,(R (R Z5377 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2235,(R (R Z6575 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3013,Z7765,Z3013,Z3013⟩⟩,⟨⟨Z565,Z4919,Z565,Z565⟩,⟨Z1478,Z5722,Z1478,Z1478⟩,⟨Z2382,Z6761,Z2382,Z2382⟩,(R Z3225 u118 118)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z749 79),Z5152,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1791 u33 33),Z6104,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2652,Z7106,Z2652,Z2652⟩⟩,⟨⟨Z269,Z3665,Z269,Z269⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5275 u20 20) u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6336,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2860,(R (R Z7380 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1320,(R (R Z5413 u22 22) u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6640 u40 40) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4941 u22 22) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z5788,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6838,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z139,Z3491,Z139,Z139⟩,⟨(R u15 Z767 15),(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨Z2694,(R Z7161 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R Z298 u86 86),Z3719,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1181,(R (R Z5313 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R Z2105 u33 33) u42 42),Z6446,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u113 Z2940 113),Z7585,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨(R u28 Z1343 28),Z5519,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2338,Z6672,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z7849 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z677,Z4978,Z677,Z677⟩,⟨Z1533,Z5956,Z1533,Z1533⟩,⟨(R u49 Z2509 49),Z6870,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z709,(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6013,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6961,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z189,Z3581,Z189,Z189⟩,⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z5232 u20 20) u84 84),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z1901,(R (R Z6208 u40 40) u104 104),Z1901,Z1901⟩,⟨Z2756,Z7256,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1265,(R (R Z5347 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6542 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z2997 106),(R Z7732 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4788 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u28 Z1410 28),Z5587,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2370 u42 42),(R (R Z6741 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z732 15),(R (R Z5084 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1755 106),Z6068,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2610 49),Z7043,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5259 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1934,(R (R Z6268 u40 40) u104 104),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R Z7290 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3823,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1298,(R (R Z5384 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6596 u118 118),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,(R (R Z4924 u20 20) u84 84),Z576,Z576⟩,⟨Z1482,Z5749,Z1482,Z1482⟩,⟨(R u106 Z2386 106),Z6785,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3229 u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z753 79),Z5160,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u97 97),Z6112,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2669 u20 20),Z7137,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z273 u22 22),Z3680,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1129,(R (R Z5281 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1977,Z6348,Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),Z7445,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1324,Z5418,Z1324,Z1324⟩,⟨(R u108 Z2288 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u28 Z3086 28),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4950 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z5810,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6848,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z152,Z3498,Z152,Z152⟩,⟨(R u79 Z787 79),(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1854,Z6158,Z1854,Z1854⟩,⟨(R Z2698 u84 84),(R (R Z7181 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1228 88),(R (R Z5326 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2116 106),Z6500,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),(R (R Z7598 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4734 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨Z2343,Z6700,Z2343,Z2343⟩,(R u127 Z3153 127)⟩,⟨⟨Z688,Z4989,Z688,Z688⟩,⟨Z1542,Z5961,Z1542,Z1542⟩,⟨(R u49 Z2515 49),Z6880,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z714,(R (R Z5062 u20 20) u84 84),Z714,Z714⟩,⟨(R u88 Z1647 88),Z6026,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2551 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3589,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z917,(R (R Z5237 u20 20) u84 84),Z917,Z917⟩,⟨Z1911,Z6220,Z1911,Z1911⟩,⟨Z2774,(R (R Z7265 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z354,Z3774,Z354,Z354⟩,⟨(R Z1285 u81 81),(R (R Z5361 u22 22) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2182 106),Z6548,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3003 106),(R Z7746 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4836,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5650,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R Z2374 u42 42),Z6747,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z741 15),Z5104,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z7051 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1038,(R (R Z5264 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1944,Z6292,Z1944,Z1944⟩,⟨(R u127 Z2841 127),Z7343,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3829,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u28 Z1302 28),(R (R Z5388 u22 22) u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 Z2275 108),Z6608,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4929 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1492,Z5759,Z1492,Z1492⟩,⟨Z2390,Z6792,Z2390,Z2390⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z759 15),Z5182,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1817 u97 97),Z6128,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2673 u20 20),(R (R Z7145 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z284,Z3686,Z284,Z284⟩,⟨(R u88 Z1156 88),(R (R Z5303 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),Z6412,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R (R Z7461 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,⟨Z1334,Z5441,Z1334,Z1334⟩,⟨Z2312,(R (R Z6651 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u108 Z3105 108),(R (R Z7829 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4964,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z5834,Z1519,Z1519⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6856 u40 40) u104 104),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3521,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u79 Z791 79),(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 Z1864 108),Z6166,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2706 49),(R Z7200 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3745,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5330 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6510,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2958 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4747,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1389 u92 92),Z5546,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,(R Z6712 u118 118),Z2348,Z2348⟩,(R u127 Z3164 127)⟩,⟨⟨Z692,Z5020,Z692,Z692⟩,⟨Z1549,Z5972,Z1549,Z1549⟩,⟨(R u113 Z2526 113),Z6884,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3316,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z702,Z5046,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5996,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6910 u40 40) u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩⟩,⟨⟨Z174,Z3542,Z174,Z174⟩,⟨Z864,(R (R Z5222 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1892 u33 33),Z6184,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2738 113),Z7245,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1248,(R (R Z5336 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u106 Z2171 106),(R Z6526 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2988 u42 42),(R (R Z7712 u40 40) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4772 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 Z1397 28),Z5555,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2357,Z6727,Z2357,Z2357⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z719,(R (R Z5071 u20 20) u84 84),Z719,Z719⟩,⟨(R (R Z1734 u33 33) u42 42),Z6036,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2577 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3601,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5246 u20 20) u84 84),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1923 u97 97),Z6232,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2779 u22 22),(R (R (R Z7276 u40 40) u104 104) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3799,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1290 28),(R (R Z5371 u22 22) u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u108 Z2217 108),Z6566,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3008 106),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4904 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z5717,Z1468,Z1468⟩,⟨(R u106 Z2379 106),Z6756,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3219⟩⟩,⟨⟨⟨Z87,Z3412,Z87,Z87⟩,⟨(R u79 Z746 79),Z5137,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u33 33),(R Z6096 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z256,Z3656,Z256,Z256⟩,⟨(R Z1049 u17 17),(R (R Z5269 u20 20) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1959,(R (R Z6324 u40 40) u104 104),Z1959,Z1959⟩,⟨(R u127 Z2852 127),(R Z7360 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5410 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6632 u40 40) u104 104),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4936 u20 20) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1499,Z5782,Z1499,Z1499⟩,⟨Z2398,Z6831,Z2398,Z2398⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5194 u20 20) u22 22) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R (R Z6142 u40 40) u104 104),Z1834,Z1834⟩,⟨Z2685,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2685,Z2685⟩⟩,⟨⟨Z295,Z3704,Z295,Z295⟩,⟨(R u88 Z1165 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2083,Z6434,Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R (R Z7473 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1339,Z5512,Z1339,Z1339⟩,⟨Z2326,(R Z6666 u118 118),Z2326,Z2326⟩,⟨(R Z3119 u92 92),Z7839,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z669,Z4975,Z669,Z669⟩,⟨Z1529,Z5918,Z1529,Z1529⟩,⟨(R u108 Z2492 108),(R (R Z6866 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z706,Z5052,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6004 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z182,Z3557,Z182,Z182⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z5226 u20 20) u84 84),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R Z1897 u33 33),Z6204,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2745 113),Z7253,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u17 17),(R (R Z5340 u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6536,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2992,(R (R Z7717 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4782 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u28 Z1404 28),Z5577,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2364,Z6737,Z2364,Z2364⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z723,(R (R Z5077 u22 22) u86 86),Z723,Z723⟩,⟨(R u106 Z1749 106),Z6058,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2596 49),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z961,(R (R Z5254 u20 20) u84 84),Z961,Z961⟩,⟨Z1931,Z6264,Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z7287,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3813,Z390,Z390⟩,⟨Z1295,(R (R Z5379 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2241,(R (R Z6576 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R Z7766 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z567,Z4920,Z567,Z567⟩,⟨Z1479,Z5723,Z1479,Z1479⟩,⟨Z2383,(R Z6762 u118 118),Z2383,Z2383⟩,Z3226⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z750 79),Z5153,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,Z6107,Z1797,Z1797⟩,⟨Z2655,(R (R Z7121 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R Z270 u22 22),Z3668,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5276 u20 20) u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6338,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7381 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R Z5414 u22 22) u86 86),Z1321,Z1321⟩,⟨(R u108 Z2285 108),(R (R Z6643 u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3068,Z7804,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4942 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5802,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6839,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z141,Z3493,Z141,Z141⟩,⟨(R u15 Z768 15),(R (R (R (R Z5198 u20 20) u22 22) u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R Z2695 u84 84),Z7167,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z299 u86 86),Z3721,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1216 88),(R (R Z5316 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6448,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u113 Z2943 113),Z7587,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨(R u28 Z1345 28),Z5520,(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2339,(R Z6694 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z7852 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,Z4980,Z682,Z682⟩,⟨Z1536,Z5957,Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z6872 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z710,(R (R Z5058 u20 20) u84 84),Z710,Z710⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3582,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5234 u20 20) u84 84),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z1905,Z6210,Z1905,Z1905⟩,⟨Z2761,(R (R Z7258 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,(R (R Z5351 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u106 Z2179 106),(R (R Z6543 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2998,(R (R Z7734 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4790 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1413 28),Z5599,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2371 u42 42),Z6744,(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z735 15),(R (R Z5087 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1756 106),(R (R Z6074 u40 40) u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2621 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5260 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1941,Z6272,Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z7291,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3826,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u28 Z1299 28),(R (R Z5385 u22 22) u86 86),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6600,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u28 Z577 28),(R (R Z4926 u20 20) u84 84),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨Z1483,Z5752,Z1483,Z1483⟩,⟨(R u106 Z2387 106),(R (R Z6786 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z754 79),Z5161,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u97 97),Z6118,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2670 u20 20),(R (R Z7138 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z275,Z3682,Z275,Z275⟩,⟨Z1148,(R (R Z5282 u20 20) u84 84),Z1148,Z1148⟩,⟨(R Z2001 u40 40),Z6406,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z7446 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1331,Z5419,Z1331,Z1331⟩,⟨(R u108 Z2293 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3092 u44 44),(R (R Z7822 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4951 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z5813,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6849 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z154,Z3500,Z154,Z154⟩,⟨(R u79 Z788 79),(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1858 108),(R Z6161 u118 118),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2699 u84 84),Z7194,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5327 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2135 u97 97),(R (R Z6505 u40 40) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2953 113),(R (R Z7614 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4737,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,Z5533,Z1383,Z1383⟩,⟨Z2344,(R Z6702 u118 118),Z2344,Z2344⟩,(R u127 Z3154 127)⟩,⟨⟨Z689,Z5003,Z689,Z689⟩,⟨Z1545,Z5963,Z1545,Z1545⟩,⟨(R u49 Z2518 49),(R Z6881 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,(R (R Z5063 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1655 u92 92),Z6027,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2569 113),Z6998,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z934,(R (R Z5238 u20 20) u84 84),Z934,Z934⟩,⟨(R Z1918 u97 97),(R Z6225 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2775 u22 22),Z7268,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z364,Z3793,Z364,Z364⟩,⟨(R Z1286 u81 81),(R (R Z5362 u22 22) u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u106 Z2187 106),Z6556,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3004,Z7747,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z545 79),Z4855,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5663,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u106 Z2375 106),Z6749,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z742 79),Z5106,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5265 u20 20) u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z1947 u40 40),Z6310,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z7346 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1303 28),(R (R Z5389 u22 22) u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u108 Z2277 108),(R Z6624 u118 118),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3045 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z593,(R (R Z4931 u20 20) u84 84),Z593,Z593⟩,⟨Z1494,Z5760,Z1494,Z1494⟩,⟨(R u106 Z2391 106),Z6810,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z760 15),Z5183,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨Z2678,Z7148,Z2678,Z2678⟩⟩,⟨⟨Z286,Z3697,Z286,Z286⟩,⟨(R u88 Z1158 88),(R (R Z5306 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),Z6416,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z7467,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R Z1335 u92 92),Z5442,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2317,(R (R Z6652 u40 40) u104 104),Z2317,Z2317⟩,⟨Z3108,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4966,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1521 u22 22),Z5837,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6859,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3522,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u79 Z792 79),(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1867 u104 104),Z6168,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2707 49),Z7216,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3746,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5331 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6512,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2965,Z7689,Z2965,Z2965⟩⟩,⟨⟨Z499,Z4749,Z499,Z499⟩,⟨(R Z1390 u92 92),Z5550,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2350,Z6713,Z2350,Z2350⟩,(R u127 Z3165 127)⟩,⟨⟨Z693,Z5025,Z693,Z693⟩,⟨(R Z1550 u86 86),Z5980,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),Z6891,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3297 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33074 ok33074)
