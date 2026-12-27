import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846119099) (lf 8707529810309797806088) (lf 57349)) (node (lf 1564815) (lf 3539325) (lf 7453367401470543560740) (lf 1564815)) (node (lf 103916399583387) (lf 7895990173451506008088) (lf 1062957271447371844) (lf 103916399583387)) (node (lf 120410684874907) (lf 6863008546213539004462) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9740205152083657170948) (lf 3187075) (lf 111059801817096) (lf 9740205152083657170948)) (node (lf 31338833174565) (lf 900827139132686376) (lf 11140726822) (lf 31338833174565)) (node (lf 1728707) (lf 6862972507520915324956) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 8265069186607118663734) (lf 876645) (lf 876645))) (node (node (lf 5570453523) (lf 3440943) (lf 103363488743436) (lf 5570453523)) (node (lf 90673421238059478307651596) (lf 1135002774548742190) (lf 846774590507466800) (lf 90673421238059478307651596)) (node (lf 99740291179273090748661770) (lf 9297942731852075089960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757233557544) (lf 9298086864632337252424) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 101715094446217) (lf 3162451) (lf 9002839851673342902292) (lf 101715094446217)) (node (lf 1098981675520901268) (lf 138551552344140) (lf 7453331383668640809016) (lf 1098981675520901268)) (node (lf 120410953392339) (lf 1116988373152940076) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 1062926485121916940) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1204363) (lf 141304224719069) (lf 747672311913824264) (lf 1204363)) (node (lf 1581217) (lf 878297595049787416) (lf 115459727441956) (lf 1581217)) (node (lf 68723839311917) (lf 7896071238244798824472) (lf 13288407110) (lf 68723839311917)) (node (lf 68725718605853) (lf 7822284274044454305838) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 5033517067) (lf 3211529) (lf 8707529812508821061644) (lf 5033517067)) (node (lf 57728186064937) (lf 102265520603180) (lf 11408900138) (lf 57728186064937)) (node (lf 47834058006599) (lf 9297996768450533867548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1116994970222952506) (lf 1990887) (lf 1990887))) (node (node (lf 10182728842672787832836) (lf 3473719) (lf 8707773006888699510796) (lf 10182728842672787832836)) (node (lf 1071961176664260774) (lf 107214866579514) (lf 103361072824368) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 864783492532666408) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1135023662652096588) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627475) (lf 3490139) (lf 115458653700116) (lf 12550627475)) (node (lf 135802102669479) (lf 1117010368419266646) (lf 101162049732664) (lf 135802102669479)) (node (lf 51132995624981) (lf 927843783054671916) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 93464864358442) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630814725) (lf 974943) (lf 74772159791112) (lf 4630814725)) (node (lf 10773348923201055662114) (lf 1134996726496591896) (lf 891803990382477350) (lf 10773348923201055662114)) (node (lf 532543) (lf 8265096191712208519192) (lf 14764703824) (lf 532543)) (node (lf 121510733455517) (lf 7822347324439237607470) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 9887797121271134789642) (lf 3490073) (lf 8707610877302113878028) (lf 9887797121271134789642)) (node (lf 32438613270539) (lf 119857706909740) (lf 7453331375972059414570) (lf 32438613270539)) (node (lf 8486466157489772093634) (lf 1134992876326453276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 963875879145537600) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 3473729) (lf 6936714443421567451156) (lf 1237015)) (node (lf 11289920813158002606098) (lf 107215269232704) (lf 990902974870536240) (lf 11289920813158002606098)) (node (lf 1695823) (lf 963862685006004264) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 9298276022413756923988) (lf 1958095) (lf 1958095))) (node (node (lf 85837127663781805736230924) (lf 3309923) (lf 765702101975515172) (lf 85837127663781805736230924)) (node (lf 66524816023577) (lf 9297861658262689251352) (lf 7453376421863937851452) (lf 66524816023577)) (node (lf 134704470319253) (lf 927851479636181036) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 909834883244310596) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79187223900077411688054791) (lf 8658067553) (lf 7748479262460251439112) (lf 79187223900077411688054791)) (node (lf 88859811084653856798556166) (lf 963877533110681628) (lf 7305757421183091310630) (lf 88859811084653856798556166)) (node (lf 96718788228421268288176160) (lf 8264898035527627112476) (lf 134156257230956) (lf 96718788228421268288176160)) (node (lf 778319) (lf 7084387493895012302902) (lf 778319) (lf 778319))) (node (node (lf 11745222791) (lf 3309861) (lf 882782497342357516) (lf 11745222791)) (node (lf 33538124898341) (lf 107214061273134) (lf 8117477213021594533930) (lf 33538124898341)) (node (lf 12101424440460528091144) (lf 954855485616783400) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912794663) (lf 9298122889031309770816) (lf 6912794663) (lf 6912794663))) (node (node (lf 14429642887) (lf 3457353) (lf 93468420816916) (lf 14429642887)) (node (lf 16443220147) (lf 927851487487967304) (lf 828760194950823986) (lf 16443220147)) (node (lf 53331750412365) (lf 9150548923247225389096) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 9127583752) (lf 7852679219) (lf 7852679219))) (node (node (lf 270359) (lf 3309941) (lf 97867541135396) (lf 270359)) (node (lf 16711622809) (lf 900803493190008856) (lf 134153036005436) (lf 16711622809)) (node (lf 118211661586583) (lf 1135020364117164076) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200461496) (lf 1062964968028889170) (lf 140754200461496) (lf 140754200461496))))) (node (node (node (node (lf 155655) (lf 68727329366109) (lf 6789140484234552836104) (lf 155655)) (node (lf 4362346525) (lf 3441023) (lf 8707745998485074772004) (lf 4362346525)) (node (lf 9224227824150620029098) (lf 9297942723055982067736) (lf 120959433146436) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 9150404811357684154414) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 10268778629) (lf 3260675) (lf 8117513223126915891208) (lf 10268778629)) (node (lf 26940786663433) (lf 954870334661230632) (lf 9002956955159259398182) (lf 26940786663433)) (node (lf 97926681115943860034904130) (lf 7600842270470639566876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 8265123229802647207990) (lf 942183) (lf 942183))) (node (node (lf 14161191059) (lf 3178801) (lf 882782498147827724) (lf 14161191059)) (node (lf 26941189349391) (lf 107214598144054) (lf 891813885987192880) (lf 26941189349391)) (node (lf 129206509461643) (lf 8264961092519480180776) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960523) (lf 9150593976835685220424) (lf 7449960523) (lf 7449960523))) (node (node (lf 828750302635278484) (lf 3293523) (lf 9002857866071852417044) (lf 828750302635278484)) (node (lf 1499191) (lf 1008919577168183374) (lf 8117414170323392626744) (lf 1499191)) (node (lf 120410819158163) (lf 900819985864507436) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114419) (lf 945837291984273428) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1597587) (lf 139104664527037) (lf 6936741458422261956616) (lf 1597587)) (node (lf 303139) (lf 864774695835664408) (lf 134151425392676) (lf 303139)) (node (lf 11658900736126696652828) (lf 9298023787849274884120) (lf 13556645962) (lf 11658900736126696652828)) (node (lf 68725987057741) (lf 9298023799943902789678) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 13624254603) (lf 3244301) (lf 6789140486433576091660) (lf 13624254603)) (node (lf 92919941079177) (lf 105557613084716) (lf 6936777505910978658346) (lf 92919941079177)) (node (lf 56630687948871) (lf 7822284264148849655836) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 8265105217603160948794) (lf 1925315) (lf 1925315))) (node (node (lf 10182981046451145187332) (lf 3359035) (lf 76972793921548) (lf 10182981046451145187332)) (node (lf 35737416622125) (lf 954870335869190202) (lf 909834881834975280) (lf 35737416622125)) (node (lf 51132727140421) (lf 8043645199630836695080) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788191944845393964) (lf 1117012562409111628) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14698373275) (lf 3277149) (lf 1062930883168501780) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 1135026965952036954) (lf 12348883000) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 1116994970222805036) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 11946156082) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221568645) (lf 2105583) (lf 6936777487219280986120) (lf 13221568645)) (node (lf 11342749829) (lf 89620667007004) (lf 6936777503711955402790) (lf 11342749829)) (node (lf 1581247) (lf 8265123213309972791320) (lf 1098999263142838352) (lf 1581247)) (node (lf 139103322218653) (lf 9298086850338686091310) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10537246853) (lf 3490077) (lf 6936741460621285212172) (lf 10537246853)) (node (lf 90068884532267569981440010) (lf 136350381572140) (lf 8707709972986590625834) (lf 90068884532267569981440010)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 1135012667535753280) (lf 6778560549) (lf 6778560549))) (node (node (lf 5838675991) (lf 3178821) (lf 738671709728833556) (lf 5838675991)) (node (lf 16308953267) (lf 963877535526600768) (lf 120952453726256) (lf 16308953267)) (node (lf 61028197556295) (lf 1134999473396219944) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 9150593986731289870426) (lf 16040911055) (lf 16040911055))) (node (node (lf 121508719763613) (lf 3211625) (lf 9002776810074652622884) (lf 121508719763613)) (node (lf 12416639145) (lf 6862945483724127797272) (lf 111063291478076) (lf 12416639145)) (node (lf 1098999269653364932) (lf 1117002666804314156) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 1062957271447494724) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355786375) (lf 8657838145) (lf 8707709954294892953608) (lf 13355786375)) (node (lf 127005338443943) (lf 1134996726765027356) (lf 846767996390572070) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 819740897712635932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 7822284278442500816950) (lf 1827023) (lf 1827023))) (node (node (lf 87970460827784) (lf 3260711) (lf 76972793659404) (lf 87970460827784)) (node (lf 59927477723179) (lf 954870335063883822) (lf 1062942977796210730) (lf 59927477723179)) (node (lf 110514274869385) (lf 1116985074618040360) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 9150593972437638709312) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 3490125) (lf 882786895388868628) (lf 31337759301653)) (node (lf 12685090981) (lf 1008916278633300040) (lf 107764085456946) (lf 12685090981)) (node (lf 12396644407632502292552) (lf 9298167911833444024360) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16846332147) (lf 765688908842614796) (lf 16846332147) (lf 16846332147))) (node (node (lf 221199) (lf 3424633) (lf 101166076067876) (lf 221199)) (node (lf 9150449853405433495704) (lf 963853888912719896) (lf 1098981670956892220) (lf 9150449853405433495704)) (node (lf 1108007568553951382) (lf 1117009263874179116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 15838576735) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1138821) (lf 114852675792889672658288700) (lf 738665111048454152) (lf 1138821)) (node (lf 6510092321) (lf 107212584542232) (lf 8707755005684329529380) (lf 6510092321)) (node (lf 1548349) (lf 8043600154838469885976) (lf 8707854102468317904964) (lf 1548349)) (node (lf 53332555817037) (lf 837765193303277614) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 11342651529) (lf 3326211) (lf 129751499767816) (lf 11342651529)) (node (lf 57727112241161) (lf 1008913530189774888) (lf 134151559610406) (lf 57727112241161)) (node (lf 125908377215173) (lf 9297942725255005323292) (lf 125908377215173) (lf 125908377215173)) (node (lf 942115) (lf 8265006138411358617658) (lf 942115) (lf 942115))) (node (node (lf 14161240211) (lf 3326257) (lf 8707745985290935238668) (lf 14161240211)) (node (lf 61026049810471) (lf 981891933365026870) (lf 990893079265738800) (lf 61026049810471)) (node (lf 1053955576127045770) (lf 7379535391378320605224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 981897974504865868) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 3424597) (lf 7748542319452104507412) (lf 1269787)) (node (lf 30239992635415) (lf 963886881576763476) (lf 7748515317645549535288) (lf 30239992635415)) (node (lf 133605092909203) (lf 963870381587218476) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 891802892548751396) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1409359877) (lf 9445872513900345000124) (lf 93467615510536) (lf 1409359877)) (node (lf 1351843) (lf 107212584878104) (lf 765703199339659302) (lf 1351843)) (node (lf 12685107357) (lf 8265042148516679974936) (lf 8117513259410799607882) (lf 12685107357)) (node (lf 51132995575837) (lf 9150485876150976970798) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 13624369291) (lf 3227925) (lf 7453223273088327909388) (lf 13624369291)) (node (lf 101166412513444) (lf 10939367468) (lf 7231952432688632627242) (lf 101166412513444)) (node (lf 98531217785703672605851654) (lf 9298023790048298139676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 900825483691229248) (lf 1597603) (lf 1597603))) (node (node (lf 10537345173) (lf 3506491) (lf 120955675049996) (lf 10537345173)) (node (lf 1369121227842879528) (lf 1008908582051905594) (lf 107759119401008) (lf 1369121227842879528)) (node (lf 51132727140365) (lf 900812289551695912) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1135043453861691468) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143888187405) (lf 3440993) (lf 6789149506826970382372) (lf 18143888187405)) (node (lf 35737953558569) (lf 1135043456478969976) (lf 1098979471933636664) (lf 35737953558569)) (node (lf 12544308438262509879364) (lf 927847081589604396) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 12348809272) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 2056431) (lf 101164197019656) (lf 11074183301)) (node (lf 30239724216359) (lf 878301993364799516) (lf 6936804525309719674918) (lf 30239724216359)) (node (lf 1581121) (lf 6715371533333206204444) (lf 129756465823826) (lf 1581121)) (node (lf 9298167940976811344028) (lf 8043744282121173909550) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 3154239495) (lf 3440927) (lf 93467883945996) (lf 3154239495)) (node (lf 1053944579064422562) (lf 819750800632234030) (lf 882798992432857130) (lf 1053944579064422562)) (node (lf 40136939708425) (lf 9298167905236374257692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 9298086860234290741312) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546404981246148614) (lf 3293509) (lf 7231871355800711905300) (lf 84023517546404981246148614)) (node (lf 133602945163411) (lf 1008911876090257472) (lf 14764703792) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 8265069178910537269288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17181819116) (lf 105012756471820) (lf 17181819116) (lf 17181819116))) (node (node (lf 121508719730829) (lf 3178861) (lf 891802890870849572) (lf 121508719730829)) (node (lf 101717107875993) (lf 7822176175558769311768) (lf 990895278289190972) (lf 101717107875993)) (node (lf 9003002017000365523092) (lf 117653516156972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 14966898758) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355901063) (lf 17249050817) (lf 882780299124572168) (lf 13355901063)) (node (lf 127005875364007) (lf 783718705078321192) (lf 7748515307749944885286) (lf 127005875364007)) (node (lf 1597507) (lf 85767007600668) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 9298023804341949300790) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 10738581640) (lf 3326251) (lf 8707664920497642422284) (lf 10738581640)) (node (lf 59926672416805) (lf 981891932828155950) (lf 11409358890) (lf 59926672416805)) (node (lf 110514207752328) (lf 7084333443002902364200) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500754985) (lf 954873077803089992) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10330320810210796666888) (lf 3457359) (lf 990873288056373268) (lf 10330320810210796666888)) (node (lf 16443187365) (lf 117658683621452) (lf 945853785262669874) (lf 16443187365)) (node (lf 1728595) (lf 864786790262095916) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 828739303625916428) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572614215221262) (lf 3539321) (lf 7305757420083579682852) (lf 86441664369572614215221262)) (node (lf 67624059232307) (lf 1134990677302935576) (lf 9002902928456405270596) (lf 67624059232307)) (node (lf 51133398278219) (lf 1117010363385823276) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 8707493781512778776584) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 1138823) (lf 139105067245805) (lf 6272640657369000624136) (lf 1138823)) (node (lf 15100813469) (lf 878294296514854936) (lf 990882084149657636) (lf 15100813469)) (node (lf 33539064438813) (lf 7379562404179991855128) (lf 13288210502) (lf 33539064438813)) (node (lf 68725718605909) (lf 9150422825756193669166) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 6051198665889813790732) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 95668450738220) (lf 828755793683021866) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 837755297698627612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 7600959380553625829434) (lf 1990885) (lf 1990885))) (node (node (lf 15944596496403) (lf 3309875) (lf 8707754992490189996044) (lf 15944596496403)) (node (lf 91277957943850287122137102) (lf 864793393975787578) (lf 891816085010481200) (lf 91277957943850287122137102)) (node (lf 51132727140427) (lf 8043618178033072422952) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 963886874261880908) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537361555) (lf 3473751) (lf 945837291111841812) (lf 10537361555)) (node (lf 93696104730989123407757334) (lf 1135023667417153620) (lf 891813886658396216) (lf 93696104730989123407757334)) (node (lf 8929206032956583854226) (lf 1135007169977434156) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114405) (lf 11006631972) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483134469) (lf 1056863) (lf 9002776794681489833992) (lf 2483134469)) (node (lf 1351717) (lf 963877532842246168) (lf 9002776811174164250662) (lf 1351717)) (node (lf 16980123837) (lf 1116976278525280280) (lf 134153975529546) (lf 16980123837)) (node (lf 123709890978005) (lf 981880382318805038) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 24740957888523) (lf 3277079) (lf 738667311682322444) (lf 24740957888523)) (node (lf 101166412497032) (lf 116559171977260) (lf 8117396148228301717546) (lf 101166412497032)) (node (lf 113812943986823) (lf 9298059818845317169180) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 9150485886046581620800) (lf 7852597349) (lf 7852597349))) (node (node (lf 14295441557) (lf 3350935) (lf 1062926485121990668) (lf 14295441557)) (node (lf 32439284424723) (lf 1135014320964337722) (lf 108858631045168) (lf 32439284424723)) (node (lf 100344237589254090412032012) (lf 9150485872852442087464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 9150593980134220103758) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127537679366701088780) (lf 3539297) (lf 747687705076613156) (lf 85837127537679366701088780)) (node (lf 66524279136297) (lf 6420169582758764707864) (lf 107764756545596) (lf 66524279136297)) (node (lf 134705007206611) (lf 1008911876090232876) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 12617244732) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 1958079) (lf 7231970428395444469768) (lf 1006706695)) (node (lf 56628540203047) (lf 878307490923020316) (lf 828753597881057318) (lf 56628540203047)) (node (lf 70922862534705) (lf 756690504405811228) (lf 14764802140) (lf 70922862534705)) (node (lf 1826911) (lf 9298140893534214635566) (lf 1826911) (lf 1826911))) (node (node (lf 1171591) (lf 3178789) (lf 9002776796880513089548) (lf 1171591)) (node (lf 26941055131685) (lf 864786796906020910) (lf 108863060230186) (lf 26941055131685)) (node (lf 57729796874309) (lf 864783491727196200) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9150539929242110165056) (lf 7449944167) (lf 7449944167))) (node (node (lf 14429659287) (lf 3227975) (lf 9002758786880050085908) (lf 14429659287)) (node (lf 12416606357) (lf 1116999922857476160) (lf 1098999263142838320) (lf 12416606357)) (node (lf 1071978770998050958) (lf 8043735271623384268840) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2097388) (lf 666607515869544456) (lf 2097388) (lf 2097388))) (node (node (lf 8117414157133615939724) (lf 3482023) (lf 1062939679261065252) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 783709901133545496) (lf 945859282820808764) (lf 12953526425)) (node (lf 12618104422856248672326) (lf 138546787221548) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410315284664) (lf 990902975072010314) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9740205143286557491204) (lf 2105569) (lf 891787498379329544) (lf 9740205143286557491204)) (node (lf 8486322021408760414342) (lf 878304193193394216) (lf 9002893904764476096550) (lf 8486322021408760414342)) (node (lf 680003) (lf 1008892084880769052) (lf 680003) (lf 680003)) (node (lf 123709958095008) (lf 8265042165009354391606) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1812111379) (lf 3457325) (lf 828739304229896204) (lf 1812111379)) (node (lf 33538124849165) (lf 1116988373152940067) (lf 8707854088174666743850) (lf 33538124849165)) (node (lf 50033081294923) (lf 7822203205952626606120) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 1117002666804346952) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10330428900450345582600) (lf 3244369) (lf 7231952420594004721684) (lf 10330428900450345582600)) (node (lf 16443220117) (lf 123158389325900) (lf 1062947375842918450) (lf 16443220117)) (node (lf 102158438020456222141603906) (lf 954858784151683116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 909804096918732812) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1564833) (lf 3391869) (lf 8117414159328276348964) (lf 1564833)) (node (lf 94905178124558541550665770) (lf 7379481339386699038744) (lf 8707773037675025088580) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 1135026961187029036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 6936642379230459625480) (lf 16846315739) (lf 16846315739)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 6125057697579801018376) (lf 90117)) (node (lf 8191210140627507527822) (lf 3359103) (lf 882795692287361060) (lf 8191210140627507527822)) (node (lf 138001394393259) (lf 8043564126041450856472) (lf 1098986069003206724) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 819750794793762862) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 10268778631) (lf 3195139) (lf 8707773004689676255240) (lf 10268778631)) (node (lf 22542605918217) (lf 92369916100648) (lf 91266445082662) (lf 22542605918217)) (node (lf 1613893) (lf 7084333436405832597532) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 9150512902146787754038) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3457327) (lf 8117414146134136815628) (lf 10134659219)) (node (lf 90673421238057828838834188) (lf 1135014320159031342) (lf 11945787440) (lf 90673421238057828838834188)) (node (lf 99740291233316286277107722) (lf 7084369471799921393704) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 9150539933640156676168) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349897) (lf 3195219) (lf 7231970434992514236436) (lf 101715631349897)) (node (lf 1098979476094877844) (lf 954876383787122766) (lf 846777890384609336) (lf 1098979476094877844)) (node (lf 133605092925651) (lf 1135002771930857516) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 738671709124853780) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1335435) (lf 141304224653533) (lf 765686706665242632) (lf 1335435)) (node (lf 1843361) (lf 878301993096364056) (lf 120957285662756) (lf 1843361)) (node (lf 68723839311901) (lf 8043645190834743672856) (lf 129755660517446) (lf 68723839311901)) (node (lf 53332555767885) (lf 8043645202929371578414) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 9597722763) (lf 3260681) (lf 6272631652368769122316) (lf 9597722763)) (node (lf 57727649128457) (lf 107214866432044) (lf 990885382684278826) (lf 57727649128457)) (node (lf 56630151028807) (lf 7379562406379015110684) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892547) (lf 1135009369000869946) (lf 1892547) (lf 1892547))) (node (node (lf 10182981046451145187346) (lf 3506487) (lf 9002920912068589207564) (lf 10182981046451145187346)) (node (lf 1071961176664260750) (lf 927843788759089210) (lf 1062952873400696880) (lf 1071961176664260750)) (node (lf 42336231399437) (lf 7600923341861002149928) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 981902372551442508) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14698111123) (lf 3539291) (lf 120956211920916) (lf 14698111123)) (node (lf 100617327796375) (lf 1008926176385433690) (lf 115461069619256) (lf 100617327796375)) (node (lf 64327135158341) (lf 954865381221548076) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 103360468844592) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 9463472261) (lf 115457138689183988937637950) (lf 9127198728) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 1135014318682636312) (lf 11140464678) (lf 88255274378863047984037892)) (node (lf 516155) (lf 9150539907251877609496) (lf 852048) (lf 516155)) (node (lf 139103053766813) (lf 8043708253324154880046) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 81000834017453136196747268) (lf 3375389) (lf 9002758782482003574796) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 119859854393388) (lf 846770193803214890) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 8265069172313467502620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 981890277923455040) (lf 7315693605) (lf 7315693605))) (node (node (lf 1677910035) (lf 3506497) (lf 7231862348601457147924) (lf 1677910035)) (node (lf 11289920815357025861650) (lf 927847087293972544) (lf 111057654333488) (lf 11289920815357025861650)) (node (lf 44535523139655) (lf 981877083783921704) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958063) (lf 8265123247394833252438) (lf 1958063) (lf 1958063))) (node (node (lf 86322065875085) (lf 3342691) (lf 93469494558756) (lf 86322065875085)) (node (lf 66524279021593) (lf 756688303235072024) (lf 108864268189756) (lf 66524279021593)) (node (lf 134705007206597) (lf 954873077803057196) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 13153894463) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9597689991) (lf 8658067521) (lf 103363220307976) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 981891931620196380) (lf 7453331373773036159014) (lf 88859811120682653817520134)) (node (lf 96718788228421268019740704) (lf 9150341751067296202780) (lf 9003074078436385194076) (lf 96718788228421268019740704)) (node (lf 1843423) (lf 7379562420672666271798) (lf 1843423) (lf 1843423))) (node (node (lf 13892968591) (lf 3326245) (lf 909804095509233676) (lf 13892968591)) (node (lf 24741897609229) (lf 927837191689322542) (lf 909820590197129258) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 963862685005742120) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 108203214782563847118569510) (lf 8265123235300205346880) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14429905047) (lf 3162443) (lf 8117333085738890510356) (lf 14429905047)) (node (lf 12013838485) (lf 954873085252239432) (lf 103366038880306) (lf 12013838485)) (node (lf 53331750412361) (lf 9298122875837170237480) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 1062924286098661384) (lf 8255332403) (lf 8255332403))) (node (node (lf 270351) (lf 3342709) (lf 801730900605157412) (lf 270351)) (node (lf 136902151184553) (lf 83567984345112) (lf 990895279094595644) (lf 136902151184553)) (node (lf 135804116066455) (lf 963886874261880876) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 14764728412) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155659) (lf 68727329366077) (lf 6936714436824497684488) (lf 155659)) (node (lf 6509830173) (lf 3473791) (lf 9002893903664964468772) (lf 6509830173)) (node (lf 9224227824150620029082) (lf 7084369463003828371480) (lf 13154189380) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 9297978763947629002798) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11342520453) (lf 3285391) (lf 945830695518486536) (lf 11342520453)) (node (lf 57727649128487) (lf 963877533915988008) (lf 120957419880486) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 8043564128240474112028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 7379562422871689527354) (lf 843843) (lf 843843))) (node (node (lf 12013723795) (lf 3211569) (lf 107761535320076) (lf 12013723795)) (node (lf 61026184060971) (lf 927848737836482614) (lf 909828284765110320) (lf 61026184060971)) (node (lf 129207314768011) (lf 9150404808059149271080) (lf 129207314768011) (lf 129207314768011)) (node (lf 7181262891) (lf 9298167929425630068808) (lf 7181262891) (lf 7181262891))) (node (node (lf 828746454143238280) (lf 3342675) (lf 107762072190996) (lf 828746454143238280)) (node (lf 31339772796967) (lf 1008919579315667022) (lf 846777891995222072) (lf 31339772796967)) (node (lf 133604958691475) (lf 100060658843692) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576213) (lf 9932890132) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7158066364012550996100) (lf 139104127525053) (lf 7231889363602151653384) (lf 7158066364012550996100)) (node (lf 319523) (lf 878307490654584856) (lf 8707854084876131860516) (lf 319523)) (node (lf 12953559227) (lf 900803493458673688) (lf 990902974870585418) (lf 12953559227)) (node (lf 53332555702301) (lf 900815588086579246) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 11476787339) (lf 3326221) (lf 6936714439023520940044) (lf 11476787339)) (node (lf 101716168335497) (lf 107215269134380) (lf 97867943788586) (lf 101716168335497)) (node (lf 56630687883271) (lf 8043645193033766928412) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 8265123232001670463546) (lf 1925283) (lf 1925283))) (node (node (lf 10268876947) (lf 3391803) (lf 1062926485121794060) (lf 10268876947)) (node (lf 35737416622121) (lf 963877535123947578) (lf 107757508788272) (lf 35737416622121)) (node (lf 59928820162629) (lf 8265006128515753967656) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824868412175078228012) (lf 1135026961187029068) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1286173) (lf 3318163) (lf 1098959680724336660) (lf 1286173)) (node (lf 9076653869361651826838) (lf 1117015865977405536) (lf 129754720993336) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 1135009369000722476) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 882806688410271800) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 2105567) (lf 7453286321284087955464) (lf 10000375941)) (node (lf 15369314469) (lf 107212853051420) (lf 97867675353126) (lf 15369314469)) (node (lf 1564859) (lf 9150593950447406153752) (lf 134148204068944) (lf 1564859)) (node (lf 139103053717661) (lf 8265096203806836424750) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 85771370446980) (lf 3522845) (lf 7231889365801174908940) (lf 85771370446980)) (node (lf 102816082649227) (lf 136352529055788) (lf 9002857878166480322602) (lf 102816082649227)) (node (lf 1646665) (lf 8265123215508996046876) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 7822347334334842257472) (lf 16443613413) (lf 16443613413))) (node (node (lf 5838659603) (lf 3195205) (lf 747678905225494548) (lf 5838659603)) (node (lf 12550824083) (lf 981890282822516800) (lf 6979977264) (lf 12550824083)) (node (lf 100949364644900102929465414) (lf 7822347321140702724136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 9298167939321234718810) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 3228009) (lf 828752495148138532) (lf 103914386137229)) (node (lf 12416639129) (lf 7084306412609045069848) (lf 8117477222917199183932) (lf 12416639129)) (node (lf 990909030104334484) (lf 1135017065582231596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926621024313) (lf 909835982755938374) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 11208351879) (lf 17249050873) (lf 9002857859474782650376) (lf 11208351879)) (node (lf 100616656707719) (lf 1135014318951071772) (lf 9002857875967457067046) (lf 100616656707719)) (node (lf 9445602264933595545760) (lf 837755296490553372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 8043645207327418089526) (lf 1843297) (lf 1843297))) (node (node (lf 87970460827784) (lf 3162411) (lf 1062926485121531916) (lf 87970460827784)) (node (lf 59926403964941) (lf 963865988708352046) (lf 1098971775352045610) (lf 59926403964941)) (node (lf 13490503876) (lf 1134999473395957800) (lf 13490503876) (lf 13490503876)) (node (lf 16577781927) (lf 9298167925027583557696) (lf 16577781927) (lf 16577781927))) (node (node (lf 31338296188949) (lf 3359055) (lf 909808493555744788) (lf 31338296188949)) (node (lf 12685090965) (lf 1008916280780783688) (lf 108863597101106) (lf 12685090965)) (node (lf 1513254010252525640) (lf 9298275998224501112872) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443662547) (lf 105012756086796) (lf 16443662547) (lf 16443662547))) (node (node (lf 778267) (lf 3449251) (lf 828752498369429540) (lf 778267)) (node (lf 1531963) (lf 981868287690637336) (lf 891820483728162884) (lf 1531963)) (node (lf 1108007568553853078) (lf 1135023662652096556) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 16375513151) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204357) (lf 114852675792889672121417788) (lf 90169080578056) (lf 1204357)) (node (lf 10805813401) (lf 95668450910254) (lf 909817290051633188) (lf 10805813401)) (node (lf 35738222026797) (lf 9150404799263056248856) (lf 9003002007648207601732) (lf 35738222026797)) (node (lf 68725987057755) (lf 7600896323561772761134) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 13490135177) (lf 3350935) (lf 134149546344456) (lf 13490135177)) (node (lf 31339370061861) (lf 1116999921246863400) (lf 1062940778773151782) (lf 31339370061861)) (node (lf 117111478853765) (lf 7084369465202851627036) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 9150449853951027707962) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161436819) (lf 3162419) (lf 9002893890470824935436) (lf 14161436819)) (node (lf 61026049810447) (lf 1008913531129298998) (lf 101162049536048) (lf 61026049810447)) (node (lf 1053962173196812426) (lf 837761894768394280) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726059) (lf 1008919572671742028) (lf 15906726059) (lf 15906726059))) (node (node (lf 3959660571) (lf 3359063) (lf 111060607123476) (lf 3959660571)) (node (lf 65424633258023) (lf 981901280086278228) (lf 107764488110136) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 981884780365135916) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 909817291058266148) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 2483101701) (lf 1056891) (lf 8117333079141820743688) (lf 2483101701)) (node (lf 1368227) (lf 927848735823216664) (lf 6936741474914936373286) (lf 1368227)) (node (lf 16980091067) (lf 9298059816646293913624) (lf 9002956974950468698186) (lf 16980091067)) (node (lf 68725718556701) (lf 9298059828740921819182) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13624500363) (lf 3277077) (lf 738667310071709708) (lf 13624500363)) (node (lf 92919873962120) (lf 13086851116) (lf 7305739408983605051434) (lf 92919873962120)) (node (lf 98531217821732469624815622) (lf 900805692481929244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7600959383852160712768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525703317) (lf 3522875) (lf 9396092940) (lf 117108525703317)) (node (lf 1369129474381430824) (lf 1008913531397734458) (lf 1098986069003108400) (lf 1369129474381430824)) (node (lf 59928820162573) (lf 7600959370658021179432) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554371817700) (lf 8265096221399022469198) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 33537319477269) (lf 3473761) (lf 6936723459416915230756) (lf 33537319477269)) (node (lf 35737953558553) (lf 1135043458626453624) (lf 7305793462074738245692) (lf 35737953558553)) (node (lf 12544200348022960848916) (lf 954868679756480556) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130775) (lf 14966784056) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221666949) (lf 2023663) (lf 8117396129536604045320) (lf 13221666949)) (node (lf 30239321546759) (lf 837759151358033948) (lf 7231952430489609371686) (lf 30239321546759)) (node (lf 35738222010417) (lf 6862945485923151052828) (lf 134154512400466) (lf 35738222010417)) (node (lf 1135030266232520860) (lf 8265105211006091182126) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 5301723143) (lf 3473695) (lf 8117333081340843999244) (lf 5301723143)) (node (lf 1053937981793255562) (lf 878301994572759086) (lf 8707746001783609655338) (lf 1053937981793255562)) (node (lf 57729796874311) (lf 783718697226567720) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 7896161332227578953792) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268893331) (lf 3342661) (lf 7748380189865518874644) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 1008913531800387648) (lf 852016) (lf 8929061901273685835922)) (node (lf 113813078204559) (lf 9150512894450206359592) (lf 113813078204559) (lf 113813078204559)) (node (lf 1949932) (lf 105013293342740) (lf 1949932) (lf 1949932))) (node (node (lf 6936696433977169445004) (lf 3195245) (lf 90165322580004) (lf 6936696433977169445004)) (node (lf 136901614297257) (lf 8264898033328603856920) (lf 103361072988220) (lf 136901614297257)) (node (lf 1098999269653250196) (lf 119852807847980) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259417144) (lf 990900776048754758) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 13356032135) (lf 2105593) (lf 107761266884616) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 878297596123529256) (lf 107763280150566) (lf 6715398561535624495238)) (node (lf 565315) (lf 927827290380140572) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 900819986133090358) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 10738565256) (lf 3375405) (lf 7231952416195958210572) (lf 10738565256)) (node (lf 33538393350157) (lf 1008901984982138926) (lf 129753781469226) (lf 33538393350157)) (node (lf 13490503816) (lf 7379481348182792060968) (lf 13490503816) (lf 13490503816)) (node (lf 57731273269289) (lf 963880277192048712) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10330428900450345598996) (lf 3490127) (lf 1098959680723877908) (lf 10330428900450345598996)) (node (lf 16443187349) (lf 117660831105100) (lf 11946229810) (lf 16443187349)) (node (lf 50033618231379) (lf 900815587817930796) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 846753702135431180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319067) (lf 3187075) (lf 846766895268331556) (lf 1319067)) (node (lf 67624059232299) (lf 6715398552731947221016) (lf 909834882237677636) (lf 67624059232299)) (node (lf 104575551798932480008470554) (lf 1135024762163740716) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 6051198663690790535176) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 747672308155727880) (lf 1204359)) (node (lf 1319065) (lf 89620398571544) (lf 90166933454884) (lf 1319065)) (node (lf 68723570860077) (lf 864774696439644184) (lf 1098987168514834502) (lf 68723570860077)) (node (lf 51133398294557) (lf 7379562416274619760686) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1138699) (lf 3408135) (lf 666609713886167052) (lf 1138699)) (node (lf 57728185999397) (lf 107214061027372) (lf 846770192460939306) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 7600896313666168111132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 8043681238323460374586) (lf 1876163) (lf 1876163))) (node (node (lf 46730922074131) (lf 3326259) (lf 9002902897670079692812) (lf 46730922074131)) (node (lf 91277957943849737030778894) (lf 878307492936286266) (lf 909830483788398640) (lf 91277957943849737030778894)) (node (lf 59928820162635) (lf 8264979106917989695528) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 981901273039798348) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537361547) (lf 3359067) (lf 9932767252) (lf 10537361547)) (node (lf 101717107957927) (lf 981902379597906006) (lf 108863999754296) (lf 101717107957927)) (node (lf 1744981) (lf 864793387331960876) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 14966620196) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630618117) (lf 1007735) (lf 828737101985349640) (lf 4630618117)) (node (lf 24741763391493) (lf 981891931351760920) (lf 801731996492890150) (lf 24741763391493)) (node (lf 139101174472861) (lf 1134990677303197720) (lf 9003002010946742485066) (lf 139101174472861)) (node (lf 139103322218715) (lf 1008901980485681198) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 42333143932939) (lf 3375385) (lf 8707601870102859120652) (lf 42333143932939)) (node (lf 1400875) (lf 116561319460908) (lf 828755796904312874) (lf 1400875)) (node (lf 127008023060679) (lf 954848888547278876) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 9298059838636526469184) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537312389) (lf 3375425) (lf 1098955282677825548) (lf 10537312389)) (node (lf 63225878470707) (lf 900825489529700416) (lf 1098987168514752560) (lf 63225878470707)) (node (lf 100344827939109294114947084) (lf 9298059825442386935848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 9298167932724164952142) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736280084) (lf 3162467) (lf 765702099828031524) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 7084252369413516525592) (lf 8117450201319434911804) (lf 66524279136281)) (node (lf 121510330785941) (lf 1116998268757737516) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 990895278490615868) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 9445859000902036996286) (lf 7305757404690416893960) (lf 2617319431)) (node (lf 56628003266567) (lf 107212853313564) (lf 8707691956389057855526) (lf 56628003266567)) (node (lf 96716463925156082222497824) (lf 7822176177757792567324) (lf 134155183489116) (lf 96716463925156082222497824)) (node (lf 794719) (lf 9150593962542034059310) (lf 794719) (lf 794719))) (node (node (lf 1433743) (lf 3195173) (lf 801717702841729036) (lf 1433743)) (node (lf 33538393350187) (lf 878307492130979886) (lf 9002902914162754109482) (lf 33538393350187)) (node (lf 44535120437257) (lf 900812289283031080) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 9298113881832055013440) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282159251) (lf 3260743) (lf 6567806583544469602324) (lf 12282159251)) (node (lf 16443187379) (lf 1135012670153392192) (lf 129749620686896) (lf 16443187379)) (node (lf 1071978770998018190) (lf 8265096200508301541416) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 666607518017028104) (lf 1990771) (lf 1990771))) (node (node (lf 8117414155484147122316) (lf 3178869) (lf 1098968476816900132) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 819738698689380376) (lf 120958896275516) (lf 16711688377)) (node (lf 12617996332616565440534) (lf 954876376337989676) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284664) (lf 1062960569982378058) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9740205152082650513412) (lf 2105537) (lf 108860778528776) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 864783498371137576) (lf 891803991053746214) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1116978477548273692) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 9150485880549023481910) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3422724115) (lf 3506477) (lf 7231970430594467725324) (lf 3422724115)) (node (lf 59927477723173) (lf 1116988376039227438) (lf 9003001993354556440618) (lf 59927477723173)) (node (lf 58829174317131) (lf 7895990182247599030312) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282128667113555558440) (lf 1135017065582264392) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122774184073) (lf 3260753) (lf 7748461254658811691028) (lf 84122774184073)) (node (lf 16443023509) (lf 136352529055820) (lf 1098976173398753330) (lf 16443023509)) (node (lf 102158438002440724053245970) (lf 963865983540641836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 945832893937762316) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269911) (lf 3416479) (lf 846766896878944292) (lf 1269911)) (node (lf 94905178124558541550665754) (lf 783709903146827800) (lf 9002920942854914785348) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 1117015860944044076) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 155653) (lf 68727732084797) (lf 6272631650169745866760) (lf 155653)) (node (lf 1318945) (lf 3383707) (lf 107763145932836) (lf 1318945)) (node (lf 102816351084699) (lf 8264925054926368129048) (lf 115461874925636) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 7822239238048180518958) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 11342520455) (lf 3219847) (lf 9127460872) (lf 11342520455)) (node (lf 57727112241189) (lf 927833893154439208) (lf 1098969576328790054) (lf 57727112241189)) (node (lf 46734412161093) (lf 7379481341585722294300) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 8265096208204882935862) (lf 827459) (lf 827459))) (node (node (lf 10403094675) (lf 3506479) (lf 8707709956493916209164) (lf 10403094675)) (node (lf 1433647) (lf 878307492667850806) (lf 846777889042399280) (lf 1433647)) (node (lf 129207314800843) (lf 7379517376979811090472) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 8265105225299742343240) (lf 7315742795) (lf 7315742795))) (node (node (lf 6789122479188201341064) (lf 3227987) (lf 103364025614356) (lf 6789122479188201341064)) (node (lf 1098981675118133396) (lf 963883583041880142) (lf 7748479288848530505784) (lf 1098981675118133396)) (node (lf 118211795902611) (lf 837769590141796396) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 882786897200971796) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597579) (lf 141304224653501) (lf 6567806576947399835656) (lf 1597579)) (node (lf 15101075617) (lf 878304192119652376) (lf 11006705700) (lf 15101075617)) (node (lf 68723570745373) (lf 8265006119719660945432) (lf 134153707094086) (lf 68723570745373)) (node (lf 68725987057749) (lf 8265006131814288850990) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 10403029131) (lf 3293449) (lf 738667307924226060) (lf 10403029131)) (node (lf 57728185999369) (lf 105557411594275) (lf 93465468076074) (lf 57728185999369)) (node (lf 43435608825863) (lf 864776895462899740) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892515) (lf 8265069188806141919290) (lf 1892515) (lf 1892515))) (node (node (lf 10182981044251920580612) (lf 3522871) (lf 9395896332) (lf 10182981044251920580612)) (node (lf 1071961176664227982) (lf 927848738104918074) (lf 1098981670956531760) (lf 1071961176664227982)) (node (lf 51132458688525) (lf 7822284270745919422504) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590572) (lf 1008923970718318668) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12550627467) (lf 3195229) (lf 9932963860) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 1117012567442522202) (lf 9002956965054864048184) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 963872580610506796) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 111057050353712) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 2105595) (lf 74773770403848) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 756694358065217564) (lf 91266444820518) (lf 10773348921001831055364)) (node (lf 516151) (lf 9298113859841822457880) (lf 15838576720) (lf 516151)) (node (lf 139103322218709) (lf 8265069182209072152622) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9887797121271134789636) (lf 3391773) (lf 765688905688498188) (lf 9887797121271134789636)) (node (lf 90068884478223274941366282) (lf 123156241842220) (lf 103365502009386) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 9150512887853136592924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1008911876090331200) (lf 7852564549) (lf 7852564549))) (node (node (lf 1677910023) (lf 3522881) (lf 738671708118220820) (lf 1677910023)) (node (lf 12550856883) (lf 927848738507571264) (lf 1098989367538040880) (lf 12550856883)) (node (lf 44535523139599) (lf 1008898681950797864) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943823) (lf 9150593984532266614870) (lf 16040943823) (lf 16040943823))) (node (node (lf 103914386186381) (lf 3424615) (lf 765702103586127908) (lf 103914386186381)) (node (lf 11511056563710617518104) (lf 6420223625954293252120) (lf 891816087292264508) (lf 11511056563710617518104)) (node (lf 121510330671253) (lf 963880277192015916) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295481) (lf 13154115652) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10134560903) (lf 8658034785) (lf 8117414143935113560072) (lf 10134560903)) (node (lf 100617059377319) (lf 1008913529384468508) (lf 846767994779959334) (lf 100617059377319)) (node (lf 141300197728441) (lf 9297915703657241051164) (lf 1099008059235991656) (lf 141300197728441)) (node (lf 1827035) (lf 864791189114060854) (lf 1827035) (lf 1827035))) (node (node (lf 9597722761) (lf 3162407) (lf 76971183046668) (lf 9597722761)) (node (lf 59926403964965) (lf 927848737299611694) (lf 11409162282) (lf 59926403964965)) (node (lf 12101532530700077023240) (lf 981877083783659560) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911047) (lf 9150566950839874437184) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 3195211) (lf 765693307493105684) (lf 7896026202252887867526)) (node (lf 16443138213) (lf 963880284506996808) (lf 846774593460338738) (lf 16443138213)) (node (lf 53331750395977) (lf 9298140890235679752232) (lf 53331750395977) (lf 53331750395977)) (node (lf 7718199347) (lf 666609717040283660) (lf 7718199347) (lf 7718199347))) (node (node (lf 778273) (lf 3252619) (lf 6936804524210208047140) (lf 778273)) (node (lf 136902151184537) (lf 927825091356885016) (lf 8707854098070271393852) (lf 136902151184537)) (node (lf 1108007568553951430) (lf 981901273039798316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 852031) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852675792889672658419804) (lf 7305649318299359805448) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 3506559) (lf 891802891542118436) (lf 4362346521)) (node (lf 9224227824150619963546) (lf 819738700165857304) (lf 129755526299716) (lf 9224227824150619963546)) (node (lf 1810525) (lf 7084387489496965791790) (lf 1810525) (lf 1810525))) (node (node (lf 13490004101) (lf 3293443) (lf 120955406614536) (lf 13490004101)) (node (lf 31338833174537) (lf 981891932425502760) (lf 11140923430) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 8264925057125391384604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 864793388137316410) (lf 942187) (lf 942187))) (node (node (lf 14161207443) (lf 3244337) (lf 8117450174931155845132) (lf 14161207443)) (node (lf 26941189316623) (lf 954870335600754742) (lf 101160438923312) (lf 26941189316623)) (node (lf 1053962173398212802) (lf 9297978760649094119464) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040960235) (lf 954876376337989708) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278472) (lf 3375445) (lf 7748524305053594992660) (lf 828750302635278472)) (node (lf 31339772796951) (lf 1117005970372755534) (lf 7453367412465659838520) (lf 31339772796951)) (node (lf 133605361377491) (lf 927841584031383596) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 1062930883168428052) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1089541) (lf 9445872513900345131228) (lf 7453250292487068925960) (lf 1089541)) (node (lf 352291) (lf 900827138058944536) (lf 1062939679261524004) (lf 352291)) (node (lf 106115557187741) (lf 7600959361861928157208) (lf 1062960569982255178) (lf 106115557187741)) (node (lf 68725987057693) (lf 7600959373956556062766) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 13624270987) (lf 3178773) (lf 7231862344203410636812) (lf 13624270987)) (node (lf 101716168319113) (lf 109962102112300) (lf 801734199140040746) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 8265006121918684200988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 9150593969139103825978) (lf 1990851) (lf 1990851))) (node (node (lf 10537312403) (lf 3440955) (lf 1098955282677628940) (lf 10537312403)) (node (lf 35737416605737) (lf 981886984287633466) (lf 13153894448) (lf 35737416605737)) (node (lf 44535388872717) (lf 9150449844055423057960) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944442740780) (lf 1117015860944044108) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 15944730714125) (lf 3375457) (lf 6272640672762163413028) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 1135030262339436640) (lf 134152767569976) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 900825483422728236) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896983) (lf 12348547128) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074117765) (lf 2105535) (lf 97865662087176) (lf 11074117765)) (node (lf 1026913085091496068) (lf 783715955829489692) (lf 801732000116785190) (lf 1026913085091496068)) (node (lf 1564855) (lf 756690502258327580) (lf 120960372670546) (lf 1564855)) (node (lf 1135030266232520916) (lf 9150539919346505515054) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 1171471) (lf 3359007) (lf 7453250294686092181516) (lf 1171471)) (node (lf 129205167055019) (lf 138549404860460) (lf 882798990822244394) (lf 129205167055019)) (node (lf 44535120453701) (lf 9298140883638609985564) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 8265069192104676802624) (lf 15906676933) (lf 15906676933))) (node (node (lf 5838659591) (lf 3227973) (lf 6789149498030877360148) (lf 5838659591)) (node (lf 16308986035) (lf 981891934036115520) (lf 134148203872304) (lf 16308986035)) (node (lf 100949364644900102929465358) (lf 7896134297435675148328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 9298276025712291807322) (lf 16040714415) (lf 16040714415))) (node (node (lf 121506572181645) (lf 3309929) (lf 846766893926055972) (lf 121506572181645)) (node (lf 16711622839) (lf 756688305382555672) (lf 909830485801779260) (lf 16711622839)) (node (lf 1098999269653364884) (lf 113254932774956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515496) (lf 945864779774967878) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 13355835527) (lf 2105597) (lf 7305793433487435923464) (lf 13355835527)) (node (lf 127005875314855) (lf 92369915838504) (lf 7453367402570055188518) (lf 127005875314855)) (node (lf 1153027620231151776) (lf 864776894657429532) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12987084341976450695248) (lf 8265006136212335362102) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9530605704) (lf 3195179) (lf 1098955282677366796) (lf 9530605704)) (node (lf 33538393350181) (lf 963877534318641198) (lf 115460130095146) (lf 33538393350181)) (node (lf 110514207752328) (lf 6715398561528040243240) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 9298276011418640646208) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 3408207) (lf 81369229557780) (lf 31337759285257)) (node (lf 16443220153) (lf 113262784528460) (lf 11946033202) (lf 16443220153)) (node (lf 1513262256791076940) (lf 819750793317302316) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662515) (lf 76972189679628) (lf 16443662515) (lf 16443662515))) (node (node (lf 188431) (lf 3473785) (lf 9002839860469435924516) (lf 188431)) (node (lf 33539064487979) (lf 1008889885857513496) (lf 108864805060676) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 981902372551442476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 16375513183) (lf 8255332443) (lf 8255332443))))) (node (node (node (node (lf 1335429) (lf 114852565098911132447113276) (lf 738665112659066888) (lf 1335429)) (node (lf 1319069) (lf 123158389325859) (lf 111061680865316) (lf 1319069)) (node (lf 35738222026781) (lf 7084387477402337886232) (lf 1062957271447568452) (lf 35738222026781)) (node (lf 53332555816989) (lf 7822257252446690033710) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 13490266249) (lf 3416479) (lf 8707854069482969071624) (lf 13490266249)) (node (lf 26940786647049) (lf 1134999476013858856) (lf 1098969576328986662) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 7084387479601361141788) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892581) (lf 9298023806540972556346) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3195187) (lf 891789697402585100) (lf 7748434236364146507923)) (node (lf 91276186993368266130636814) (lf 1116999922186387510) (lf 1098979471933243440) (lf 91276186993368266130636814)) (node (lf 8634058124478159274122) (lf 7600896320263237877800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1117005965339246668) (lf 16040943819) (lf 16040943819))) (node (node (lf 6107144219) (lf 3408215) (lf 8117477200926966628372) (lf 6107144219)) (node (lf 93696104730989123407855654) (lf 1008922877850550356) (lf 882806689014251576) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 1008906378532012076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 945846088077295652) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630585349) (lf 1056887) (lf 765686710423339016) (lf 4630585349)) (node (lf 1400995) (lf 954870333587488792) (lf 93469628776486) (lf 1400995)) (node (lf 139100906021021) (lf 927825091357147160) (lf 120959835799626) (lf 139100906021021)) (node (lf 68725718491165) (lf 927837185985052718) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 90169349013516) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 113260637044780) (lf 828755795293700138) (lf 828755251310133384)) (node (lf 118211393167559) (lf 8043681221830785957916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 7822320312737077985344) (lf 1876069) (lf 1876069))) (node (node (lf 10268876933) (lf 3178813) (lf 129751768203276) (lf 10268876933)) (node (lf 1369129474381414440) (lf 1116999922454822970) (lf 108857020432432) (lf 1369129474381414440)) (node (lf 51132458639373) (lf 7822320299542938452008) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 8265105228598277226574) (lf 1957999) (lf 1957999))) (node (node (lf 33537050976269) (lf 3490145) (lf 747687703466000420) (lf 33537050976269)) (node (lf 66524816023607) (lf 6198808653873847435288) (lf 7453367414664683094076) (lf 66524816023607)) (node (lf 12544308434414017740820) (lf 963875879145439276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 1062950674377728056) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221798021) (lf 2023615) (lf 828737105206640648) (lf 13221798021)) (node (lf 56628540153895) (lf 878304192388087836) (lf 828753596270444582) (lf 56628540153895)) (node (lf 35738221944865) (lf 7084306414808068325404) (lf 8707854110164899299410) (lf 35738221944865)) (node (lf 1135028616763703452) (lf 8265123225404600696878) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 5301985295) (lf 3490079) (lf 765688909446594572) (lf 5301985295)) (node (lf 1053944578863022218) (lf 837765199141748782) (lf 9002893906963499352106) (lf 1053944578863022218)) (node (lf 44535120453641) (lf 819747494782402600) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 8043735284817523802176) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893319) (lf 3162439) (lf 91269397528596) (lf 10268893319)) (node (lf 12685090995) (lf 1116998271643877440) (lf 15838576688) (lf 12685090995)) (node (lf 1071978770998051014) (lf 9298086847040151207976) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181819116) (lf 105014367084580) (lf 17181819116) (lf 17181819116))) (node (node (lf 8117288054694580748428) (lf 3244397) (lf 11006246948) (lf 8117288054694580748428)) (node (lf 136901614297241) (lf 9150341748868272947224) (lf 1062952873400860732) (lf 136901614297241)) (node (lf 1761367) (lf 123151745384492) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 1062958370959122502) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1122313) (lf 17249018081) (lf 882780300735184904) (lf 1122313)) (node (lf 8486322024707362447522) (lf 878301994170105896) (lf 882796793409601574) (lf 8486322024707362447522)) (node (lf 581699) (lf 954848888547016732) (lf 581699) (lf 581699)) (node (lf 12987084341976450596896) (lf 7822320307239519846454) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1204243) (lf 3391789) (lf 7305739392490930634764) (lf 1204243)) (node (lf 59927477755949) (lf 1008901980485607470) (lf 134151828045866) (lf 59927477755949)) (node (lf 13490487432) (lf 783718699239850024) (lf 13490487432) (lf 13490487432)) (node (lf 66527500509225) (lf 981894675969966152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330428896601853558792) (lf 3178833) (lf 97866467393556) (lf 10330428896601853558792)) (node (lf 12684927125) (lf 119857706909772) (lf 129754318340146) (lf 12684927125)) (node (lf 63228026216531) (lf 95662612267052) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 882782499154460684) (lf 2007157) (lf 2007157))) (node (node (lf 1319063) (lf 3219847) (lf 7748479277853414228004) (lf 1319063)) (node (lf 32439015923739) (lf 6862972505321892069400) (lf 111063828348996) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1008926169741606956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 6272559592575707807752) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335431) (lf 139105067180221) (lf 6936723444023752441864) (lf 1335431)) (node (lf 12953329817) (lf 107212584615960) (lf 1062939679261327396) (lf 12953329817)) (node (lf 68723570860061) (lf 7600923333064909127704) (lf 115462009143366) (lf 68723570860061)) (node (lf 68725718605901) (lf 864786791067549742) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 2885787659) (lf 3457287) (lf 81373255860236) (lf 2885787659)) (node (lf 57727112224777) (lf 100066497314860) (lf 891806189405732906) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 8264979100320919928860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 8265042167208377647162) (lf 1876131) (lf 1876131))) (node (node (lf 15944596496389) (lf 3359031) (lf 909804095912099852) (lf 15944596496389)) (node (lf 96218744414351) (lf 900827140340645946) (lf 103359462211632) (lf 96218744414351)) (node (lf 44535388921869) (lf 9150422822457658785832) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 1008922871206674508) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550643867) (lf 3391835) (lf 990873288056635412) (lf 12550643867)) (node (lf 101717107957911) (lf 1008923975214694486) (lf 111063023042616) (lf 101717107957911)) (node (lf 51132995625029) (lf 900822184887795756) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 990882084351082532) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 1007727) (lf 846751500763267080) (lf 2483200005)) (node (lf 55528357437477) (lf 1008913529116033048) (lf 828753594659766310) (lf 55528357437477)) (node (lf 16980091037) (lf 8265069170114444247064) (lf 14093533264) (lf 16980091037)) (node (lf 123709890977949) (lf 1116988373153185838) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 42334217805837) (lf 3408153) (lf 9002749775282748817420) (lf 42334217805837)) (node (lf 32438747504683) (lf 117658683621420) (lf 7231970447087142141994) (lf 32438747504683)) (node (lf 118210990497927) (lf 981870486714155036) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 927847081589702720) (lf 7047258149) (lf 7047258149))) (node (node (lf 14295474325) (lf 3408193) (lf 9003074034455920082956) (lf 14295474325)) (node (lf 11289668611578869858322) (lf 900827140743299136) (lf 111056043720752) (lf 11289668611578869858322)) (node (lf 100344827939107644646129676) (lf 927833887450169384) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958123) (lf 8265105231896812109908) (lf 1958123) (lf 1958123))) (node (node (lf 85837127663781805736280076) (lf 3195235) (lf 6789167521225479897124) (lf 85837127663781805736280076)) (node (lf 35737953443865) (lf 702645109854011416) (lf 882808888037507132) (lf 35737953443865)) (node (lf 134704470319301) (lf 1135012667535654956) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 1062952873400983612) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 2105473) (lf 7453331357280361742344) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 927848736091652124) (lf 9002839861568947552294) (lf 88858040197222780681601030)) (node (lf 96718788228421268288241712) (lf 7895963154052764991516) (lf 15838576744) (lf 96718788228421268288241712)) (node (lf 778331) (lf 9298167915131978907694) (lf 778331) (lf 778331))) (node (node (lf 1695887) (lf 3227941) (lf 828739301008605196) (lf 1695887)) (node (lf 26941055131661) (lf 900827139535339566) (lf 909820588586516522) (lf 26941055131661)) (node (lf 57729259970569) (lf 92364077367336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 8265105220901695832128) (lf 7047274535) (lf 7047274535))) (node (node (lf 14429642899) (lf 3342663) (lf 6936741465019331723284) (lf 14429642899)) (node (lf 12685041829) (lf 1135014321366990912) (lf 6936804531906789441586) (lf 12685041829)) (node (lf 8781650092016033906830) (lf 9298113868637915480104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 738665112055087112) (lf 8255348851) (lf 8255348851))) (node (node (lf 8117414157133615890572) (lf 3195253) (lf 7231925407792333471780) (lf 8117414157133615890572)) (node (lf 12416524441) (lf 837753097467297816) (lf 12617318460) (lf 12416524441)) (node (lf 12618104422856248672278) (lf 1008919572671741996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437688) (lf 14093639762) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 79791760605869319544422404) (lf 17248821441) (lf 891787499989942280) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 864783491928686632) (lf 111061815083046) (lf 1384489)) (node (lf 1630403) (lf 1134992876326191132) (lf 1630403) (lf 1630403)) (node (lf 140752589668512) (lf 954863182198439990) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 5570207763) (lf 3359023) (lf 846753701128798220) (lf 5570207763)) (node (lf 59926403915789) (lf 1116988373153112110) (lf 1062942977796407338) (lf 59926403915789)) (node (lf 99740291233317385855918146) (lf 8264925063722461151272) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751456828358694338600) (lf 8265069196502723313736) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 101715094462601) (lf 3293521) (lf 101165002326036) (lf 101715094462601)) (node (lf 846777896962130068) (lf 138549404860492) (lf 7231970454783723536440) (lf 846777896962130068)) (node (lf 102158438020455122562727954) (lf 981880382318559276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 9396019212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1269903) (lf 3441021) (lf 8707709969688055742500) (lf 1269903)) (node (lf 94905178124558541550600218) (lf 7600842268271616311320) (lf 13153992772) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1135030259721961516) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 7453151213295266594824) (lf 16846250203) (lf 16846250203)))))) (node (node (node (node (node (lf 286725) (lf 70926889558125) (lf 738665108900970504) (lf 286725)) (node (lf 2214830105) (lf 3408255) (lf 882795693897973796) (lf 2214830105)) (node (lf 7010609527555859234970) (lf 9150368770466037219352) (lf 8117513256112264724548) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 8264961095818015064110) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13490004103) (lf 3252619) (lf 74773770665992) (lf 13490004103)) (node (lf 31339370061863) (lf 927848736896958504) (lf 115459861659686) (lf 31339370061863)) (node (lf 42336097181701) (lf 783712102170083356) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 8265105215404137693238) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3522863) (lf 7453367388276404027404) (lf 12013707411)) (node (lf 26941189349415) (lf 900827140072210486) (lf 882806686598234160) (lf 26941189349415)) (node (lf 120410416439435) (lf 819747496258879528) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 8265123239698251857992) (lf 7315742763) (lf 7315742763))) (node (node (lf 720660063086346376) (lf 3277139) (lf 846758100785922068) (lf 720660063086346376)) (node (lf 1098981675520786580) (lf 981897981551394894) (lf 103366441533496) (lf 1098981675520786580)) (node (lf 133605361361107) (lf 864791188308672556) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 909808494965243924) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1335443) (lf 139104664527069) (lf 6789167505832317108232) (lf 1335443)) (node (lf 1335331) (lf 864780748853870616) (lf 129753378816036) (lf 1335331)) (node (lf 11658900734477227884572) (lf 9150449835259330035736) (lf 1098987168515031110) (lf 11658900734477227884572)) (node (lf 53332555767837) (lf 9150449847353957941294) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 11476770955) (lf 3326217) (lf 6567779557548658819084) (lf 11476770955)) (node (lf 101716168335525) (lf 105564055535660) (lf 1062942977795948586) (lf 101716168335525)) (node (lf 56630687899719) (lf 7600923335263932383260) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 9150512904345811009594) (lf 1990891) (lf 1990891))) (node (node (lf 10182981046450943836164) (lf 3277113) (lf 990868890010124300) (lf 10182981046450943836164)) (node (lf 26941189365801) (lf 954865386523361338) (lf 891820483057057840) (lf 26941189365801)) (node (lf 59928551710733) (lf 7896071247040891846696) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 1008926169741606988) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14698111115) (lf 3244381) (lf 134150351650836) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 1135026963804553306) (lf 120958627840056) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 1008908577555300396) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 115455096930352) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074084997) (lf 2105591) (lf 1062924286098276360) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 878294296783290396) (lf 1098969576328527910) (lf 10773348923200854310916)) (node (lf 516143) (lf 8265105198911463276568) (lf 16375513168) (lf 516143)) (node (lf 123709890928797) (lf 9150512897748741242926) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 10537246859) (lf 3440925) (lf 6789167508031340363788) (lf 10537246859)) (node (lf 90068884532266470469812234) (lf 123158389325868) (lf 846770195413827626) (lf 90068884532266470469812234)) (node (lf 8486466154191170060422) (lf 9150539909450900865052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1116998268757835840) (lf 7852564517) (lf 7852564517))) (node (node (lf 3691192343) (lf 3547567) (lf 90169885884436) (lf 3691192343)) (node (lf 12282388627) (lf 954870336271843392) (lf 655408) (lf 12282388627)) (node (lf 61028331806735) (lf 1116985074618302504) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943791) (lf 9298167937122211463254) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506572230797) (lf 3178857) (lf 8707628904894762926116) (lf 121506572230797)) (node (lf 12953526455) (lf 6715371531134182948888) (lf 7748542341442337062972) (lf 12953526455)) (node (lf 134704470204565) (lf 1008916274136809516) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122617) (lf 990899676537126980) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11208302727) (lf 8658034753) (lf 846751503716155400) (lf 11208302727)) (node (lf 96218610196615) (lf 1116999920441557020) (lf 103365233573926) (lf 96218610196615)) (node (lf 869299194305118368) (lf 783712100156801052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827031) (lf 7600923349557583544374) (lf 1827031) (lf 1827031))) (node (node (lf 10805682313) (lf 3211559) (lf 9395634188) (lf 10805682313)) (node (lf 33538124898317) (lf 954858789453594670) (lf 93465468338218) (lf 33538124898317)) (node (lf 12101532530700077006856) (lf 1008898681950535720) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911015) (lf 9298140903429819285568) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253401) (lf 3391821) (lf 9002776801278559600660) (lf 1253401)) (node (lf 16443138197) (lf 981894683016511560) (lf 882803388868755506) (lf 16443138197)) (node (lf 12396644407632502292552) (lf 9150593959243499175976) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577896691) (lf 738667311078342668) (lf 16577896691) (lf 16577896691))) (node (node (lf 221207) (lf 3375481) (lf 7231952429390097743908) (lf 221207)) (node (lf 136901614182553) (lf 954846689523761176) (lf 1062952873401057340) (lf 136901614182553)) (node (lf 999917328870719638) (lf 1008922871206674476) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 852063) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1106053) (lf 114852675792889672658419772) (lf 7453223270889304653832) (lf 1106053)) (node (lf 6509830169) (lf 3539327) (lf 108862657576996) (lf 6509830169)) (node (lf 9224227823600260169882) (lf 7822239225953552613400) (lf 134153572876356) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 7379535394676855488558) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 110511187370117) (lf 3318163) (lf 9127657480) (lf 110511187370117)) (node (lf 57728185999399) (lf 1008898686447255592) (lf 129753513033766) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 9150368772665060474908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 7822284280641524072506) (lf 942147) (lf 942147))) (node (node (lf 12013756563) (lf 3309873) (lf 882782499758440460) (lf 12013756563)) (node (lf 25841409253391) (lf 963877534855512118) (lf 12348489776) (lf 25841409253391)) (node (lf 981897982089117834) (lf 7084387486198430908456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846266603) (lf 963883575726948428) (lf 16846266603) (lf 16846266603))) (node (node (lf 828750302635262088) (lf 3391829) (lf 108861583835156) (lf 828750302635262088)) (node (lf 31339772698647) (lf 1135020368882270286) (lf 882806687403638840) (lf 31339772698647)) (node (lf 120410953375891) (lf 954863182198259756) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662549) (lf 105014366699556) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 9445872513900345131196) (lf 765686708812726280) (lf 872488965)) (node (lf 417827) (lf 89620398833688) (lf 1098968476817358884) (lf 417827)) (node (lf 139101174472891) (lf 7822320290746845429784) (lf 115462277578826) (lf 139101174472891)) (node (lf 68725718556749) (lf 8265042160611307880494) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11476885643) (lf 3195157) (lf 7305649320498383061004) (lf 11476885643)) (node (lf 828755251310133384) (lf 109964249595948) (lf 6936804527508742930474) (lf 828755251310133384)) (node (lf 98530627489893313900199942) (lf 9150449837458353291292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 9298167921729048674362) (lf 1990819) (lf 1990819))) (node (node (lf 14295408787) (lf 3473723) (lf 115458116829196) (lf 14295408787)) (node (lf 11215908654132681343016) (lf 981891933633462330) (lf 990899676335603760) (lf 11215908654132681343016)) (node (lf 59929625501773) (lf 9298023796645367906344) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484331) (lf 1135030259721961548) (lf 16980484331) (lf 16980484331))) (node (node (lf 33537051025429) (lf 3408225) (lf 747687701318516772) (lf 33537051025429)) (node (lf 1515577) (lf 1135030264486920288) (lf 1062950674377801784) (lf 1515577)) (node (lf 64327135043605) (lf 105558217064492) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 12819300408) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 2056439) (lf 801715507442368520) (lf 13221601413)) (node (lf 1368103) (lf 878297595318222876) (lf 9002812839971183280166) (lf 1368103)) (node (lf 1564847) (lf 6420223628153316507676) (lf 14093713490) (lf 1564847)) (node (lf 1008927827197329564) (lf 9298113871936450363438) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 5301723147) (lf 3408159) (lf 765688907835981836) (lf 5301723147)) (node (lf 837765199679471754) (lf 138551552344108) (lf 107763548586026) (lf 837765199679471754)) (node (lf 57729259987013) (lf 9150593952646429409308) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 9150512907644345892928) (lf 15906676901) (lf 15906676901))) (node (node (lf 5838921751) (lf 3260741) (lf 6936723450620822208532) (lf 5838921751)) (node (lf 102816619585683) (lf 1008911880586788928) (lf 14093533232) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 8043708250025619996712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181819116) (lf 9298276029010826690656) (lf 17181819116) (lf 17181819116))) (node (node (lf 121508719730837) (lf 3342697) (lf 882795691481890852) (lf 121508719730837)) (node (lf 106115288719529) (lf 7600815246673852039192) (lf 12617121852) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 116553870311468) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 13288333382) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11208417415) (lf 17249050849) (lf 7453367386077380771848) (lf 11208417415)) (node (lf 100617059360903) (lf 107213658357800) (lf 882796791798988838) (lf 100617059360903)) (node (lf 1153027620231119008) (lf 900805692213264412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600452128) (lf 9150449851752004452406) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10738581644) (lf 3260715) (lf 97865930522636) (lf 10738581644)) (node (lf 26941055082509) (lf 981880387217866798) (lf 120957688315946) (lf 26941055082509)) (node (lf 110514207752328) (lf 6862972514117985091624) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500755017) (lf 927851479636213832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84626873552489231146975240) (lf 3440975) (lf 9932505108) (lf 84626873552489231146975240)) (node (lf 12416491669) (lf 116561319460940) (lf 97863514849330) (lf 12416491669)) (node (lf 1513262256791076936) (lf 837765192095219756) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16577880275) (lf 801717705861644300) (lf 16577880275) (lf 16577880275))) (node (node (lf 778263) (lf 3506553) (lf 7231970443788607258660) (lf 778263)) (node (lf 33539064487963) (lf 1116976278525018136) (lf 891820485338775620) (lf 33539064487963)) (node (lf 1794139) (lf 1008923970718318636) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 1062970465587028060) (lf 8255266907) (lf 8255266907))))) (node (node (node (node (lf 1597573) (lf 114852675792886373586534460) (lf 8707601867903835865096) (lf 1597573)) (node (lf 12953329821) (lf 878287699444989976) (lf 11006509092) (lf 12953329821)) (node (lf 68723839311931) (lf 7822257240352062128152) (lf 1098986069003403332) (lf 68723839311931)) (node (lf 51133398294605) (lf 8264979110216524578862) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 110512261243017) (lf 3449251) (lf 1062924286098735112) (lf 110512261243017)) (node (lf 57727649128485) (lf 1135014319756378152) (lf 9003074048749571244070) (lf 57727649128485)) (node (lf 954873085387358340) (lf 7379535384781250838556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925349) (lf 900822185156345914) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3277107) (lf 108861046964236) (lf 1220629)) (node (lf 91277957943850287122169870) (lf 1135007172595253302) (lf 882808885621522480) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 7822257249148155150376) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 1135020364117164108) (lf 16040943787) (lf 16040943787))) (node (node (lf 6107389979) (lf 3424599) (lf 9002920916466635718676) (lf 6107389979)) (node (lf 93696104730989123407855638) (lf 1117009268907638868) (lf 9002893914660080746552) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 1116992771199516716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 11006369828) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1409392645) (lf 1056879) (lf 8707628889501600137224) (lf 1409392645)) (node (lf 1466531) (lf 963859940656201752) (lf 765703203097755686) (lf 1466531)) (node (lf 12953559197) (lf 1008889885857775640) (lf 13556842570) (lf 12953559197)) (node (lf 105181121531399715726983244) (lf 954858784151928878) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 1155085) (lf 3326229) (lf 8117306059743079727116) (lf 1155085)) (node (lf 101166412513416) (lf 113262784528428) (lf 101166478721066) (lf 101166412513416)) (node (lf 127007486189767) (lf 9150485866255372320796) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 8265042170506912530496) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235077) (lf 3244349) (lf 134149814779916) (lf 117108257235077)) (node (lf 1466419) (lf 1135009371618508858) (lf 13288128560) (lf 1466419)) (node (lf 59928551661581) (lf 8265042157312772997160) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 8265123242996786741326) (lf 7449960495) (lf 7449960495))) (node (node (lf 51129237020685) (lf 3514795) (lf 91270471270436) (lf 51129237020685)) (node (lf 31339772715033) (lf 702645107706527768) (lf 882808886426894396) (lf 31339772715033)) (node (lf 121510330785989) (lf 981890277923356716) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 103360469008444) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 1958111) (lf 8707691939896383438856) (lf 1105927)) (node (lf 56627600613383) (lf 864780749122306076) (lf 101166210285606) (lf 56627600613383)) (node (lf 35737953509409) (lf 7379454319987958022172) (lf 1098993765584797778) (lf 35737953509409)) (node (lf 1135030266232471708) (lf 9150566940944269787182) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1171595) (lf 3522847) (lf 8707628891700623392780) (lf 1171595)) (node (lf 8633913991695749628042) (lf 878304193596047406) (lf 891806190077001770) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 837761893560320040) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008066820014244) (lf 8265096213702441074752) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12282175639) (lf 3211591) (lf 747678908983590932) (lf 12282175639)) (node (lf 12416606373) (lf 1116998268757762112) (lf 16375513136) (lf 12416606373)) (node (lf 999912930287337614) (lf 7896161319033439420456) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2097390) (lf 129755190755423) (lf 2097390) (lf 2097390))) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 90166933192740) (lf 8117414157133615939732)) (node (lf 12953526441) (lf 9297915701458217795608) (lf 115461338054716) (lf 12953526441)) (node (lf 47834326425623) (lf 136347495530540) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 13556768842) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 40134926082057) (lf 17249018049) (lf 7453376393276635529224) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 837761900606865448) (lf 8707745999584586399782) (lf 8486285992611741450374)) (node (lf 614467) (lf 963856087935975452) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 7896107283534492270646) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1543675923) (lf 3440941) (lf 101164465455116) (lf 1543675923)) (node (lf 59926672416781) (lf 1008913530592428078) (lf 990885383489945642) (lf 59926672416781)) (node (lf 1663051) (lf 7600842277067709333544) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 1008916274136842312) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10330428900450345598984) (lf 3211601) (lf 6936804515414115024916) (lf 10330428900450345598984)) (node (lf 16443220133) (lf 119859854393420) (lf 134152364916786) (lf 16443220133)) (node (lf 50033618214931) (lf 927837185984806956) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 891789698409218060) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319055) (lf 3375485) (lf 103365099356196) (lf 1319055)) (node (lf 67623924949035) (lf 7084333434206809341976) (lf 8117477227315245695044) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 1117012562409111596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 6567707497755597504520) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597575) (lf 141304224719085) (lf 747672310303211528) (lf 1597575)) (node (lf 15100813465) (lf 783715955561054232) (lf 1098968476817162276) (lf 15100813465)) (node (lf 35738221912093) (lf 7822284261949826400280) (lf 8117513257211776352326) (lf 35738221912093)) (node (lf 51133398229021) (lf 7600923345159537033262) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 5033271307) (lf 3178761) (lf 666609717644263436) (lf 5033271307)) (node (lf 31339370061833) (lf 107214597963820) (lf 93463857463338) (lf 31339370061833)) (node (lf 1630279) (lf 9150422815860589019164) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 9298059835337991585850) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3424567) (lf 111060070252556) (lf 46731190542357)) (node (lf 855780147877691534) (lf 102265520750650) (lf 12616958000) (lf 855780147877691534)) (node (lf 51132458688581) (lf 7379562412976084877352) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 1117009263874179148) (lf 1941613) (lf 1941613))) (node (node (lf 14698127515) (lf 3473755) (lf 81370840432660) (lf 14698127515)) (node (lf 101717107859607) (lf 1008923977362178134) (lf 12348686392) (lf 101717107859607)) (node (lf 64327672045651) (lf 102259682132012) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 105014769352746) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630683653) (lf 1007711) (lf 882780298319101960) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 1116999920173121560) (lf 846767993437683750) (lf 10773096719422698307588)) (node (lf 1135012671898730652) (lf 9298086838244058185752) (lf 1098993765584617552) (lf 1135012671898730652)) (node (lf 139103053766869) (lf 1135002771931103278) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9887797121270128132100) (lf 3424537) (lf 91268860657676) (lf 9887797121270128132100)) (node (lf 58827026571307) (lf 117660831105068) (lf 7305757423382114566186) (lf 58827026571307)) (node (lf 127008023109831) (lf 1116978477548535836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 954868679756578880) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822122132367603810436) (lf 3440961) (lf 6789140490831622602772) (lf 7822122132367603810436)) (node (lf 11289920815357227327522) (lf 105564055633984) (lf 13556596784) (lf 11289920815357227327522)) (node (lf 100344827939109294114897932) (lf 954855485617045544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 9150593983432754987092) (lf 1958119) (lf 1958119))) (node (node (lf 85837127663780156267462668) (lf 3260771) (lf 6936741473815424745508) (lf 85837127663780156267462668)) (node (lf 66524816023593) (lf 8264843990133075312664) (lf 9002893916859104002108) (lf 66524816023593)) (node (lf 117112149942421) (lf 109956263641132) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 891820484734795844) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4765048839) (lf 8658067577) (lf 846751502105542664) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 954870333855924252) (lf 7231970444888118886438) (lf 88859811120685952419553314)) (node (lf 96718788228421268288241696) (lf 8043537106642709839900) (lf 16375513192) (lf 96718788228421268288241696)) (node (lf 778327) (lf 9298276001523035996206) (lf 778327) (lf 778327))) (node (node (lf 11745222795) (lf 3260709) (lf 846753699786522636) (lf 11745222795)) (node (lf 59926672416811) (lf 95668450983982) (lf 111062083518506) (lf 59926672416811)) (node (lf 57729796874249) (lf 927833887449907240) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 9150548936441364922432) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159239) (lf 3424585) (lf 7453250299084138692628) (lf 12282159239)) (node (lf 12685041813) (lf 109964249628744) (lf 101167015591986) (lf 12685041813)) (node (lf 44535523156041) (lf 8265105207707556298792) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679251) (lf 74773166424072) (lf 7852679251) (lf 7852679251))) (node (node (lf 270363) (lf 3277173) (lf 801730898994544676) (lf 270363)) (node (lf 16711622825) (lf 864774695634173976) (lf 129754989428796) (lf 16711622825)) (node (lf 12618104422856248573974) (lf 1117005965339246636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477880) (lf 990907373118521426) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 9740205152083657170950) (lf 3162371) (lf 8707754990291166740488) (lf 9740205152083657170950)) (node (lf 26940786663461) (lf 878307491728326696) (lf 9002920926362240368678) (lf 26940786663461)) (node (lf 1663171) (lf 6715398554930970476572) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1116992771199696950) (lf 843877) (lf 843877))) (node (node (lf 5570256915) (lf 3408175) (lf 7748479264659274694668) (lf 5570256915)) (node (lf 59927477723149) (lf 1116999921649516590) (lf 1098971775352242218) (lf 59927477723149)) (node (lf 99739700883462732043010058) (lf 9150368779262130241576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 9150512912042392404040) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 88520954912905) (lf 3342673) (lf 828743702276407316) (lf 88520954912905)) (node (lf 1098981675520901284) (lf 138546787221571) (lf 7305757431078695960632) (lf 1098981675520901284)) (node (lf 102158438020456222074355730) (lf 1008901980485435436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 990868890211549196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237135) (lf 3506557) (lf 9002857874867945439268) (lf 1237135)) (node (lf 103916399648939) (lf 7822203197156533583896) (lf 107759119499332) (lf 103916399648939)) (node (lf 138003407855819) (lf 1135043453861691436) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 81372987424776) (lf 16846250171) (lf 16846250171)))))))
set_option maxRecDepth 524288 in
private def p36838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc4018809270e4e9c2e281cf0ca953cea8e94f1275a1a6c34b952111b222044c094f30086011487b917d0a4614d42d7939d274e532c28954f3aa42238444789512a0a47a4020847311da53c49d686b50d3a1a6c015951722fa16bca79848caa2f03d4470888f12a22364440898108e653c49d686b5020e04249af93a30ec2168c2bd848d0baa545aa90d50523d2010411486b529f95476a8291e9008211cc11494f1275a1ad4a8e804522fa548444a551daa0a47a4020822911da53c49d686b50d3a1a6c015951d2a43254444788e129f9547e11482e1048d54762398895091e45f42d181092745546e38382eb0e4d54664058680aa2f1a6c34a84cb099e5436263939aaa0b1b3c3a9550385aa4ada4e9c0e701ca0412476d5032a024eac4e9938711da1b549c9803f293f0dd48be48edaa0654049d589d3270e1a7434b8faf1f6647a401c90f711da4adca8c82d491db540c8f4806724ae0a14a8093ab045601a49cd86db00ae4c3c18388ed293d540636786cd23d201049c949d380ce495c4e9828b261d274e35a94f1275a015c033925700d24e6c36d801b2a06274c95b950523d21b549c984cf2a0222044e386faaa030ba4383800304561a7434c9500aa0b0ba43838003045653c49d686b50d3a1a64142824111b22204a80c8e511d6244c13182c7000e0e241f5835326bd274ea81806724ae08ac35a89d323d20a1402093930d9a4eaca8082fb0481274e033925700d24e6ca7893ad0d3a1a5c36a86cf27264eac26782d3060a274aa81c06724ae01a49cd94f1275a1a7434b8faf1f66540ca849393099e54148f486cf2756543495b951721ee0b4c16a83052a324e1c4e9d30f0516274aa8cc06500c6039c2008202aa2f540c03392572a124e4ca8291e90d9e4eac034939b099e1b6c23a80570d6a14dc24589491102255425885412a2e0bdc98755178d9e4eac29b822b29e24eb434d86972a261c14288939caa271ad42458949110226ec36793ab0d26544c3b0880b26be54561ae9386aa27122c3959511929a543e4f289d4aa1b540c03392572a124e4ca8291e90d9e4eac034939b099e542c033925700361a7434d947f010e4c3c1458cdaaa170b7c987550580ce495c11586b52a09542611586b50daa47a4a82c2850489540e034939b00ae006ca8193932a0a541e36a91e8aa0b015c034939b11b22204472806724ae08ac36d828504c2540495b8307261d540e470888f12a2236444089550db611d4a7893ad0d6a1a6c34c84cf096612342ea859b0b46165c9d155018d2e1a74034939b0db6019c92b88d91102239402b822b050a098418282d2a9f7202c3c154f18d964eaca7886d323d21b449c980410d6a53ec36991e90d964eaca7fc2f1261d53f6a7c8244a9f7090ca7cc297261d53de290853729eb4e7405490f6a9e3238444789510da647a43689393008211cc35a94f529e2122aa7ac6d129be4e4aa79c4d9273d53c6295939ea9db53b42d685a729df4e9c2fd93a2a9db261c4ef94cb0f0620249d354eb85fa091aa74c7bf02c60ea2a73d30f05ee02faa72c2eb05c64eac36791e8a9c7258c44089d10e4d53869d185fb0b31537e9cf84d9275153764b189f31291536e36a91e90072091aa49c6cd27561b548f494d90d6a1a5404d8477273e535c39394930a01536617282fd256e029c87b54d7804a00642a08543098a4e6aa6ac599274505fe239889522fa00840088faf1f66122424585a9007600d49d390f720a20734051813f02f705fc0bd8202912b1b1401f85af091d01660938125001a081c0a281bd1186231444c8895119a22f40f8805902ed534e2d380fd024d53463638246a99f1efc0b185e8a99b082c0f88671119a28144d654cb8bde17ec9d184790ebe03f42be54c9824e531e46f94c593ae22caa61c88713aa1c9aa60c04f093152fe0a487a902ee1f4ca5ec8c1136e27baa5dc1f703ea0c9442983aaa9731d0c19254b7888a051c3d583990fa6247450289e68eb31fd4303472d8cc619f2394c47f296d1a0639686810e511d4e3a988490eb152de38e80b30a2152d635c88a1114a221444789dd139a1e0434486fc93a71adc17a880b0662242c4868885110e274c4e587250d0e1bea082c1050206080aa4fc2df293d52ce48989f313b5528ea5188e4a9631d342ac54af889e0c8aa56c15729570f2c0c254a98cd21562a53c9f312c552564408954800f001c0029494a94b2554a51c9f3138d523e23d948ea94327cc475549f800e000c38382c4a93b0564101549b9116261aa4cc6db0961525e44289c8a92b0fb43b08342922f222c48b4957910a255a473c8e713ea2452a49c96313e62742476c8ed04c152464fa88e6a91f1b442e3849c863f113c18f48ed91ce27d447651e7a286479c1b591eea91b27cc472548b82ba0584015548982be056c01554878cca037406c802b0b12181c30287190a21054e0aa8153005511b6224846ca90b1fd40cf8606a90701cc13c442d885a085c2365481925228144fb446188821182a3fc085011600aaa3ed0d7218a0bf495350d785e20bbc16c90d6a8f742948ec82eb237551e691391d505ee42d2a3bd3930b3a4e8aa3ac233003e1a8c13d42438452090aa39cb770ae62dcaa38c84d108a0674205546f909a212ca36c06b00de080aa35c04f093951a617482f505f646eaa33c21108bd) (ReplayFast.packedGroup 6 0x1a6c34b80bf27261b5436691e927560a7428881cf21ee013c28188e31126262c241939e8a0708a4122448380b2414426f869b0d2e00bc28885410a2617bca7893ad0d6a1a7446d888512ee272437d86890db61b749cd925700e600ac07a856b0a5e4e9c2fd93a30afa169c8be81cd0195073e2a0829d05fa090c46d888512ee4e7c26f85330ad502fe017869b0d2e02fc289417f85464c3a0a5c993140a22ea05fc14b274e53c49d6817f005e016482884dd09061a6c34b86950a224e7c27a85291de217242e985710c02160408b8ef3017e015c02e950c817f120c02c94f1275a00bc82884dd017e2524440895509ea15044a5888511421a6c34a94992736073c263814900e601f41489256839f0164828869b0d2a3ebc7d98fb12736176c2638553132601c403988990406495c45d8205052205cc03e414ba9e24eb40bf802f00b2414426e80bf129622144508949110226042418fb1039e17bc2fd94cb27461d7c2be85790012052c9cf84f50a0614ac9d586cf23d20a7403d45038c1a3bc4320863f0c7232cc77d8ef70416218433889b1112e01e445f8172839f00bc34d86970a2505fe2d785a90b4645f49d393a30212524a05fc6b50d361a5c24685a90b4653bc289402f80b24144a7893ad0d6a008405490f7005e02fc9c9847309ba073c0bf848d1f5a524c9d341cf80b2414405490f7005e02cc95b94e50d6a254444788e1039e4eac36791e9092f0a7412141cf929a221c454805920a202fc9c980a921ee00bc04d94f729cd02fe02c9051015243dc01780b3256e539404d86b50daa1b348f493ab053a090c46e888711524e7c0178533017d016634893930daa1b348f493ab092e073c34893930d9a4eac36a91e929b253c49d680590ebe4e8c347868d0136008435a869b0d3223b42488599273e17bc28d94e30a051a46a7893ad00b21a3c0e786b50906258c9d385a91f5a537c244894d12a2221c44789d511c21a4487b80a7256e1cac367950111651a4602c868f29e24eb44b193a70b521ad40e78fad29be12244a6888713aa120c348888b273a1cac05992b692c753c49d680590d1e1a340e780210d6a258c9ce80b30152524c95b90f729ca4e7c29684d9111612249d589d1a98625324b1d49f039e1a4487b80a7256e120ca7893ad00b21d7c9d1868f0d1a026c01086b50d361a64a6f817f13a225244a88881111e258c47085030bde16642dd917d007e1cac36788b3916647a2395d4f1275a01643b0935f0d1a4eac36b950b0d6a1caa348c48329e24eb402c876126be1a44347868d0d12148ca6f888b2756535436b472b8e56202ca8a54d58076544c1ae82ff270d3eb629a851f29e9016602c93ab1f5a1b349c981cf29aa4e7405494d7a1ee14b49cf54d580b24eac7d686cd2726527e28b939ea9271a6c34c859b0b4653827d6c05911164eaa459d30f052e0b64121488b8d6a53c49d681cf0d9a4e4ca6f817f12a2223c47086cf23d208a4a8094fc80b3073ca7893ad0d6a524c8f486d5272653dca6f817f129a221c02c89d5273a02cc05492b72a3643da0bfc4730916122401d859b21ee02940bf40598e0a073ca4991e90daa4e4ca7b8473013653c49d686b50d2a4e7c26c89d10e46202c9c3888b1102258c02c850109d6535a445c6d5272611cca7893ad12922254a4f4059a9e24eb435a8705039e524c8f486d5272653dc26c89d10e46202c9c38809274e11cc04d802100321a6c34c86951f5a3ec443f891312c6260428185010bde150426494d50b32166c2dd848922fa25344a7803f110e222c45488b306ba4d7c11780fb0686539c0cb8058a9ab175436a939308e64e8c2d1857b020203f49af836322f92746239809b00421ad434d869913a22754440888712c6253428184890bde166c2d194d4a9271c7c0e794f10d6a08a411c94d90dae125c23b870511da13a49cf939b0a361b6c393869313a227cc4dd48ed8e0a524c28d939e892f073c9ce80a921ee02cc95b87070e3e53c411c86d729b208a435a94db11ba221c4ea87270a664e7a0e7d4f1275a1ad434e869b0d2e23b4a8291e9045253cc9c986cd00924eac01581cf22fa00f44e9849724ae1b74a8488d911be220444589bb29da540e23b87050d25125ea7893ad11da1a7434d950523d253cc9c980490056274ca7c8496a9db53b49ce49d38ebe1d849d1811326bd23ae40485ad0f05125ea8291e9039e45f401e94f1275a23b411486b5048a236444089bb11d6237c445869d0d3653cc9c9804900561b349d586951f66274c95b870705ca540c9ce847701421a4c16286db060a4e6c13d84e9098e125c2c294ceaa071ad434d869729db53b428949d391da54148f494f32726073c8be803d04521ad412288d91102244c34e869b009200ac07a869d0d2e0b541f5834306964d7a0e7c8ed0d3a1a6ca7893ad2a0a47a4a799393009200ac07a86cd275608a435a8697020e4d7c3b0951d13a6236446d8881110a244c485834307d6540c0e792b705ae0c14198930e839f54148f4822929e24eb4476869d0d3653cc9c980490056041c9af876101ea1ad436693ab13a6236444081092746073c4dd859b08f21c1c34986db273613a424b55038d3a1a5c172950293a73ebc7d994eb13a643daa8ed50529f247a2a75c229007253aa0e7c47911b2237c440888b1302277c2be878329f6)) (q (ReplayFast.packedGroup 6 0x932aadc6a3003e09daaacc44d0f6a055c1d455578cb621a433855558b36165caa9554b90d2189c08f8c0b12c6552aaa9d5530b4e168c8c55553a34216bca0252718fea190c41845978902165a8a9d2730b5e45528a8d15122a616bc93851518b4e168c8a855518c4e548aaa7c44f01b652e2aa6c231008e541c34a824caa97082420a9549832606eaaa3c1a701ae080aaa2c8650cbe54fc2b9899b133a28144fd89ad132a19c40f085dcaa8721943138c0b041655064dc81bb1197251c46555238422548aa9fc1970fe215cc2fa553d84360612a9dc7f7081119d632d8674aa73012424d5537a2aa499c0da90beaa6b502c8d285ab28b154ce39f873d0d6554c62268157074954be4d889e993d627a2605c65b0416189c3384bc7981654bc5e583b5178d54be1e083bb1a05302e1e183b9077e302aa96d52d14320f0453f552d87860efc51554c38daa530aa95c3412a5303cc4a44e6f88e600fc09294cb0919165e3b88596982739bc6095503890211ec2e74c9faa0632bc64f841318f5549e33387bb097617aa944d1592512169493c45978226165aa92c86d09e21bac3594a9395262d641de8a3eaa47196c43486712a43221c230551d832a15cc2f9551b96b2105459a551788fe1c743595503aa0636ec20a8da8aa2b1a8c00f82788817112c20548f1927223c2737ce6f077a0ecc6854e6f9a5a0edc737551380aa1272609cc1317aa0ec4613550d82121662a85c6eb2a0d5426910859d2409541e03382788dd71bac373885a868308bc1a055038832107c74942ff85ea0bfc85255018fee102a278c86d09e153fe438846aa9fb12042cb54f78d9e0932452c9cd13562292a7ac3ab02ae4d160af8098a6774cec9a2854326994fee88d91230a8644b29f8d3f127f6150ca0154f38892087421c846a881b112c20654f188961fdc20654ef833a07623a5c71d01660b52192c44f06491bf635d86fc8e8f1d2c3a386b2a9db08b404e82c68cfb21e433e54e789ba1344a10446f90fa11baa72c231054e0ea413d54e38a6214b428e93f6a9c3213c42287dea9bf05642f454db845a02841634951935625420c6c1f303f60632a6cc0fd007a169ca688987a98e049245ac9ab116909163638229130e26044eb89f311be276c12283c30f0153562398535036e225424894cb92a622de49c88b6a987015412648b38dda22caa58c87d044a11b2a4fc0db01dd526621d949390e211b2a41c86308bd50b6110846ca80311cc29586c109154eae3618707045a0274a7582c5223b528446c4fb388fa19a433384c89227028416240f393e6244a076c0f303ee03b20c7c0dd01d5062e0c581f5031d0e5e222839680f300d42458079017f02fc4a547e188821f827d7c03509153eb623e806d01c613225bfc39b11650d46015948906a20ea229bd3fd0a6e44924eac04d0499274e333948b0056066410149c9927623f650288fc936b196c33981b912c726bc4aac9fb118923b611080db01e10936118824c84ef08cc13b48e581521442459c23329052266459940111324fca459c8b30a46148489548b3a85a14dc88e48a9889211ba450c1950bed226629385212211225e33480e32961224e05485128ab311f4192855900e61322447c7f90b0e181a445c65b04221f843398887928622164db89b4910311141d887e18422118a3eec04b020a00aa395c7f1032e0fea278c73d10b50776029849883b7076c0f981dc892316bc07d8126856b1af412241cf80f605fe46d80bf93ea228202cc7430ea900be9d486b500b2414405f817f23d208a414e849124ae00bc9c9824509ba236c44289c9039d00be02c905102fe47a414e80bf005e4e74a7893ad0d6a1b349d5870509e2090c15a88dd270e221c40589d50e4913c636693ab00b24144248925700b61b740bf91e9053a08a405f869d0d2e0b94a6c92b72a120b4c46c83051102239413042b580b24144248925700b61b740bf82b523d20a7411494f10bfe02fc017939d275a1ad434e86990486236444088e51376098ca8183890ec2274c9af8353086633a43bb8cea89230164828817f23d20a7405f86b509e21b349d594ff0486237444389d511b222044dd802f273a1c1411494f10bfe4eb415c8ce90e4a1dfc3bb8ce12a0612443778cda8d2306ac2f788030ca913c602c905102fe47a414e8229017e1ad4122869100b241449c984dd29e202fc017939d08ee4eb435a88e1111e2544245848d0a46147c2cd85af0b4613c487b93a722fa4e8c039804b039a545c2f0813f0daf086c0c6469180b241449c984dd29e202fc017939d08ee4eb435a869b0d3213c4039869111c2223c4a8848d0b3616bc2d1917d2746545c2cb469180b241440bf91e9053a08a405f86b5048913c602c905102fe47a414e80bf0d6a1a4444084f08d2308a446c824489e30164828939b00ba1b6c278939309ba05fca7886d723d20a7411485ff017e00bc9ce8477275a1ad44aa89bb29321cc415c8d311a7634e427d87770d25073e36e82910df505fe02c905102fe073a347c7f710b517fe3f088470fb9120e0e880ca839f1b3c9d5805920a21b549c984dd017e00bc9ce85210daa13d41258d30817f00d40199507272500be01794f1275a1a6c34b80bf08e611e49c993a30d9a4eac28985fb0bfe4e9c9cf88090a5e2dfc436882c817f00bc02c90510d6a) (q (ReplayFast.packedGroup 6 0x1184ac8c8870ce5563e0c981bcab1b02a4065558b92c619caac4c9551179561e111872cab0b23044a15583843219eaac0c743295d551e3a694aeaa8b1cec18c553fa936253aa96c52324055496409951f93ae26baa8ec29123ad11be224846e91a32544468550b91e2234a032c2171151018e0318065040553d644688d0a9cb087445454d983e226faa6ac7410ab553463629568a99b12d42f554bb8fd22282a5bc7410ead476e8e786c523b5521e43094838c5a558aa33c74306414eae4fe88bf02ed3ebe40886bf1025231610588c4982708cca924559889e15625e3c0d7290d2a4ea72827686a311341a84a0f8cb65332191c233064528363d4954494171134a7a4a098466542a4dac20b136901e62398078940f1974a8e467190ca19c2475c6bf11d5281636394fa911711044454a03877652da4fdc6652a8d1fce32e953e89e31fcc27849f9aa5a2a4a24ec47f09390bfe17d82fe93eb2f1c60949f38882520a4f5c22929b1279617e93aa93bf11cc7d749d9807e5352489c70b1225228632e88a0936f07e4a5d49ab807a53424d0c6c72a3d0ad611482b4910321a44404491807e124219ec22f067908fe114823e88c711042314317888e0c5a163c22d058d0b2611682c8858b08b416246738cb619ca256c475095912ce23a84b2873311141cc42638456098a12fc22b04bd0986115826084bb08ac12e4319888e0c6218ac4470629140623b8500872b11141ca43f988860fe218dc447063509061148240848f08a41234343845e0d0a19fc22f067d251e220946688bf110422f445d8882117222dc44108b5122e239848a891311cc244448f88e6123a2bdc4790af512be23a84ae896311d4258457988f215e22bfc4790afd17ce32e85f28bef19742fb454d8cc2153245cc947117125164a389449267251c4994925928e2492483c947120d07c64db81f0919326dc4644969936e25a24b9c9b712e524e64db89a0918326dc460400d92720032488c9391221238e49c88e2915724e445548a79272229a48dc939123522364d5888c92fb26ac4be498993562622448c9d9112125c64ec897092c327644b0490393b2240a47cc9d911f11b8e4f586e2932327ac4c8499793d6265a4afc9eb12bd275e4fd89f8933b27ec4ce498f93f6263a4b3c9fb12cd24ae4fd892a91eb27ec47a49bb940a26ea44dca051135266e502899a932728144c9496b940a25aa494ca0512512476502891c82a3275c0a849c593ae277a4d4c9d71351249e4eb8926934f27944d3497993ca25e249bc9e5126d24364f2890c92ef27d44bb490b93ea242a46ac9f311a921fe4f9887e930327cc4c048439416210a4e1ca0f108527065038842937f283442149bd9412210a4ddca0310851b8e4e286e28d2726fc34948d7937a1a4a46ac9bb0d25234e4e1869291a3270434941f191aa07c2466c8d303e122e646b81f0913b23440f8489b919a07c20a8c8b902a1018644d806091232274030400d91220032446c88d00192226444800c9107220c006487f90fe00322e2c0530b8a55f21fdc44307f50ff622183fc8bf319742fc45f58cba17d22ecc65f0bb1177632f85dc8bb7197c2ed45df8cbe177a2a8c6610aa1152e330854a8a9f19842a744ff88ee13fa27ec47709f915f623c857caac7196c338466d8cb619b2337c65b0cdd555e23d95628eb319943ac554d8422555aa9dc2a92a9954e6225953a8cfb11eca9c46638cc619f2a7fc44929fd11be112846eaa0f08cca83546b88f651aaa89c47b2a25537e33394deaa2f08d4a8b550188965402a86c4812a1953ce1ec94f296ff1bb45bf47e190d21f82a6dc70b29b553ae110949e912711fc449489588e62252361c6c329d51cae221872a91cb11fc47241dd88f60772a60c47b2981223e332888ea973113ca5c54858c865212190c44f06411576334855c859f08d416742d3846a0b4a168c23505a155fe23f946a893711ec24d449988f61262301c6650c0555f623d849c892b11ec24a451588fe1452287c47f0a1d143623f850c8aaf19a42ab45558cd215522adc6690ab50e9e22683a6875711341d543ad889a0eb22c9c4810b25103e225840e8813112c20444078896101a13cc23304f109d6119827484f708cc13d42d5846a0b522cac4810b2909ce1198272898f11f426345ed8cce17b22f5c6670bd517a633385e8874b11341d243a9889a0ea2216c44b08590d4e11b835285af08d416b44c988fa1322262c47d0989130623e84c0898711f4261451188fe1442289c47f0a25166624085988bcb199c2f245e78cce179a234c44908d111ae224846a88cf1124233460b8cca182a303c6650c0d181633286048c13199430446798cc619e233bc6630ced19ee331867aaabf11f4aaf555987aa5562a8ac6cf13a91d2e11a874a8d631ac4a8a5499842e5262a67c667299d53a622694e8a91f014ca47557b8e861d5aabcc0f12aef01ac13b48c58cb619c44d789fb118a110c0c994cd037a033405b80e8aaeb05ccab9c9b1117f27ac45f432384e609e43738322919f233c0f85571807e1232ab7d4cb0919247e4f5891eaadb01ac101556b843603c2ab4c7812acf12344a889e0a51303ec7375151a2a24a22ab2c21708d9558e366849caac31cbc39886b28eb3069c3ac555f80e61bb426440e181c2037c015448d88e61232aaec0170d36) (ReplayFast.packedGroup 6 0x238443f88b50176049ab7dc98911c15be644f807aadef113422796f58dda01cc13d54c7807a05b4a6356f38e22224ab78c4e90cf95bbe1ef82b0895b1b6c25656ed8bf6224ab75c069098d5b9e36896e6add310f463656e78b8651aab72c0490931241e48389c2adc736ec1d98d96adc3112c22795e6adbf1adc39356dd87ce1f7ab6bd6d70a05531e09294c7056912ce26b86db00ba12cab6dc4cf0db61bf2b6cc765020215eab6bc781138a237ab6ac0492af95b4e3b5950cada304e40c456cf889a113c0338272ad9b110c3f589baad97247449d56c78d421314b6356c9846a08cc19056c78b2217b2b62c57309f2185ca1856c390e61d42b60c7eb10255afe43c8676abfb0354afe56bd82b2061ab5dc84710a61d42b5cc7a90292177a0bfc07d02fe140ab5bc1a91002181a3c9c86b0f261f6ab27c8612c9d5ad643a87daad67035c06c802a8337066c0cc96b18112020c015542b8c2213e42b0942aacef1ec40a78398ab7308841f195b88647109415e95ea863f088422480db29d659dca57831f109211b4454843707ae0c8ab57c62d03795ab60a496ab8f521772496c91f12595aa64239698ad4f18d482a56a5866e1dd41c256a38532475ab50c62d20a95a7e1ed95b990ee22a282ac41d2b714026804905523d60a54989505585460a748e55009a076415414b9008acef53ac0539676ad3b1faca92569b8cea5a44492c92513715a66a44802b068e0ea2b4bc34b08151f7605382350fb95a5610581950c2a565eacb9562ad030eecb405693925257aab48c3bb2d1f051c3d58398ad1b5a3417e82f723ad5a3687482f121714d6e916935b05de44e2479c193083a1fac4794a038dea280a2fac7e90be95a2e3a582350c1602bc0d182d50d5200aaa3cd4792d160bf417890e6ad174d541779134ad13058c2f656878fd25492b42c20f02ed5a0e3d487ce9b23051c0a48d90ad03051cb3c567f8332074a086c111021a080a666c6290c5618446664bc18b0217925decbc10c5218b45de4bc1987618ac5e0567d9a92344caf58c58acf72ed405e8bc2acf32194aecc20f2bb159de43d942d0856016616a871300b159d621c949286470f1c1919673801e00640655671833a10c40e9566f88960674101566d833a1032b35c8450ead04ce0998186acd3085c1eb94feaccf1d34071855aac8b0b8c7c755f7a39a437c171929aab67053cb2255b188260af4ad95599857a104c3f881972b320ff4495893ca547029c4e44ea7812a03c24e4c71305a520de43694b729320854436957b2b061d4c38f872f29e23ab475389c9106e3ba46fd8e5b1e72104c19482bd01aa4a6cafb882b11fe4a8c47a95b0906f15842b28e471d9e377c77f83290422025407680f1016e033441b49c99e5a3c5471e8ec71bae084439d80d5057a104c194959913920c5a753cea71d4153c616980ab014e03ba756c43529e13a9e75685611d4d59967748eb90ac63b3ab31c2112b3123ce49483fc906f0af4209830111e623e447e8941062e20dc230566191fa24ec231565f8b0217a2b2ec05b04c5591e3a6964690fb21f433d565b8e360b52b2cc1e707f9595e3f48812999f595466786351e5959563168629197d26ce4b889b2aca71894107964eaca3058c2f5564faac6547c408564d924a270aa92c8612a49592e0708324ac93213c3034605890211fc302564781c60c92b22c7b1072d576e44b874b2a8d25beaed896eac87068c1015641908a212430481fd295158ee1e788a9108e2124b1d563fab6e06f2adcc1930fd656e40de5219917e2272893d12705de4862b1ed5b7102117d60ca85f491af525c46b563b84ca0c940ff83aaac731604a67554781c6551ab1bc8ab12a558d610c8678ac6702cc16955cb90c6572c23156318432198ab17c04f2aad58b69f091850b5e4ee2b15d51f2ac558a60fe80f0ac4f22fc49f8462ac4b088c33156038416047cb018c0aab270844ac956238352102a80fd08720220a1480f5621823e06e2b0fc99d135d587623081bd1192250ab0dd5d50919586639e82d2ac2f264c4d6867484df09bc1a7802aa85b21eca16558390de560ab0ac199033651fab09c0c72c2303244e955e9832657a2b07c199033600aab06c24f056d582e0d08202ac1305642f555e9883a57a2b03c14702ed524e110949292db26744b654f1833a53c2b02c6752c0755cc0bc5601857a4a6aaffc4f92bfb1cec2a655fb842e57e643d846cabef1cec18b55f5a92e236aaf9c943110a19d2af8c193082a06f2af7c42310c61182af6c62d10c219caaf5c1932bd31fac1fe55e78e260b42a4ec6672939579643195e0abc721ec3ab55e188c2204caefc9d7127957764b089b2abb7265c2ef55d98cea55cc0bb55d78a0657564718952aba7024410d95c12ba307fc0c255cf8fe213e42fb55cd88be572eac28176ab9303542a755c79002182aae2c60b0c12160432b55c3829e177aae0c0912b7f086c07455bd82ae0ea2addc0d901e156e640995b791962802adac2fd219d56ce0cb87f107f956c62988300ab5f065c2fb55ad82ae0eaaad5c0932ad556a60338276ab4f0b4c20755a590c218a43909525aa4a19caad1c6cd09291cb610c872cab43067c304559f8dda131a075c1fd01d5567608f81baab37036ca5755838c92560aaccc86908c1565e4b181bcab2b036cac0559390d2)))) (q (q (ReplayFast.packedGroup 6 0x1d7c249859b00920154029802d001e01847f98ffd04521b1c04f80b911b2027205cc69f0e0611e44c088d510fe15ec2ea84ab1ff50276361824720020b8c3898ff480c3420c849869100c208bc381875f0b3600b423c86c72ede02743619773130e236446f81b101e6260446a89c506860d042be857b0f061e043f8814f07761974403817710865a4c45d409da1261b1c3488061045e1c0c3af859b005a11e404e89ab13d6236447088df01e6260446a88b5138a0d042bd94d30f061e041dd80bb0362217c36d94be813b012417182ef208e0124389902280c3166c0248055005a018404e90830d8e5dbc09288e3017226ac83482e30e2640a2092d0830d8e01540248061013a034434f87030ebe124c2cd802d001e11e44c588d30af6175426380bb0db612ac25484a7024a26ac17190970e2640d2092d6fd1dde1d142aa40bb8926003c34f85d5098e012483d40b9805a420c363859b2ede01540248061013a1c0c3af8479116e238ca6981251356140c0d881b705c60bbc05c800d028a02ec34989c529361e0c3c0857d0fd2217c1e193ab102502ee13e869f2ed2012400782570176053412d8713048a425212dd0252ec24062122c8eb208d0536829902711d6415a05dc75f0926166c024802d001e09142bd85d50956131c83d409d845208b480b871320090186024805500c208a480940618d7e1c0c3af8479013a018446a409d8092015446c901305fa26aa030c061005a1afca7d80d10d3e1d7c249859b009201540078479130215f42bd85d5098e027405d887f0956403483b80ff85fa1afcbb189aa8177027c807904b20ba40b483b977307fe129c05d8e96813b1974a5384430e561fc40cb89311272027443f809f201e17dc0db9772813b0534255900d20ee5dccbaf81b101a607c2030c02d0d7e53ec381875f0b3611e411682eb013a018446a409d85d608b446c89ab2105018604e822d294253b403082c481a303fc841406188f2260443f857d0af60534068825b09561cac495806081ff3fdc19b802d00a601242cd871d0e221c0c3af847904521b1c448977501fa03fc46c88df1eb63d648008ff5294223544e282fd140a2794a7687830f021ce43f5885f0f4e270449583fa9fef012402990831122040407e8ff69123166c363800f005a0124249875f0e221c74bba88df138a1e043c1885f04521c0c23c88d911aa260434f857d0af619742ea87e9098e41fc81888438f5e08a404e89e510fe111c39c814d01a2096c2558891108541fe81b907f013a12ac43f57758d86091c1719036aedf0be4bb75773a9921b0a456c98111593fee2638ffaa98b262448c46918d22423602480531ffd23ae41597708d2323ac8498691210540ce3fa86029e3717c478d46918b4e1d7c07e9769009200b411486c70d224234a6988ad298a22d44c088df13c215f44d5878305c6200c39987130e2240cc2f8902ca11b1a4402481b721195dc638987328d231b1c11485a701fa0124016869113560be4177977129a606acbb9882b20795dceb128656aee31d7c45688b5130227842be87830bde200c32a96310c991a4636385a70ebe03f4348576f836a5324123576d8e221442475c049005a004484988eb2107012402a901291d71b1c2d3875f01fa23ac84190952eda1a4646c88e111be260445a89c50afa534c3488782aedb08a44d582ef208d420e11485a70ebe03f40db94d3115a53144c088df0afa26ac2f785f105c6420c81b976b8e3a144a475c6c70b4e23aa849c04921255da63668752aecf14cc3935765833e182ab83c29d2e0d5c4e3829712aec72374a8787050a4e1c9abafc09f0e0a5d7a475c75f01fa1b0c46c88e111be260445a89c50afa534c3c188eb0bde06ac4018655211953eea7d81b513c222d4a6947078e0e0baca765761873609e2b2ec6dd2cb9220ea488882aebf149c2804987930e1b0abaec79f105d5d6e05880b308195a263df968884ab04041a18255048d1a0e01e83ed01f60b1c47794a1122e23641a18683048d123ea9f848eaa1b17eca865759938a0d0c248841d0f055d5e079833caeab1b1c3b085030682095607988d884a708ac129825529e957beaf7889b12755876104961caea7123c4a988e3048d5d2e414974aae9f0404ba757518d920104123574f8eca15f2ba6d703137d5d2e36587110e655d264a289f0926b0d0c48d88d2884f109c1a180f312695d1e4a88894ae8b1c1c39349d193a2123aba1c02101955d064158732ae7f136ca8554fb8b4e1d7ca7d573d876a0f045f9573b860e0cbab9cc5a30f015cde3e48780ae6b00841a957318db65cc2b99c07b114a1beab98c4d30df556661949598abab140caea848aae5f398c1dd8eb8ae5b073c281550b806a123405f807a8dfb1c2ca8594da80fb0a9401a89531296229ca4b807d07761bf2b95c3bb0782361ab94c69f0e655c9e007824cae4b247c44e57238db61beab90d4bd02e55c7e38888e4ae3b1b2c41387a2a51316bc944571980825c64281417f807a05b414c817eae371dac08485c129f95c6646d94972db55c5eb0d8502adff5bfc4a5571580825c0415a57138a361c9ab88c70b0a015c3e61c970bae1639fab86c3df0fbd5c2e1d983bb1d8d5c2642c884d0ead256ea4d895aae0f00cc15a570587f6536ab81c66101aa07c2b80c8db2dff525c37d56fd91b2) (ReplayFast.packedGroup 6 0x5e1611088a8936b064c4da57839092214c3eb4891912219d2062c7ab0fa50306062800301815e061ac81d2817f00d403d80bf13bd5dfe0ce840aae8f5d1c48c577d99b233ac20b8cd6aef7036c10a80f0ae331eac48e9718aef31034b3681a501955dde01a84dd20af016c7f9905700f55dd610a81d2aee733acbb98cd703e606742369736aee7105c20e8cd92aca3132bb7c06909895d9e0798342aec71d8407d8342adff5bfc245575faebe0bd417990baaebf42ac17b91fcaeb334bc2128c54aea70854074574f81f64232b9bcceb189a108c66c572993765c664f387cea7ab02bc1694fad824a25225e3cbc705ea0b6c9744bc7a7aa0b7c96145599f5a156249ac1fd178d11e623c893484ab1d9412a46fd88ee1bf2b02c20f2c095c5e428966a84df08dc13743518d5a0d42af0c7b72bc15c4e35c9736a01f0a2c80746ef80821bba07fc85f01fd5c1635b9766848b148412256878c265a1ab46c6bb2e314d6eb46935aad5f082cb57565390c2594a504d6cf141128de1058a36a9931b24a6450978c2a425ab81c03d0a05420635d90808177112c05d56fd8d6e5c4ab74c4392dd15b5e2239702abff0354aff55cf832e573a503c61b140d19c632d8670ad631b24b58507d82be41f224bc033092d5976148965cacd310dcb3455ed841657b2489c22d1225251e4348946ada71704b6954d581ba5352a79c87129e552163329484ad8f0f5c21f56b18082122ab51cab5156215845625693a5ce0c1c941565183e607f4077527b8db61b7493d564396862cfc2af8b3aac6f0bb416c92c2ac2f134c9074a7b94f60ca41958a6c94f729ec1938aa6abeb005400b95329feb1aec7fa55f1a0120a4c1509014abd717ec28955e18d5e1ab4a45802b097a17aaaebc7bf2ca155a63209568aba71eac1cb559f814e028ca5755718ce626cc2a755698b02539e0cf86068267084c099542790a621443b99532898701c4261401b80360574b6346678dca13120b0c85910a6199c0b085eb27d701b4101507d84d60eaa83cc29f054a5a8a2a8c0d50e761542838c21501b2080a836d06d20e2539c26b907ca0e341b483c907109a641d2836d06d29ce4fac83e506da0f241b29f5d4e709be4faa83ed07d27fd483626784d92419506ea0d84cf099a512aa0dd42709b2506a9f7c6dd04c141f626f84d527dd41e683e9087099e41e283ec4d9099a41f2aabc35906aa075aa97c6eb04f20554ab646698cd203741014a39841a05ca51bc6152ac5269e51b8a390d6526164d38984989708441068c4aaa27189c8d154fb8eae0acca76c73f04f5222e3a286b290fb21a44454225844a21f2a64c0412ea5531e05382d4a7572124428882ca2d721ac3eb49fb843627ecb5886652c8506b643b81aca137088c077500d8f3617fa273c2132ba6024406480c702a60612270c4e709c21b6c8065097832a424a84ac20b0375424e10581bca1230824af8508d8ec20d02841c865041e585cb565081899e55c283fc03d2992140a83dc8652d2905fe14e86bd298e00240bf50778b5e123437a8780824b03cc11788d506861c0c09246f38d7a0a5c80b95f50a051bc6a57827a8ddf19fc34486ef2ad2123437895d68ddf19fc34486ef0de65b5a834c2ab2a0d415ea46889ea0a71a9c34c8732a09b0104b8b504b845a0b6c1838912a08f029c16950318cce19a42555027914e257278dc59d0a3e3c6a80cc6cd2981405e35e82970df5235e46b86faa01f1b74183838b04bd403646b86f89e9b18447a6493582021d9449a500580721af417782970485400636a95129fff04041a144b18a8612c27fec41d06853fee42588570ead3fde3eb8dd69feb13744ef4ff38dba016c1488260892f1af424b407d89ba01f27adc7ab13753d6638982d49ddf1c2c46a4a05842221a423188872a9927aeb1b848a93cb32fc30a8f2c93a301140c082ab1357019c04c498780a6555a45ac5f12e9d12c602f86e109612246a9787d290871a54b94480787520eac1a487a784da1aca39cc43d10611b7eaef88108d871a9c39946918ec203ec246894912a6253c07988b72eb11a3e4a594972e4512ae03484c2894f37646ea86131ba50fee430881684b7177c26b87d284af218c3f495e0848b1c1436089d0836f426c8b5852322d106c63b187eb068506b610e83e511510536119823105610516039959e81ff196c312877f0ce254bc3e740eb88665402068c8730fbd02ee436868e813b07cc0754061a1060184849875f0d22166c01682290d8e0274846976f01760cdc07f80d105c626ac46c88e111be52844c088b5138a15f4a6987830f0206b40db885f0fd2204c4ff89f7127224a4b8285f681ff1d7c2cd804900221b0c46c89810afa17bc289822901fe4202068c0bb005a027484986c70d22166c846976f00c20124008903105aa0ffc83140bb813a424c3638691211a01843af97690092004405d82fd05c60342092c3eb05a903462cd904d20620b541f5834301e6276c3c188030e66424205dc02d0d8e166cbb782290ebe01244d589eb11b2238446f948d01e6260445a89c50afa15eca6987830f0219740a481b1035a1fa442f87a9209a0d0c1a08443077652fc0bb88bb123a24a44c9889b137659dcaf585df061e1b7c14280b980be098204ec05300920272030c04900a6018404ec0fd1ffd0186348909301a2)) (q (ReplayFast.packedGroup 6 0x35fac25d84b065661546ba584bb0c23372c06cbc306562f62bc7c21110062144424978f30865e444d88411082e247cc25832b19ae5dccc06840a9fef1d4c3658da11fee212442987d71bf53fde36587411092214c7fb98650ac21f5c6ef58658d2a1d0c36698310d9e1b2c26586b530ca486c941827f30c56196c2b83350e0224344e558639092214c3eb8ce89fef21244298ff69b4336843a94dcd8ac63732c17ccdf0ac6336a6d0c85f0e821d0c39a86cb0d9e368466c8bdf1b7236c46d78d71078618a410780d50ac219b4ab8983b305e26c44d6849f00ea1dfcc14896b2cf236cc6c395ff029236dc6da93ff8b025a226d0c6cd0d9e1d043a18695109250b4bc2822108220ebcb4e93ff2af236845e18be517da2f842b086f530a3486c13f92829b431a543a182212af25a74c2887410d9e1b34a16841110925e141d793ff0d2e1cd46d0586199ce158466f5579ab5255e2c28c6cd0d9e1d043a1869500ea03c406c82770cce46e48368cdaa7ff33746e68dd51b7e2f8c37a96530ac6486ca6493fead3b50b420888492f0a1c7c3a0985130c22f945f686290ac260cc2158bb717ba082cb4e58618d9e1b34a1688492f0a1a543a1983130a21d0434b873509ea01d46d0585f8c52083c1fd585d852e48a2c2acd770ac235fabd0c90b11b536861d7885f306610ac1e382d12f42615466f8ddd1aee36346d0865b041e111cc2dc7ab30b31facc1489bcb0ab217c33085611afe31e46d38d95088e5f4606a82072fa15e86bd0969330aa615e14b828b23696156673968119a9614e673965319c1614642f87410e8637346ba8dd517c6111c06a983308560f1c6388d9f1b165e963168193028e283a8dcc2a305120a548dc50d7a0da5e9415950a3a1ae428ac27c62f090a14faa01c6cb0d9a500ab29c20f01fe1dfc41d9652b09b127c275563f9092214cb1f584b9ae20f04bc88411082e108c6b78c67033a102c19b8345301635b2bcac3df2f29612632195a0ab1356240b75721ae421f3ac23c3ff05a161163d596ccb087219433a5541aa8219ba4b1c9630cdd61061a294e8b07f4b9c26e92ccb07b058c1d6583b8d9e4042c1cc7910fad609e3cc9826b06f10ac6775835b052064c44e5833886e57eab80d7012ea14bae9758307250960c6ad4901509dd0feeb1583fab05f512c14b921ea9cb0f64a72582d92c6563ac15c14f0bb960a60a388bf13d205dc15180c4b04f212442983db0fb1415e82b978ca39301d415951bda3920b7485e516192c6558a849d14705b24582813c963212512ce02e84b3204e01ea894d1290f9244b2863d1bd21520b6486351bd85de0b748de567790925ff2b26c4450f625934b3b496f92de153ac12c61709f24fdac11c5730bb960860a389ecb03f0bb417990b4933312842ef981f1332078c4b8854ea41b483490d581f8292177cc0ec14b02ed606e3168423110d60663258830ac270854b0980eeb02f0ed4062581582ba1662c09d20d05b2604696b84cf2599483690692028bbf05242ef5087868a03aa808d08705460a5c808580f83f60eb2c06c337068a3354c05c1472ba5602619b95d2ab1f082c20c958eb00f182430181a329f926d638f80bd0c5614ec27b84f91a5226d40c881a92126106468749b58c1220ac31f840d1a4a343c08f89b4a10f486c14a9086ab2321a4ac889468bbf12843d485deb00b083cb4d58038c761822b09c69d0d36584ac00c7d717dd5ffebd181c710615ff61eb9784aff7158cbc557f980ba2294b9157f7820a0592202c40504055fd63d583bb0fa55fce6f586291b9d5fc61e4827aa43348640b957ef90d25762bf6c10f04055fae0bb94bd0f9d5fa60b183aaafcf010428157e58bf61432a11d40d099e508a88cd1392222133c88c57e38066010481540b98dc202e2bf0c91d07315f7e48588db04855f7610497db884627cabaec791275558fe3cb87d6ab17580c6d941df832a58fcb2b41c1ab16425a0dfc1bf03be07020bcc85110925d720bac17903c205d2becc1932a855f5e0f381baafab10dcab257d38c523372be8c1930fd65ed2be7c91f2ba557b631695ed12c60702be6cc2b1d620f0477c57cb834251fabe4c2a1050e46e2be3c86713d9585e12582b8a17701bc13c50a3a14642ea908d2172c2e4892904d21126b6133c90482f72159484685782f724215f16bd18062af87010cbd157c18ae6420a809d013242e136c90257bf8352103a80ac07304ed400e801828b20295eae03797aaa38f489c16f91c2a177471c16e90baa9471b747f994a30df5428e17b82df21455b2e433820d2d955ef690e82df23815eee3d580fea0af00c482b57b99092214c3ef57b78022006404c57b58f56051ca6c57b3a44a0a2c8db5787841a158cbc357b190ca083c33a522d8ac25e42904d22d2422133c90457af99aa339cbd6c1472bb15eae1cf8278af5305f42f557a7af162fb2bd2c07309895e8e05281c501955e865ec8d7f2d0235b2bcfc36107515e7625096091b695e6e02e950aaf3337241e08dacad975a44b65845eaf2f0ed45ed57959092214c3cc87d8abbb337cbca8cdaab9b577433a5529aa5212324f6c20d2b9925864b089ecaf2b1284671579380ea05dabc8c20d2f0d5e3e1e083c319b15e36aba8674af170844bc3578983fe03a2443d54d110e251abc3c8692be6251a452c8a500f5) (q (ReplayFast.packedGroup 6 0x20ee2b085651d651f963a08143023a0fe43a984e106521b8c34a87430d9e1b34c2a86cb0d2e1f9475990d700ea5dbcb4084872806399c16c82ef08aa44a43e4904725cd1f964308629041e558c4d6896b135e259c3a986cf04fa1cd406a95712bfa127c23a84fb2fa2218410786292ac626b406a88fd1362247c19487350fca01d4b408e6307920ac4127831b05b2485a3f2c2b905660f2412796911cc51bbe2b095708dc7138419487530d9a1b3c10787410d2a1cd475e8ec701aa615475890d70ac601d4bb798432d02121c4d68e6505b223f418d83c9049e0ac2270c7530d9a1b3c38f827d041e21843a087430d6a1a5439a8a7d0c526154b9b8e271c8e2bf457c8e3108425e1c2b090d730be56941d7867500ea5dbc41d87e50fce0ac44d889af090e093c4af896705de1384114984f09461bbc37157378c521d4c36686cf0e3e09f410788610d6a1a54ab189af1372259c4a297a51c3e0ccc70d85611216435c46d976f090e0bbc28180410a7d29f6c2a973687f3083c43087410e861cd44298da12f4e0c9c1948d2314fa035469086290ac2558cab889b1135a26bc24f88bf125225ac4b395fd09f60fe462597d189465ebe39086b50ea6121ca01877704510fe634a87530d9a60c427780752d02340c1fc83a7075a0ebc0a0968487f30cdc1a28d0f057a106c3f583f8af4f083c43087410e86380c314956313722514bd28cf115ea387abd2c421078227ca701ce1d065a33d208ec84910a6047468ac7531a271b2c3eb4af58ac25a7208ec8492f0a50b40a187410e6a344c08e832707ae270e2238d511ace198442f9833078e10ac6308d092fa2346a144cf090abe3ce20b7d8132d2504764249785075e50b43a087430d6a1cd472d8e4515ea217c3309833078e0f5c2158c8d1c0e33f470b8207032611140a387ab0fd65b344de89bf138622ec48f81f112665a44ae980cf2bd20a2419d8339058605bc08e82529a272124bc281431c06344c1eb86290e420c9c1078861285a104442497850e821ad439a8d1501aa1584ab895a50ce6127c23a87e50fce26bc4b397a72f4a128c11484878ea61b3c366920c845308a417788d50a7e23642438502af4f50b439086291a2a15843a986cd2f4d3456107886108223454b15d62b2d815e9e314820f10c21044ad286730fd626b44b58d15309a572268ac42b1a29344e0a1832710925e141eb88492f0a50b43a08d12af4b111c4308d3330660f1c21580d518ae3414bd28d109a27111c4308d3d01aa60cc1e3842b18b2341cbd28d12af3303c406c94fa9c072124bc281431c060f5c3148861041e1d0c3a0942d2f4e1584bcc57a78e4260cc2158c891c2602f482a579988221d0cad2969d0fd660da701c8492f0a50b43a18735041e218432d83af1c7a0f1c1eb842b1c0633d4708844530b55e463f589bcaefb30141948c24aee70f04bc857379c3a38ac71e8e3508420f04bc35613ac260cb41938bf6ac272f141948bcaabb30ca4695496f89421ec44b74da19b420cb41938e269b4333fc1948d2c9897312c19683271c35312e67983291a3d28e616c82f125e5050eb1281431092214c3a986cb30021d4c365884910a61f5c0a18da10e8257643a988052cee1b34367871f04fa1d0c34b86b50d2a214439a8dbb1b02377c6fd8dc91896375c43180d50cea435c31489b1135a26bcbb788bf11fa25ac4eb920d147257f4120938f05622364229824f29425b04a6d831aabb336840a187410e8657647fb9605100a5a74b098bc2ad3b1d4c36787430d2a6144ad4983aabb336843a087430d2a0884abc95d917862f945f68be10ac61d4c3679850abb32124bc28da10286609c1d7874119d2377c6fd8dc900ee21842b195d9028e0f1c6cb4a39875e0f24bc38d970822105c21181471b5231ec51c966d033a0854c06561390061a5c428884910a6337c6738cd910c21e643ec83af079a5e1cbd784112e6e5df403a9773042a103482382d3015603a2b02cce91b760cac6c0541b9afe0cac6dc4ff7af1e336a0b0d76f09821314007806d1fee0582810c29704fe40827fbd7a301d13d6e43095d89b9b5f4c6734da18ea61b34c2a87530d9a1b3c36581430e821d0c34a8ff73062612cc28986282875894c308da12d3a1d043a186970d2a21443a986cf0d9a2014bcc814321ae5dbca0189998f92510a402d857100a37742af8dd4900b15946e64455879200ba0a1cda10ea61b34367986104fa5a7442f87410e861a5c35a869510a21cd4bcc90d700ea0214bb7920d280609043bf88dd121a0cd49c783c92f4e104422a8417084620140a18bed1bba506c4cc41438882196c33a8143135a3d6c5ed541b8d2e21644288da718f2584cb36939981ae0b4a0a1d7ef2c0a050c83f538fa7424e64267938ea8071b2ca0d9402af4f5e9c106845f2f2224fc4a18d7f1bba36544f4897301aa051c062854f09ae5f1ac32c42318f15e663e08dad17c2371cbcc97910822105c2118d9d18de067410a966d0816411c16980ab068a03a46c480752d016186424978507ae3682c2bcdc71b8215846df4999933237ba6d0d6251b415e3e6d6832b1ae536866d084510e821d0cbc78da0b0a3615cc28569d8ea61b34b4e9855812a13d2b4ed6252d39603608b904703a5593612887eb2c995a763a987410e863684b4e978fb01a612cbc78ce70656) (ReplayFast.packedGroup 6 0x38a408e87430d2a214c770827d043630fcbc786f5013e0cac1df821111221eac3d48d6d1af6055c1e597e92b5209dc0c2800f003201ac09880cb01d1027e77087431c521d0408e8c3f2f1e1bd4432865b02ce214442487351ae236c45528aa9088e03547808dbd0e621e7c0bc96e9105a1044219820b0c1a366c33a9571032626c44d689af094a128444d89e912d62554afe9095037a03dc04f8037111205441dc80c49e0338a43a08db10e8635c4770811d187e5e3c432873510a63c0433689ad12d65724797c49f2f393c063148dae9dc3047476d811d1c523b841088741187e21943a1873510a6334c66f8675135a25acae48ee7893e5824aee4ee199b23b6e04883dd2c2d3b4620b87eb0efe204253ec66b2f1e29f42b1832b1b613ace7338e3f9c7e1d4a733cc4b0ac6348a724c66d135a25acae4849f09425824693479d8c1a188c9d5879d1a4938fe048874310921b3c27083d1057138ce3148d208dfb1bf418d4e2d8cd62bd42b185651c6938a608e8df3909253926bbd6251cb53396314866c987f1d4c0498c3b8d9a13d261ac09301d930ce66f8cdd2bfe3392601c62d0c5231c25a8c6230c4e31c22efc6230c4a37620e0cbf717f62ee46018869042202f40e0416f841630d20a1d0270cdd04763a985df028604743a087430d2e1a5442486cf0d9a1cc461d8c09187e0ca41938c2917ae5e1411083cf16a253c42708c332ede0aac2af816e8bbf050c08e85df17e133f62b1820b0c4e550261ac66f135e02f44aa9096985b17acc0a85e496af36e46d88daf1b6e083cc2189b32bfd050e0a185df8e621d4a0a1c7530e8604740a18af916ae1d0434b86950d961b3c3668c2d0bbe088ca788cfd06523b447648c351d7533f67198e491c7e30d686b855f14535dbc3f3d813241a0b6497345df8e862be43a086970d2a28a41948ed11d923bac75d855f21ae1f9c03a976f090a3b6c2ef963f1dd9177e107855f30865a044d889ad1ce2265c4b585df2bfe3b849ff8ee6945321244298e291c66392472e8a2921ae5dbc90682ed2ee65fec72f83af0fb130b636686cf0e8604740a18af916ae1d0434a8d831b9636f486b80752ede58941068dcb1bb237842af87351bfa21a433a89ad12d657242508df32f2a37f46e58dd91bc2157c6ff96812bae36625abc143023a1d0c3a986cd0e62615457ccaf916ae0ca41938d2e96af38a41968d0095f3360c675832b1b79050eb12884910a63454b3a814282c34a0418392e48287050c08e874102c227fc7858f3b0abe3cba4ffc9ff0aca158c78b49ff9df615847804161823a27fc0a188492f0a2be4110942d0e821a543a986cd02c22bf6a2193fd099e50620a1c9ff10925e141d7811d0e821d0c34b86950ea61b2c36786cd0e622d4457e8c2d2d3a33ac0a184f500ea2d5a616cc2d064e35a42b08d54985b37f42b08de096af1d04b4e8d691ad6355410798432d0259e44d68d0d029225ac6b195ff2c7235920a1c3271ad22bf46ae8623044255e4a1687e7028660cc1b585af0cae46725a8d785079e02542704afd9a920c9c6ec496dab9e25b4aff4af99b960c9c1eb8d3a95eb38bc71685611c55128e17884a2947328e48e34a7d9aee158c6bf4a299c9238cc2b18e5c93ff0474b1287410e861d4c3988e491c7e2124bc28e5d0ac20f5c3a987310e865a746804973935e02f44aa958e823b589408e496f81aa257e0a7896e8fcf480c16c82ef0fce4b32482d5b703751f9e823910889f738841968cf889474ba416c921c88ab33dc67a855f19e5050e90f92eb05de411c896411d82861d043a1884910a6047427d977d0ea61b2c24387d708a9121e2438329183a158460d448797fa15845fd44558e86050c08e84fb2c261d4c36686cf0e3e5df4430827d0e821a5439a985508aa0ca460c8a29183a306c61390d70c525dbc33684a3090e26b44d789ff05da25ac4b388132b921f9cbe844558286047427d87432c265df43a986cf0d9a6154365871f0e821a545fb8bfd180e2fe45fd84210422435cbfd86292d0e5494bb783b518061fac2438bf317ea0bbc0d484548fcb1084bc544fb90925e141eb84fa8ebb1d742b0856518591d766158563186913ee08e81430e8613ec371cbd3064e301227dc861285a04740a187530e3e13ec1938bcd0c5260cc215967b176a2f24105905489f71d043a18bc517f62bd45fe411d9092214c68a811c89c303b4a7d97990453003c00c82150195047608e81430e821d0c34a873504520fe413e87530e3e1b2c36786cd09c20ca47628ee916a23b3442f80d50dc63adc86b855f00ea5dbc243940305da0b64177877f1dae1d74251890513fe0c6c3f296572d82093c10282071dc63a441588cad035204f432084312aae0e12251c55f0e6a25cc4b495c92bfa128c27d97ae8fcb3ba475b80d510be214439a96572d823b8c74881a908aa39b40a383bb12de05dc76e88bb0b0225ac30584f72bf9115634b885108aa0d148949047081d1d763068635195a04f42e946e3b0aa0fe2270c6951c4a396c21083c130aa38bc86b80752f8e11540a38e0687f30fe419395d887f338941968cfc845304740a187410d6a1cd4430820f07f209f43a9871f0d9a138419486e30c526154ab189ad135e25ac4b389d710761f945ab8ecf1d720354ab895fd093e128c27d8487280608a4176875d1025))))) (q (q (q (ReplayFast.packedGroup 6 0x5696432885110a635c45558c6d2a661e341a487730ae25ef46d995a518160ebc4d894e9132e5ab46da57bd8e8236c42c397bd16ad56966368851109236cc08f8d150c4e0524ad28db5082216343278830afa35ef46d857cf956654cab71d6e313615ef62b08daeaf672a64ad983c914f55ebe1d483a702be09dabd3c09f2f4b1cf4b9b579d833a10c4b3c5799ac9a03fc3d58d872f23606c63447e58fca36cabaec71f0ea559366d9981b18e958fe39e8851068a5826b3c84091b070694169442dacea10b2601c9ad12d657fcafe8beb09ee23a631f88e8885b300c5f78bed10ca196c04f8a1d143654cc3a18bd9109208842369785075e1cd45f8849717b61eac21683d72cf60d548e38bc317ba59345f4442d97de2fb4432865b17ce03fc9ff820b13ce10b45db4c039806360cb3a8dfe9b07300c24b8d97028e37ec32d809f15962b24a9987431b022124110846d2f0a0ebc39a88611b0637a41eb967b06aa471c6748da92c9a37c26c1c8611a2a60cc63d44a9895253d2601c743013e300c24b96751b055776be7889c9b0736543a08ddd0cc22b1c56295331afe2124110846d2f0a0ebc39a8dfd10be360c1eb967b06aa471c4e18da72c9a37ba6c8c1ff01e1360e42f8d950f561cd46f393ff13ce5b342158da698072124110846d08225e141d78743013e1cd432d820f10ca125c3a098332cea0f5cb3d83552c12300c6cc8c7d1b0637846758dab088a051c06a983498072194107865b0e86027c39a8d912bba300cab155dd8f5626c44d698292bb936463a08c691ada36346c2972b0c5a111c06a8193238e3644507560990ca5824bae963f18f95d763d5844510ca083c32d98532ca660a4bc88da2ae6f1ccc3a9572b953e2a74a9956e983fe03ba813c73f0e7a409a567cacd159e1acab71c91f3012471ab6ec865041e196cc21978b2f1a26b40d7889aad6b247c5538aab1b0e54cc0a387b12ba636d419b91c6ad3b36ccb1d8d869af3192c6bc56838b0617a2b3dc849085659e40f9846cacf31cf4428840b081a08dc1a682d3004a54cab1fcd991bd658ee0a38d14ac730f740c5519d87ba46720aac21b10b2214442b88490dd609ec03581552b82080c0c280b70322045c0dc561787be1e6cb5a47db8f2a1f6ab04cd951b1e594c6cc55f1823e5c82aeed6cd19ad57660ce84312b6f0d1420555b3846608dc1d355a5840e558c4d889af117e2554abad7d702e555c6b6687eb083a27dc4085541933a2702a92d6b30405125e4249524839f00cc0e78496aa4b0f1cbc2488b896a087a3a4c749111553ee3ba85cea837084443483b50cea1ec44d85403869a102a9ffc85f0efe1f3a9d5c017004a032a966c58729cd48360ce80ea885b212439a842d29322f74b668bf08f6327a43d887752d05480e1b8882ea38f214442985830f1e1dca474c5870c05046e3d581470782083422089b1135a26e445f891f13d226ec4a2817302ee0e641cb981708be046c02d83f111d24fba8cec139031544b6c248df6826f04dc06548e991d2245c1a151299092214c1ef87890fb144265538aab0d65435e240847d0bc9420eb9596e2a0af415c062502790a63cbe0b183ad299e3c0611b84810ee21aca4dbc3cf2c7609944db4ee787ae10e42344ee1943628743594edb95922b2c3594eb3956a2adc3594e49958a2b1c3594e3f95722aec3594e33801e00640e380ca9c5b0d241d44e2980860262554c7890fad1ec63d8814f10a2214c4cb891f155137361a495bc9af31e2c4184d15841e047caba8c0a99db052484196830b4e5e32672c2350466519a552d7b3052e2a92554c5dd2b6615c419b8772954b09fc9464973b0ba517a3eac58329bd1f463ea88350fa1222630181a70a21087e2c185e4823b57c414f9008813f027c71f811c82a3087c331409f82a2027a27dc4fb064e0ca4692409f823a38fc04f47e5865635e204fc09f1c521d0cb1284a3a836339a0bcc4a32f79054604f8e290e8658941fc409f823a1d043a181790fca047471f8741023a38a40bc8151013e1d0c42488531a2a36820bcc09f1c5204743a1817912e609f44448da092e7047476d874302f204744b98329013e222467f4973823a3b6c08e8e29013e22246964179813e38a408e874302f209f4b0288899092214c3cc83e10fb105e608e8edb023a027c4448741187e05e410888690cd638a43a1873510a6337cb0280d51dce55c43068dcd19d61cc4bae48898e8621244298d8119a60f9c04887d90da60ae20bcc09f1c5204743a0874310921cd44298d711b6236ec0bc8cd9187e5e3c6d78f2f2b9225ac4d6882d307236f2416c86119c905e642488532db9027e08e87410e86027c0bc87e58fca0ca461f8e2c8fcb19ac61f880482f3027c714811d0e821d0c0a88179064e387c61f84a58ac6386a0bcc741023a38a404f81510e8630fc75941519b62158c61f8dac813f027c13e969c813f047476d8743013e04740a882110652219471488511092214c7018675135e25542528af90e621e7c0bc882d086610f43068cef189e1e7605e9090894b21941088675135e275c21087e50c521c841d783b52d8233b467783452b79054608e8edb0e86027c08e8e2902a230fc4328c4b1a42129457c873102f21e74219843d0cda343c4b98c54894b1d0469188650e6a214c7198e4882a33b6c678409f90ca) (ReplayFast.packedGroup 6 0x1fc46db8dcd8b1a537a6d1c3cb1b9931d62c687728fcb1d0c04f8de70fca36cc39f873d1c7e2aec55c885307ba37346c783b518ee36cc39f873d1c7e1d046ed8c752c9a37ac5ab8da3082a5e2c2b08dce9b1b37cc0744d8587ba31de09884e69807082421189f32e924ffa323c6472d7d2fae42f8d711b36361c22387eb0f565ca212dc1490f520834433842313e627b449f899713d2096a5abc43311d127be33095cf0fe255023b1c2070ec6117a4cacddb1b9e13e46f240e9ac4a03a23f2c7e519c123a639e8851069a582244ec11f041a108c31989f30ec724fc4a188bf119255d2216caa1154654ca0adc1470f565c82074c743013e2144424842d01d22f6450d8a1d17de2fb439e953302b61d8c5db872b2e6d1d8e3a08be517be08444328a1b143a54cc428876317e22f8c31585611806558a3b1cbdf0422219450d8a1d2a66214c316981b2ac60ebc1da89b10f1e2f6c4cb83491c5a471c44e415b8e822f945f68bdf04222fbc5ec885117ce056c3b18bf117c6188c2b08671135a25acafe95ff09ee61245f5476397be084443286250ce226bc4eb8ed12f3a2f720adcbe70e822f9406a8bed10ca286c50e953317be214c5db8c0b0c4e26c44cb815b17e21e343b18887075e0ed45ed83491c5a53a444ed42702822fa42b896aa8ec71e345db88511092104420a883117ba588c327415b90ca302c4d789d7135a23f43138bdf10a21cd4429981b1da20ebc1da8bdd069a2f6c1d383a9049e07ec18d82bb081d03a62168743013e056c07496048e57192c3c5873881d303a463d87411bbe37ec6dd8869041e360442897a5106e19d46eb89ad12d657f4aff84f7225903a66c087411bbe03546fd8dbb10d2083c5648acb2a66111c42880e91bfe1cac6eb862b0ac2558c4d6896b2bfa57fc27b88e91bed1cae5648acb2a661cf46fd8de92a9636a4219834d2cf24f54a9c40e99bf636ec434820f0cb62b24565953310a618b40749563303626e41d790831c5a0d243c78141284e22e42c381951bed03a66fd862d1b76108c434820f1bd2558cc0d811f136226bc1d79083117e255484a81bf1c5a079c05b81f503fe05c403a80e882b710b43a1809f2f4e056c3b184a28bf313e40cb87f10e5627bc2fc47639b7235fc3b18c790e82377406a8661158a2b1ca99820d10ce110442888490e6a214c6ea843d2f3a1e3493888311b4e37d430681972b9e1fc44d18939137e22e43d581411b2a0f2471647638e82377406a8ac5158e54cc10683c110ce110442888490f1a1d8c4ca8d95028e227441884110866117c6d3894303265b5a44ecdd50e8237743308ac7158a183431f8df5032a13e4467889d133a247c2f995d313df15c419b9426932b2b1456395330f1a37543a08ddd10a60f241a48e2d238e509c0fd8def0ae2161c07596ad1bea369c4ca861f133a573a3b1cac5158e54cc3c687411bba19846f3811f0ec636540a381731176247444d95d30322064c19b80eb1b4d1d8e5628ac72a66214c1e483491c5a509ca7481410ae237bc0b9814b2d59056ebd38851109231dc21e815b084f1e84c0c415b885a5e9c63b873f0e821cf421e8865041e1d0c04f884916ae0f040ad84270eea1e34b958eb30f561f3c4f7888530865a8c2b097ce884f0f0422081ab10ca083c32d880310a2212439a883124e218344439563136226b445f891f12d636340a387ab02e6574c4dd876301f60fc4213415b813e1d0cbce873f0e7a219421688532f66056c3c68e3f2a6612045598d85154652143118a0d1585056ebce873f087a0854428884910a620c4938860d2ac626b44cd8dd30d5a0d24a138ded2af20f2471694e902b537b64299027075a056e0ad85949ba71cfc3a0873d2a663acc5598aa32b9e2b0a5abc43d1ae22a9c5558db11b5e1acc2b0878d24e22d5a6d2c0ed1b2758bc27a4d85890211f4b448abe98ef083cbd3842d0e86027c6d290831bda1d046c295a51b2631a46398c71028e1584a0d98432dc631da6c9c75b0f42166c3a08865041e200c3a188511092374c20884151062183431f9563136226b445f891f13d225ac6c681470f5603140b995d30f9e1ae407d834329661e0a6c6cd6d1b1a362c6c985612bfd374e3d087410e8621444249773110e612c402860d0c56185404a88311ba61384076888f04925e8aad2c73f0e821cf42208eb32e56051cad2953315322924b5180d52db956962208a9b14962acc06a85612db936163a0844110ca083c32d8851109256943c697d3082220c430695630c9e26c44dc891f2c4636146358c6918ce31cc0a395d301aa0fbc45c4d85882a3614b1d8da2ac470d34b1155a58e7e1cf471f972b028e34545258a492a6537b6432820f18da5a74b5a89b11b5e18acab14da58e86027c428884910a65eccad287411b4a1e84b1f83490ee6471c2b885871bda104441885bb07020e141e497d793aa093402380ec9bdb0f04bb98947100a612c49f8943012a265c46480ed2d5a02dc63b90971bd958fe39f87410e7a0f042208eb32a66120423e8a9b14962accb4480d50ac22afc0a496dc9b4b219410788511092214cbe984112c7e5f5c3c6834910621dcc30685712ac6193c4d8858d132e5ab46f18da52a9631dabebc73f0e7a38fca998a4b2a962a8abe9c7410782221c5a88ddb245a373abdec73f0e7a38fca998c0b1495)) (q (ReplayFast.packedGroup 6 0x1eacbdd95330fd626f462d91c70f623172444c865041e03a40ad8327088e027c42482212f0a11b41d783c707ae0db41aa8411085631dc3a08889152e2a546aa8d0d1aba54cca1380d5028e161c4478d6491132194193862d2ac626b44d7892913ae0c8c4448d1714ee29e468c95330b0e509a447c615032a283a444c62d10ca41ec17b965682b759d40ad44979c6e222424b848108fe180c57848898e821cf44288e39111e161c44445f58a22180a24bcadf2a65056e3a1809f10921cd4bc283af02b660ccb3d83c707ae31fc6488c8d189e320422287ab10be196c107985882b72124110846d2f0a0ebc3a180e9013e1cd43a084972cf60f5c1b683550bea2bcc57b8e5d1c8a381c70b9533284e217c33084450f56056c3f585711c9626f48e389972d5a394a2fac20710ca31dc2fa8e0b16062c047278d012a66509cc148587136228dc72c45f590ca081c39a862d2ac626c44d68997133633e468a85f514e260a45684d1590ca196c56b984515a517d6a999427238e15c42c396ad0bea394267cccf930523812671c62d22c25aba63bc86512bd31d616f90d498d31c5c1684c0b8e2e58ca4afc20f0c4e257c08f8c0b1a2a0bcc4d781e712aa06e2619c41f023e18c43b14beba4120bbc88c415b90be056a5a8c2f105de42820adc207023e1dfc0ad4acf841e610c4d889e910ca051cb4d90572d012b2e16f91be955310c45544ac786aa0d7415c495f9a2a079c4af4aa9869a5dfa4d9c64125991dce3c6877292bf047caa148c194560eec582442daba6248c48e88851182279c33881730b5a1f3a074c0e9085a2124429970c8fcb36943a945ddac4a339a273c3492f5d128e5578aad0d6510b6074884910a61f7c074873f0e7a1d0c04f884910a6128c554842c89470f6c074442d8bba442207fc563094226cc33a40e98e8603a407f842d1b1a139cb02442dac4a363407f80e90e86027c251895f158e024410d873f0e82130442987e5085a25bc6e3442d8e7e1d042608735159610b44b78741155e2ab46c49533100a506a216cdb11b5a158c2164acb8e7e1d04260896f1b8926ce4d995c8958f1cfc3a088530faa056486b85eb2a6629f600e84c492bf128c07f80e9012f025c8ce44a38e7e1d046c680ff01d21d0c42984a3026e3fdc53e8acb12be2b1c04495a90796282a565c73f0e7a03fc0748743013e214c3ea90d70bba2a9ca994a7d94fa60ba4afc74312be1cfc3a0873d013e1cd421685dd28362b3a563c0e902ae03fc10d8139295525be07694c120d9257e6da8ce3065635ea09bc21b026d23f606a856312bd1f960ab83d12b7a06141b182b889cf02448ce4137986a024cab581ff01ae04cc09b818681ff589407f442d9ae236c46da896f1b0d0e3e413873282ab03b4b17906c81ff363407f8dfb1bd21d0cb02809f0e7a1cfc76d8acb159203a40aa8d8518f505566dd88690422024410d8acb1592214c3138c0b135e25546d183dd02a90c6e27a962f0ea503fe0748d8d0fca1d0c04f80ff158a2b1c6dc84a3043602441ee831b18ee31e218dc8530e7a1cfc7248da31b2a0ed43d583dd10ce1d046ee86611afe111c42887350412300c6fe878d16ae369c20a819308be24fc4a1893b0f625b5c4dd8def02821fc40c28df505720d8c63a40ff81d236343f28743013e0c6c07f83af076a114c1c78131085a2a7c54e84e7159d0e3e10888650e86214c1c786ad0d5e368c6348acf0c4e302c10d8091135e25540aac155055e0924ab581ff2d6604ae0958184871f1cfc39e8743013e214cb9585dd043602440ab97b32b7a0614a998345022e292cbec8aa281ff027c3a180e91b1a1f9418d838f026210b447e86ad0d5e03fc1ee84e681ff027c3a1979d04221104432865b0e8221444248735159e1eac07f8af9087a1e3493888313096183433689ad12d626ec5a8832b18652d466b787f11af923f607481311b1a1cfc39e8743013e17740489638885b04c4109873f0e7a1d0c04f885302ae0f2c6d18185012217721c7c09f0e860c6c108844110ca196c39a838f2f3210b447e8b571b6e0cac5f583dd012237346348c6b0f562d44aa68887136226b448f89bb07e258341ca4dcd812208443138c0b135e25540aa82b697d731345f58cd69b6f319c6b78beb8c4e10544434acf9ada0cac66a48fd8e7e1cf43a1809f0bba0f7404888fd046608c415748fdaa6651d415b45dd8bba1acc53d8a988bbb2a6c1958a6e885b1cfc39e8acf18fa189c4438411082a23a46d5438f8e86027c42981572f660f2c6d183a92f7a54cc1a289b9149610b44a28415128d0c6e39f873d10a62a9c55586b31b46361c5f583b9075e336418d8c7718d90c6e4298aa70e7e1cf455586b31b46361c3d58d710e8236c406a844710ca196c39a8627181626b44dd831b1b7a2d5c6cd81930fe2283c6db814f1b9a36d218dc7ab10ca1cd432d8d71088e302c4d689bb11fa26c44cb862710a21dfcab887e91b3636dc1a681a9081e0aec16980b30636182c1c785710b1a17746da4beb90a62a9c39f873d15561acc6d18d870f5635c422387411b62219432d885110921cd46e7979d1b362fac6de843d0f1a49c44188db70c1a27bc6d74beb8efe2faa6e7c853154e1cfc39e8aab0d66368c6c387ab1ae2111c432865b0e6a31b41058c0b2f3226c44d68dbd0f6226ec5ab8db51b36) (q (ReplayFast.packedGroup 6 0x58462a8d2307f2081c4328e6730861d4c4d78d2112aa259c3f289b482c3027cbd381551a32056c39e873f0e8203a408d83290e862164428885710a60d643f2858b0aa21304686816125ca4eac1548c13057a25bc5ab8e8a8aa31d0468c80e90652027c3d0858b0e861f9412482310e7e15449d580cb2a6600648e3834906ba0d5c13d8c8a8b17162c41d8ebd0ac63ac22c5cecd1d8a157c75b4551813e092424c82310e7e1d04074832901da154400d976f05520ab49759693167a1f249c74359813e5e9c0aa8d1902b61cf43a080e902360ca43a18849191e3224b2187a10fca139c1ac8a0709c202dca99820710b2215c03a80e701ca021402180cb00420294101814102ca0f241a4837f284e0e0c2088571022e05c445d88bd13262554b5681bf1dba18ac7604359aca203b4b7280850e7a1cfc3a095330b16509c1ac834904f60ac22c5c08b0b0e162c28696b3016a51fa1acc5cf06b2509a503c84909c21e849d580b7013e1f9468c873f0e8203a442c885110ae212403a80e701ca021402180cb00460294a998203238e2d5c0a08163066e09ec15883af06aa320c4188c890c1a081c0bb88bb117a24744aa980b1cc2563c73645518e82590c00d84e796a62d042b08b4480371cfc3a080ed2ede214ca99801b0bd65acc0fa80ee82ab056cbd3873f0e8203a408d8329064e1d0c04f885302aa29ec27d8c551a4629fca99855107f231dc1d784e713e9154606a8661023e081c1948327088e5afc31d860d1a4234a405e819509f206e4461896b1336226c2a88a07028e127c69395d71a051f9639e82d105a610cc057967882ab056cbd3962502aa1dce04a87e482ab027c3b9824919f208c439e874101d2046c194874309361d4c6408d0d208e032c9d5816125ca0064a9982a9057a199c5ab81551d153436076912505520bcc0b093cf08660b42640cc81234a462c26c8eb110763ada67cc23106f60d8c09f80290212509a643cecb1d6a158c76b47738e8621243b9809509c30ae41e484e08ee71cf43a080e902360ca43a1809f10a2214c6478c812c86321c67780ed011604fc0148109020e1dcca994cef8096032c653c021027d323e90b82ef05b2449482392e499175a4c97587c927060b6c95a4c83ac6e47cc16d91c09903320408f8c829913329465385611959321e8499147208e0bbc84e4c83994a329c2af8ca299033b2c75f855f1d692b5e3a0885910ae214ca99948b00365492507c1f32c5126ce1a697be91d31cf439f8411083210945ae8b5b1d2a23a4359495f90be18a4ab1472b878218ac44345f990ce0f0461944978782606a08dc11b2cea125a2fac5610cdd125e24b811b0e8617d4c198c8e8beb125c3a18e5f01d2027c08d8e3d0e4250b42088849017a17d4ac38e5a8beb18d4103886119f2415470c44978236056eb12815a82371d0c074809f2f4e046c7138d771c7a125c64785f5082634322fac20d0e82391c2b088690cea26b44cd892915fe2beca9988492f3a10f43c68e1924e217e472b44978e82391c2b08869041a2bfc57d95330c5602f433989af12aa42445ab8e1882375e9c3a180e9013e125c2fa811b0e56104c4af95832f3a385a4afcc811a291cae39583c1041a219c04f845f128624ec49c892912be560c5798af72a661abc35687411c8a21245ab8e17087a1e3493885f91ca9257e3958741013e32246468d152d7e183431d8c8b2b9e3202395cc872b0638ea08dc5f5092e1cf4074809f02361cac4af8411082626cc68a8ad7042a192c756904729dd26ce42888491af232024afc3c10e822144443922d0c222b8c6448ae51c8626cca99472b813e21444248ae115be321c3959532823703a42fa832d092e1d0404f895f141e0b6c209811b1a2a5e7456bcad715aa54ca08dc3c10e6a1d6c6408c8302365e7470a411b8cb6083443386230236558a641c7412f3a31a47008e1319de0f242b092b499032d5c6404a0f8782221c91686231c81257e2fa84970e7a1d04074809f10a2380c6438e3712be104cbce8e1092bf38d41e088872ff6183c7158e39012a283cc2445f5892e320c2fa95831c4917d604f8adb15b254cc70e87411c3e1cf442885f51c42192c4d9850d2856388a2fac20f0e82387c2b09843135a266c04f862315b62b64a9987411c3e2124bce843d0f1a383493895cf1c45125e074809f040e345c43383c1083e117c4a188c9092e257c68c8af315ee17d4a994d198c8a5afa2fac73d0e82214471d80bd0bea42445ab8e168beb38ec306861f1caa161c3ac85f492bf58941e088671c7630cc725449790ce0f0410380e9083e117c4a18885013e21444af8887146e183431584969a2f03a404f8e1d1a2e58947124d17817a2b6c56c95330e82387c10385610c56610c4d7895516ae563c7064d15949a293ca994d0daf3a386267ccaff15f654cc3a08e470ac25a1caf68e57023e0d3472685870f1e509a648c1f52dd1096e1e0825a98ff0f0444e4c538c5a0c8c629893105ee2324ac74c53884a0c8c628d4812d812c0e27c92dc82b759d40ad4a778b0654ca522c1410759270e06e8ea691130f5c234415b81d2056c19388490e6a22243a09785285a0f5c4e18d68941f2394076488981d2056c19384470e86027c42487350cb6083c43288892faa59ecbc2942d075e0f1c1eb835518a231945228a4718a6) (ReplayFast.packedGroup 6 0x30de21189ec8ebb1d746188c3d0abe30da0a1c1930285333e46083b5144533169cd93a9099e4e4a5accb5907662c5265bc3f1137532be316962a99330674bc0840a991f216442b810b2fd9322e0d297ca9913088c640c0dd01dd23ce479893a98ef0ab415483aa97fb0ea415583ac89cb57342724bf797ee2ff201ec041007a462a631c853075253b41584c2190ce117a2c8c85321ae17a4a9985912bc130766568e91083a3baa600cc011982105c64c4c01b03610547514bfd999e3d3a5fbcccf1e62333c7a64bc990a2182c3048bc90b2e209c1c28bf3821204fa5e4c851109218fc3d08830976b1b942644b039606182a5abc0dd0aad2d5628b80be960718242c4865695af01bca764a7f8b0a17a2513c211144d28a607d887e944f082c1078bba940f41f4b4c49b58ca616dc30549b3a5de0c1c9454963a7ba4ee426e9062816b02d4015493182da466a41dc1f52f111ec654982b68e7305240a38e768e2b07d46c846e3984a081c6564583a8524ff4a1e8f1b288115462b1856116bd0a2641d855105123cb22a8c869110e5a54306862b0c123ca2270cb791716157c5b544c18e2a1442252c85910ae115605280a304050c8e02985bf2af9070689b82dd25e901b603684c480371d0c0e0809f00361294044824d0106024c074832306520cb4228821b18961d0439e866729e21304a6084550fcd130639e94f10e8233dc04f8a7114e603a4625965101de035c56b8cfb0942115496b82dd222912963a1801b01da129418dc1370635129600d821b03820c8c074845101e203643a0809f1896199c4b74323ac4a0c8c00d849b826e30d4049831a8647070400d809f10925394191824d008e027c4ea80ec890f5dbcbd443238e7a1d0c3a080e9191e0fe47338327064504ae0a9812b00550d6626484f2864738942528e1e83870bc496441c18236006a0b0c1c30195046e04883dd2ad607fc36b401bac4a03a43a1811b00360c8c371884901d2584cbc281c110ca0ebcb09942d306610acb3a83c702c230245dc8bff17e6082cbdd41c1909203a4b099785075e50b42159675078e0d5407496133066027c4328161143e2884a9991c703810c8e603832717a9070632d80e9013e1cd44328161143e28846048c0117ea2fcca9987a908861fac3d889bc82c30c9c5da8bc918a62f5a00dd62501d259dc08d87432efa027c1ac88e90e82121c39e873f09361cf404f88511092006c3a981610e65006e074967702361d0cbbe8323013e0d644748741090e1cfc42487350982258c3f2801b09c25b94514401b8e86046cb3b80e906465df404f83590e6a1d0439f84c112c6121c39e8851046209242a88a2117722fec5fb801b2a6618ac20f88e50196160c0e080a50c150d6639e8849012a1d4c270873304920d64abe84f486b32144424816106b11306bbe893111d2158c19184c10e7250642508c0092c7219404f8963143e28846048bb917ee54ccc0d91c7076a0d245f9496381d2027c1948a2b144e30a45dd953318a6471c1a68c148937323ca21824909364ff426e84cf210a5dbca0c493197fa0ca460e48e997f20ca460c473990ca0ca460e8bbb1832308410580fe8647301c1948c2682b70d14075815583f60ea208dc0e90e8605540ad811b3066368208dc15b02aa1cf43a080e902360ca43a1809f109260ccbce8b591d9e2d547498c692a660af4b9b8837087a1e349388ec70a1a2c0c772415b82aa1d04074811b0e862124191873902aa1d04074811b06521d0c04f88492ffa32bc5ac8b55040e54cc47483591a322d5c0ad8ee91d8e3a4c05e862b12c6563a474c09f02aa03a408d832910925ff45aa8b592a6632bc103873d0e86214477688e91262561c04a8ee901da1d4c4308c530c5a02dc823871f1d26077c4d98ee4926303a408d832910925ff40aa8eed013e2d545ac95330e823b3c657873912625894774493186523ae4103873510c2314c07f8e931dbe0d348e3483b998a32dc2af8cbe8e73055439e874101d2046c1948743013e212419197fd0e7232bc5ac8b551db2025408f95330ea603b4823877316ae3a4c64f8ec719de0af4318915d1056458a3b9c73d0e650c8e1938da118c6354cbc2942d2cea10ac10383c71ad6347468583230326051cb6b89308e73055439e874101d2046c1948743013e2124bfe8caf16b23b3c5aa8ed91d72047ca99873916ae1f947498c9f057a064c67e8ee92d7e18ec763850d1dca157c5814739813e03a43a1811b0652055442497fd195e23a476c8eb9023e1cf43a087392cca323c8cd8375279d1ce6074811b0652055442497fd013e2d545ac95330e823b3c39e874310a2088cb5f94f10e66195476389b30abe10fc5e3415b9d9e3ae42af8ec682ab214442497a702aa056c0b0c64b0f421ce20add7a702aa560ca4c82150e7a1d04074811b06520c9c3a1809f02b653c421e87731a460fe4690856119062f1c1269515011a03b20adc0e902360ca4bd381552b0652643a08743013e162c3f2843d25ca0b6c9e74155af4e1d04074811b06520c9c3a1809f02b6055468c816106b229ec62a8d2314fe0fe46909533040e02f42b0862b16ae610cc168d0e86b31cfc3a0884910a6025407693ab09c208c412495330196006405180f103ea13ccb4184c882c35e9c0aa8d1902b61d04074811b06520c9c3a1809f10a2)))) (q (q (ReplayFast.packedGroup 6 0x5dda694cd290b5e16949d24d29a72e169c9c84cef850633ba64bd2a105ca4d52642d32d26ae16bc8b74af5990a411457a9006990b3214a8e91ae990b0a7414192449827411414d90068027004cba14af5853a0a1480d496f8ebe1e0a49ed4dd0a0123061948cf689a3312c1fc858b0aca0ca470141cfa66e4cb42689042817f1d4cb3a811b10b21cfc3a087430e6202fc0748c4b12de37941148666817f214450787432546230439894c10e1a1d04472873f0236545438f9675016e37cc05f8411105610f4b5f86092ce609dc33381cf0b16201457a8c131b06598c4a1893b127a232449488f5190a0c0484b82bd1d35304e69889959a66158469b41cfa082474c9a58d291826325a05fc731298237cc4288a0f0e864a8c460870d0e82239439f811b2a2a59d442c89951b4a08546f29579039e4c7498d903d262e47349908c130a2e1aec14e80be839f073c2c5880508263a6474b85611d39073e8e9929f05c2073a6d2c7430e821cfc41b967327562d6413b86671b4a4c9481e91cd1c164c824cac731298237cc38a8a0f0e864a8c386874111ca1cfca8a885910a2088cac196bf1a32600c6f29579094a209c065804b132a37a45ac9325207a4734705d23f0d72304c1418c8e9c0b164c4034e01a54a4c8417091d69bef0fa40174df5814a032a6f9cdf320824d2c26e932a9be737cc26c84df207d37ce82284db2661379638a8a0f01e219a403641cfa082474c9a58d291826073a6d2c79f1bc9360e77b8efd1b063c1c6d284f9205937b61df83b11cf537963c695329b9f0fa41aa983c9a5334a480f4dcd8f2a45aa6e2cd1f1a6a34dcaa88c569b4b3694148829d235936968e28283246d34a66948291053a46d2694d21b05064a0a67cccf9205640d426c902e99f360fc26f8dcc99df016c6474ccf85ca51f264bc6bd191f00ccb964c63807e16bca684c1380ba016c920482f86b620ba3b8c77119f12f265e48cac8237046c3a94bbf977e304a5accb59194636b420c8e8a985b30b46f69331099a4ce2616d32b266a133c9a54bbfa8d24a9c17091d88dc72efc3714c13a5364c8c17291cc981b420c5ef4bc99d2210646dc4b5996b2107c20a8d9c96b331bc2098c9696ab08c4124802a944f420cbcb8bee918310cc20646e3944e1b8a41bc0150046032a144c28916b11f6e2a18b608b2b0da415b411b8e86046a2c6c3b507823032144cccf078223020e3c8bf2d09046e08d8289084e071c04a8da4838f0a24213843d2b061f6c00d87310fca1d040e38550884f10f44288849084d071e42882890e1a1d0447298490e621f6cac1858d01ca1cfcbb796e5010a10f410a801b10b2215c4248853038e07ec2ca883103ae4d1c3c68367025a0dcc2708c2d18260e9c0b245958fb60a24ac188510e1a1d044729849018e1cc42c680e52dca10f410a801b0fca209c0e68595055a374c41b93468b2b0e144ca8237191e1384a3f41c790b2215c42982030bd6071c0cc8595100f4d44996933f1e364d3a2c6c21500361d0439f870d04fa03b407888e5298201b44b7934726a64cb499b9043267e1aec02e8b5485131cc43a0873f0e1a21444248853051202546e7871501da08c412493ab019654cc4038019094a1e34a768223056e0da41ab8831284e16342db84f48b1b55f43278d2909dd0a263ed801b0e621f943a0873f1bca0214b72976f2c4a0a246488551105620a42c685d306d60dd41af8c628b1b4d1c9a9932d21ce4d5c9a88ded0a6216a47784551a68e4c7c95090e705ce2012144d6250e821cfc6f2976f0e625b9404580850fb6006c42497fd0e1a214405b80e711ca4eac0658023094a0294a9981411b8a1544208882b05124d1c9a9932d261e4d446f685292f990a2603a83af268e162c3ae97c7051115469d587310196008ca99878d00421f6c2c68551263e374c64f45518e821cfcbb783c90aa205922c6c85110924eac39880cb004654cc3c68831014a1c343a088e50e7e193c677860b0b1a3c045e482ad070137b626984d9264d37a699092a523ae4cc49a1933905c2145c2668dbe932b4a7c98e934d23a64cf4995916d05c216bc4ca4de58fb6006c39887410e1a09f44298dcf0e2a03b411882492756032ca609533100e00643c694ed0cce0adc4b7836f22de4d4c9ab932d266e410c2d786b92f35376eaf987e09ba74c3c9a987c926ad373e15982b901da0f24b3994ec8fb7212442983df0fb5373626d92d09b8b10cc1a68cb49b6b047ca894c9d9b6a32742098c789b6f212442987da9b6b107c20a8da6900f0f24ad988068f4f0f24ad981632fd238b43d34d839c5e0af474e4cb5aa72360ca804c85996a325c64295b118dd364620f841517b936366c685290a324ed26c6d3cb0a2e4eea276c47d08f613b25dfca27041a08245df4cd199a2105c2118c9c99a33abc20a8cd0920b24144094d85acbe194a581c1a316052d665ac8a3e9afb017c1314d7b827a076a6bcc6332b3935de42f94829adf045c0b94c5198a257a26b2c61713dd34a62c684c89a2f4e7c4ccc999288d34563098caa9a1f0f049164d0d842219d2685c02f0d6533f64eb880c95af216442b8ad72ada09ea67cc1130b3105561a28155081530de0a38c369117214c445874894ef108c3954931a10a24c49cf45e58ec23ffa2a8c8530bca435c53b44e189c215445b0856516d9) (ReplayFast.packedGroup 6 0x1c44af54fff8cc2196c2b746d58daa1262051c0a3015252a2382c6610cba1c1427e4ff780f6229c4bf44ad8cc2197c2564f4f821200aa7a6c7b329bd3c6e330865b130625dc2b34f018ade25e446e4e978cc2196c74b4ef18eca0d02234c87108d13b9e4e397229dbf0844ac84ed981f203dc07d95dc9daf1d0c0944ed581665daa759c0731d653b460fb855a9d97027c3ab4ec7a37a0bbc16c90d89d8351b413d4ebda216445c26791329d671bb42624247a23a091a72bcaa51cad3abe3dd85ea9d53100cb2d4e998e8652e474c832081bf006406f827929713a763948e9d0a213a9ebb687291d3b037ca574e9b8b6e568a74cc0df05a93a5eb588e939c86159a72fd7df065d390e4bc894c91d723acaca4e3f8fd218644064e339e8e105c75445938816045440087fb0b2538b606a95449c4b21dc1ed806487ab0f54ad64e138f661f5a705c4b5299a07fc2ad4e0590f21d5a701c4b509e537b643b97849bb712d4b334dcd8046144a3f2c74106b721b43ab408190f652da03fc081000201fa14dc4312cd90a3e3f2835b05360a3c8d745158e221452483c6e910b50386b64802b01c2019c192427f84fe0a4c92c43198cc2111c39d8907063106160ab818494fb1a9453e4aad955a2abc0154dc59c864cbc9ac85af22e11f9698987e5239535664338cd18422376a094c8730ead048e0948005024532ae150828b24a5317e62f8d5d0c26356260eccd11839189e313860f1955317e3138c5e9b6f16bc70a49fb82a627ea6d1d33121d2148c9a14d5184225662506c60f141934f63db96829a0b21c47734c698f7238b261cc3bb3015087e3db821e95531cecae44a0b90ea561a44cc7b91b4520be3fd8aa88fab1fd4c24478d8f6e1f52347c7bf2fd119f6376901489af135c34744278a5a0e7205fc0bf0ea50d6e922828123ad046e682811b07720efc73140bfac4a02fa08dce7b07623ae205fc35b0236109c6db801b017e154470e8853105e19f43c6873f0e821d0cbb78e51185a56b46828e5f1bda162a33ec21b20321b3433e8c912da120be429930f13ea20bc42bc6e70e8656a2417ca0b0756010c64847e79056209c1c347e5850a48f23cfc79f05360a3c8db479fa44a0a049464427884e1d4a3c6c35b1b6e38923acc8990e2f3a4c29585330a36441a1cece130e2e0e747634717877e0f0c60d44d18e46128ea888488890f502489885232869109e08d80bf0e86394439887410e7e0d6c6db801b0e1a021c0498e1d1c06214cad98f2f074e2ed41a484eb08f61aca1cec3bd18710d6e1ad882f0e7e02fc3a0839d2ede1d0c39e8717084e1e7c3c687a10f2a0db433e801b177e30b4251442790a637341ad84272c4a1d041ce801b0e861c5c4178c69100a4d1a1adc73f017e1d041ce811b0e863944b3a873d10a2214c39896e50aa213443c687a10f2a209cafa801b06b6121c3ac850d1c090d6e1ad934507d1154602394f689a3214c8b584d1084e1d0c39887e50e820e7400d96250aa113463a187310fca0e7405f96e50e7e1d04bb7811b1ca259d4208882b087a0dacb5f84d1185a174c72b8dc489a303a4252cc4b09a21f9a213c39d017e216442888571092010c07280e71c6605f425282032ffe032a1cec753017e0234043809302361d0c72896750e821cfc39e88530e6253dcb128dcd00360fa47978bb509d611ecabe8e0b0f42109c1ce8c912b1a20dca1395610b6e161c9a893471cae4cdc99f85431a79353e2948519265134f669e8d510c22353a634d47b18d251f417190ea9c6b38d471f912b05c64872749ce930a3a14b49fc4e93a222145c8904e77a7ba0a2c9334e67a7fa398629a9124803b005400e80988ccf01a43334e5fa42e4a0414294429cb74494a14852327f939669ee9267050a47da72bd1d526a60a149214ca99dae32a430a8ed49cab1b34b724e5382ee561422d4e5180ce3692727c6c900825752726d0b30a2e42c2725d4570b4a46aa723c517219d2f2e5e596031a49390672093209c8b14c429a932a9c87390c8b985a922d1390e2d685ab266539068e68285247d38ce05f80e710b2215c08d80430132018c42888491c8238cc4184e41817e046c021809901ce216442b97c49c4b006c9874c9d9c4a327271fce3525d11d66c03976d004253f43ac4e3986ae0eb271bc223031d0d6e1ad83e89c2f1b9c13a4af59c2e2bd269cc5b72001341668f8d39076a341271ace3505ca56d271ad0b305d64702717c6bd09ae389e02e8c8e86b70d6c1d64ccf99b22f0c1e08ce898d3333ca3d482f90a221241b492028e2f2144424871718d210cc4178cb49c4b333c8e182eb21693276979913505c6489a36bc83b0dad2f2664e8bc89c470284b884e21a20247dc17192c484ab0fb412a40bf817e03b262fc60f18bd3876110843929fd0a6614c828324b9386602f94f4817f02fc4298dcd003534ce1838d329c2f46e481090029c2b5d4436480412c35384e5e68d4707823482708d1792302168c8bd40bf817e1d4a706c3bf0772361a09bc21b030d02fe05f87430e7e132c08d88532a2a59d450787151c2213d46d2847b2c5e382c3d09783026e38341f489f526261af48e54e1190b2215c83896729c1b0fa44fa903b247a33bc8e54e0b875a08dc1a495609c0727d49874de9870e0e6c1c24da58dce09da6c1d1db0d8e1b249994d338522)) (q (ReplayFast.packedGroup 6 0xc8e3fa860a84ab06a4ae341dd9f8214a47ec418f8a2e14647e341098ff21ff43594103802a009c09f40ad8022329a030c52f0a6655f40278f7e80af3fb4030810900ae198432d80ad04aa1c140ee81031fc60c8c256895912f2159c299818f1f890c8e7df8fcb0b6e127424a804909e5040e12a86610cb614bc2b38975292a040c7e741dd815a09547f6806102123f1419181dd1fc509562698fce815b3fb40308109015a3f1412a8fe3064714bc2cf8fdc84ab02b402b81dd0996137c74941dd80ae3fb4330865b1fba17147c585a70af2260c4bb856e815b3fb4030810900ae3f14056852f0a663f8c0c7cf7d0b6e51aa056c18f1fda01840848fc500ae198432d80ad1ec25bc42cd85b71fc63f844d289770ad902b67f6806102123f1402b84df12fe02b43828f9912f63f5c02a89a903ba3f8c2db849c83bb07747f0418f9fda01840848fc500ae0c8a084c6b909b214ac2fe8e970e0a25d44bb94951296040c44a84892802277c2d1802d00763df47eb847f01523e647e78f8b1ec23f74118810900d200aa081c4d3095902b6330865b09be15a2030cf01015a3fa403081032c5e3df2081cfed00ae040c2e285b70b36095435c8f7d1f163f74a60875f0af203f4274898b13023d8445b891b11c6276c01897072e263e647d8836906ae3ee47d494d31ffa25ba081c05702065b942748fcf095a25644bc8ffe820711ec02b8fed0cbe196c7f18f7d1ec2013ca6084f3031e16fc08185191fae5bcc054976d0b12160425c802b2d7e2e720c7c59b0b9a3f743af85791316260447189db031e5c1c7cc418f86de5c4c7d840619e0202b47f480571fda198432d818f00c2015480084990b3613cc27e8fe30a6214342df85691fba255c4ba44fda002166c7f685b71fba15e44c189771ffd063e23d80571fda0124b72957d09d2166c0c784fd1fc616dc12acfcf04aa3f7227ec0570cc2197432f865b0c1a14c42e684fd16ea3c447918f2711163b4433c44fd8cc2197c32d85870b022dc47928f0f0cf21d24768418f80ae0124abe859b1fda17140c740619e0202b47f480571fda01842e289870b36063e2df8fe30a623c6c2bc8fdc80c33c040568fe900c23fb4286818f0b363d847f18f990b6e5c1c27e8fdc831f3c040568fe900c2143402b957d2b46144c28e8011031e5db47eb418f816e197c32d84b51c6e063c10a8cc9017a37ba289c0b71fda198432f865b0a263c9471b8f0e8a27198432e865b096a3c4c7868f111fc618ec78b877f1c263c52286c47b00ae3fb4330865f0c1a14c408195a303ba3c647018f0c83bb16b47c541038cc2197432f865b0b9a040c0ee8b711e4a3c3c7918677096e161cb2084ff8e221aca0eec6610cba12d42c08f108207197432f880880c3015c7f6865d0cbe13cc24c849503ba00442cd80610206183429888090b9901860308579131625947cc4103816e197432f865b02063bcc77b8ef50b0218e47ef410389fe1434256810312ba238cb838f5e8a1b3d9c7ca8f9d0a3a400c7c944ff9fa63ddc7e6851d20063f2a27ed6fb0af10956256895b0af102b67808fc51fd23fb435c805709fa14b42948517015a3f5c3888f5d0e6502b632c8f791ea23dfc388873310da200c415881b1ee602b412a84ff10b61d0c6058f6d1ed20b6c07444ff8eb61dbc7bd85a30af21e0c4c489e0815b21b47a886590cbe196c39f885b0dd21eec27f855b015a144caf5863b0c7e3dec2d18f3c89ff198432f865b0a1a18ec79a425588fe545c3598f69004608c411b95eb1ece3dbc7bd804105c2095227ecfed0cc2196c27e85670d72198432e897512ee529c4a5848b000600ec27f8f571fae3df47aec7e511c93d5e3888fd689fb015c330865d0cb61ccc38187110ace25d4a5384fd1fad3d5618296f49e03015c26584d909be3f14749d6e51ec125fe330865b0ace25fc4b2c8e32e0d1c16330865b0a361c142b3897712c9015ebb480569c2721d470949858a663df2404cef30b023bd2081c6610cb63c0480240579f8a3fb431b86b500ae040c7f185290b5220242444957930215e2404c94b12ee3fa42fec6610cb63e22081c1030a523f8a081c6370d9e3a5c7cc40578c6e1ad4330865b00ae14b401d8e930915015e7d28fe71fda18dc34e869b0d2e1ad432c8f7d1012168c4c28579005a00d401f89832936255c4a784ad091214ac28b85fd0d9e3e347ea8f571ec63f6c02b81028bfb1a7434d86970cb23d547ae8f831f223e4c03481038152239401581030bf920267d288090d9e3e62404cfed0c6e3df430686971f0e14ac28b88089f0f198432d901b0d6a198432d8f871d2612227c3c6610cb6159c34c86970d6a198432e897512ee529c4a5848b000613fc7c34fa59fce3fb431b902f1f493e1e8138f869f4b3a5c28b86610cb615bc4bf88e31efa1ad402089850d2e140c14b8fa52dda3e9a817c6370a5a3a5a7c4c52b0acd3e1e7c396ed1f1140ae3b0833ea04f166c2d48fe31fba54347eb501b9d2622527f0c65d0cb6406a257c52b1d2d015e330865f00ae01a42578fd4930b168c246953f0af120267f78f811fb65bb47f045798cba197c3af85788c6f3f1426c8fe68bfb224c2a985fd01ce080a2cfc65d0cbe1d7c2cf8637130a15e231bc65d0cb620242cf8636a04302a4015501f814e00aa80dc8090c6d40562958fe8a007) (q (ReplayFast.packedGroup 6 0x197c79a8053026e12ec08484bd00ae16040d384f502ba30f43c694df011e211c42981a3043d069e2e184930c0e068e0d3857882bb197c32d866102763cd409b865d1e6e014c25e8b8b171213d40ae81a703460234015415d8cbe196c330813b1e6a04dc32e8f371e720574b2f8853108e34f42c0849917162e2402984bb0212015c10fc5c50c15057632d86610276197c79a81370cba3cdc2c094cf1d02077424c8b8b1712014c25d8109097a063c66180570eea20fc41c81fb02ba181c305860d0b8618fc27a8f130e523cec10f849508d620344fe891f18720cdc207878f06da3a9427f841d1f7912560219020843f04ec7d5852b0a5a3ed4b8f8f70826f196c330813b1dfa18dc09b849500ad04de32d813b0cc2126432f8f350cba3cdc02b85810b865b94a60883b013a5924b2f40538932198432d813b00a615a477e40538cb604ec330818f09322e2c5c4865f1e6a197479b805709d6087c25b957d0cbe196c3308f3502b2014c0248136896f198432d865d1e6e197c79a8b891716087c79995d71d02330c3ba884103ca07bc41c8c3d096e0774af88f38843f124c10f44b78cb6198432f8f350cba3cdc3d98bc10b7d07761d783bb07663ce476687b310ee1f7a0c7c65f0cb6198409d8f3503ba18dc77e818f097612fa0c7c4b703ba198432d813b0cba3cdc0c78f130c8612645c58b8900ae0424359876b2eca239423587331fd112fe330865b0276077431b84eb1df912de35386610cb604ec32e8f37031e190424c80570e7a16e43ab446b8a6614ac7ba41dd893204ec330865d0cb63cdc0c786412afa01240088057291e1254b738f130c86067c5c58b890cbe3cd42b6810903b65db4bb2876b0f461eccbba836d01a1061e0ac8213030d076e4c28fe8831f063c24c86610cb604ec5c58b890cbe3cd432e8f3703b65304027957d2ad2087c25d810883b7015c0c7948f0cc2196c09d865d1e6e067c10a81d4831f015c09d86610cba196c79b846b033e12645c58b89031e3c4c29784af0d3e076c1bc81d9842a07620edc1db10521cca0c7c0570276198432e865b1e6e11ac0cf84990cc2196c09d8b8b1712197479b80571e2614bc0c784af0d3e23940ee44af821213fc3044499896e126426580570d961b4c36886970276198432d88e5095e3c4c02b86cb0da218e2257cf811ece12bc7ba44b78276198432d851b1e25126602b86d10d2a04ec330865b1dfa155cbb784da8277015c09d86cb0ea504eea5b8847096e435c2cf84bf0ace126409d8849108a015c32d85b90b02597c28681fb0a0a181c35985c30e9112de289813b296e015c25b85b990e621b43d144b7a96e21b4a5b84990cbe196c79284b70b3e590442280570b7208540cf94e7027a16f40eb974b0a5d16e62898057296e126432f865b1e4a12dc2cf96410a0a1734b5b85bd0e6614ba25bc5130cbe126432d8b9d173e167c09d94b71092211402b85c30b72143428286b3096e18dc78244b7896e13aa289c4990cbe196c02b86cb0da2144c79245cd8cb61264a5b887b183a197c66487051e8d167ea5b88790b9a0ebc32e865f0cb63d0c2cf875b1d1253a43b894ce8b3f196c32e94b70b3e173433c8f070cbe3d0c42380570ed23124a6f85bd0c6d1da632d865d078221ec77144678442119a3adc65b0cba167c2e683b501023b8a33cc65d0cb6197c2b38f428b9b1264a5b865d0cb617344368f4a8b9b167c33c89f1128a279c48e8499296e211432e81e503de196c0408ee30b9a308233cc0570eea210441c87ce8b9b1044211841719963aaca3895d9066e574c744459fa96e21e4a5b865d0cb621cc7a4455b8ab60f041da8c108ab7308c1dd8e6a827752dc43c865b02761974a5b884900ae1dac32f8f430d4e0374a548893108e32442f4413b80ae1daca5b8849108a143409d855b0b3e1734a5b884500ae1dac09d860703f6211c32f865b0bd23c922e6d4b7108a015c3b5813b0c0e07cc33c455b8f1e015a09dc0570f1e52dc02b8821107e079441c865f0cb604ec24c86571e8e3cf43ba887310f63d1476e882f1c661734500894518420f041da8c4711323a1a286c5550a1a52a224cc879296d04eea5b80570ed61abc3568849108a211c24c84b50a1a52a428385e9291621e402b84951042195c0d5802d0ed61db43ad865f02763ea47ee8fc51f1603ec2d2857b115a049a24cc4990ab51d2631b8b688e0b1d2432f865b0e0a3eea3a4c1ab1006020421f47058c6a3c921f2c11f07c918e6299852d1f9117f61da8c0288d71da43b594e687cb015c7c685330a563d94b738f84843b0f9410e846a8b9b20443178f248b8b13fc3a745bf89d65b5427945a78a5a3e022cfc0571fc614a42988fc51efa1b44abf45898d3a1abc3d1452f8a5e3f1c2958fee8b0f18ccb1e8d788a5f14a42978fc8892b1b4424a44ff88fe1b2c27f451b80ae1b2c368851b1fb6145c7e4451b8a3614ac7e045679092211c70544bf8d421a9425f85668af3068c015456d8cbe196c3308f351076549a10fc581043e2f042f3884f0f7607eca4586b30a16182a2b4c5572dca3f3c26a8f608acf1d242aa855b0a0a07fc75786b28aaf3f142668fce8aa71d0425644db9f8a136c7b04513a02a3f12286c1fd0aa6182a27ecdcd0d65015e02b8fe689735b9407644ad81ba52a224ec5550aae214c24cc1ff0bd9) (ReplayFast.packedGroup 6 0x4a34143838b0b6106c6274940b09d206c49c9430987e60b1418494d88b6b1c4c2da80ab9eb20b4405583248b6b51c43ab41b189d201a415087c9281e06c49028231008e0d941bb86d326d24ee4229832f24e60e2c28485b188ce0254681450988fa0e941d381ff2912214c3748767067f178c359850929510cbe02382a90499090663486b2836313a43e4940f0542132c0d882410b624da2120c6bd0f92503c1508337067e09043b788d911ba236ca0280f3121a525c80b86890dba49cc197834101f6462c2e0971b29d2363a19fc2ef05da0b64178910b27724b3ca0683790e26531c01e918b07d60ad437980fb11b21a24bb341b189d21f24a0784cb0f82166c0d886c326d20cfc17682f12772503441483790d96462c3d185a10ed6501219fc6bd0f92503c7e28fc30f961f1415082410ede236446e88db01e62434a4b90170d121b7436c9273065e0cfc1a080fb231616d41bc898d196e4ee2197c389076a5bd4182832e8d8713a415085b186c20d9c9dc803d08a60bb415a88dd121a0cd20d8c59b0d7a13a43e4940f27fa1f2c3e282a1099601a423e94090d865034178824111ba236ca8794972dfa405c9fa86870dba1b64b82872524e6442c119849501ea06c49b4836106ce0d1c9dc803d2dea114c1828e5e8363503c2cd94090d865034178824111b203cc7e28fc30ede06c42d8898f13811b0e3e086cb104e1b0cb8e476f8202090446c88dd01e624347788389076a0e2c1978f5524e51db6acf80e08ed30a4c3adc6c9209917ce1498e4e8aef0aa4459454b85420a4c912453982926074b5c44a98e822ed2069c0db0649033e27c8195114202f42f9883d0fda1fbc29c81b90a7615dc2a6854b0d8200fc06780d309511d3e38994c6824755bc09142ff88220bfc176975e85ff0bfc8ec82f921d51d263df983c8927124caaf47178da60932382ced52a8e143a37bc0452b5226ac06d817a8dab0c1c061457d930215f2368c26506490f563da83d48cf3051cb928c388cb3064c20e81bc83bf18840ef421d90ee0872321c7431c0916e605e961c83c713e43f881972b9e16e44cf81e312e21532320c5d32bd6173a2f1c5e3099118e610a81d68c6f01147a7460ba44616b491445cd83f6102a2e2ccd71b36170e43d88888b7f218c0ca86212c3916f630884f90b7319ccb0f85f6851b0a3414887d28b4f1feca01459f84425a7a0f4c1e90b0f0f1c1ccc87b2f090c5e39a801b062d07b640e885a83d307a4b3a8c4483d321ecbfe8be703da21ecbc283af285a303c1108bd12d3e10ac18f8c43182e2ffc3d5825103d10c5670b875683db21ec18f97fd17fe0c9c5e841e988361fac15e831503d207b41fe892d07310c5620d82bd0fd60c5448088ff123e24acb2c83988af31e542ff456d9a5238422b4c2511405144e8e985132149159e99990ed0a5a4d322abcb41167e00aa29bca31145e00aa299c175041a589a297c1011de1146e289952d2425144e28e852d240107ae19581ea8a1b4ef49db84d32765142e427840a8a0b5fdc10144f19c8e432a26dc6ab0d3a1cca268c4d11bb2105c6cf44d18842104c75141ef83de303225bc4d90a5a12da260c6c10d761b14a3244bfa88614b489944bd8d761b14a2f44b793d60302257d393274616948be44998a6e14cc295910a82bb05749f641a78a86069a249d4cf116511ae22788790e86216a1fdc87307a61f7a1f2c7b507510ee6a9987508187220c1304037806e06d4061421f8dba1bea0f7c451144d07861e595ac818b219437a83b904a2031444889e703c25f820f5c3b104a248f20f2ccbb1e4218b478e41dd8d1a1a240ee86f70eee1de426841dd8d1a27344e589512a1e12243bd872280ab015436a41db845638620d3c517127a5ac20d1c8271052440a0c7c86107f50576a1285a3283904ee3af857c826f21ec3a841098cfa038c759408f83ea22a2030c7970f0e1aca02bd5330ead014e10595968023589402b80110f36004402b87890cc2196c09d8f33026e197c79a80110f66014c25d818f198612645c58b8900ae1dd441f865903d6079441c86b300c230f408f808f1ea604242788f3a8213161c2128ddc811f30f47998cc30eea1e541b98f3b0fbe161c43b84231d99018632f865b0cc204ec79a80110f660f84068401180a6197c32d866102763cd409b84bd031e330c5c58b890cba3cdc02b815d002207cc0d18061187a023c09a96bc80c3198432d8f331e72197c79a8775108207940f78839023e57c41d781dd1f163a041b394e88023126409d86610cba196c79b8b8b1712197c79a8053026e12ec08480610c16181c0d3801102ba063c02b86572eda208410f4061834e198432d813b02ba3ccc24c865d1e6e2e2c5c4865f1e6a014c09b84bb031e330c02b876b03b612bc78986310a5e01847f741db80ae05743b5865b0cc204ec09b865d1e6e17ecb8e8f1307ca013c0ed43e589ea010c38b41a78cc2196c09d815d1e66126432e8f3717162e2432f8f3500a604dc25d8109097a063c66180572afa11ac3b5858f0d6600ac27a8f130a16069c3048c3d027e5c741f2446b80ae04ec330865d0cb63cdc32f8f3517122e2c24c8053026e12ec084815d2afa063c303860b1e26195c4138821043e02a423585a71f91087e09d84c10e9d069e049813682bb126409d86610cba196c79b8b8b1712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a07cc2c5036503de2948e6081eb1dac27f400b8f8202c43a9859b0d920a4c11c84e9099601a423e800b089a03d411986ed0cfa3ecc3a18757108e211443680f9096a53a4c2094cf02c63a9c3b8812101ee010cacf969882430a4c1af843f033e56840e881c90312080c667831d05de0b6427890cc81f301a43768fb30cfa08cc23e955f0ab2551c0599699008a5dc4aed86cb068a0e0a07bd3cf0a5a440207ac68f09521d5c42383a701ea4f7410f926681eb166c2cb836106be55548a8821f1c9502c643d803780361d5a005c7c1012627d2002cd2b076a3422001c45300020a4c0d880410d92140c46e890d05da0cd2000c00b05421f2401b80f708a603e400086dd236e048407c800b00021b748db86d90d121a1c3e49229006e451c1b391e101ee1f2c3e281b10d76242448780f312a200141a0838d0712000cb7a400581f2002c00086dd236e08cc01b9147008a1f2407b841103621aec265806908fa001407a848b016200aa001c909130203cc1198f971f32485c27484cb00d2127c23e834307e20fbc1f689bd137e470c4cb8939063a570c0019215016618dc910857b0afe54242fb4003921e254448494a71f2e3e6c7cc97090a2e122c001803b0a0242d42a287dd040a07c2000c00b0f9200dc07b82a103621aec26586fb139e244400084530243025433e83050665000600582a103621aec26586fb139a25444e3948d01f21f249148037228e0d9c8f0804501ee114c208847d236e0ac41c5900f0bc6098c8e183a5000208d4a4480b1091503e600587c9006e03dc22982a100d208c402380f906f61b4c1b2832f0a1245d48aa838b012a178a07cc00b0f9200dc15081b10d76132c8d3836326ee5d74a3086cf065e4a4436e838b0df6271ca468263001203e207bc0f70242469c1ba93e082430dec1bb918481ef48a48fb8379228d00de00587cb0f921f1415081b10d76132c01f803701ee485c7cc922923ee0d848f080fb0242489c29594011292252c4a680f3292e543c37d86870d121b64391834106861facb6683bb13ee39bc2d58810824303ec3e49229242e00fc15086bb0f8220a4091848b1292254c4a580f3116e525c37d868906820d0c1dd83eb024206ac00d95e3087d048e28b974b242903de3e480f706ca0d749f040f7836200fc3e482a10d76132c07b9377133203ec091940101f25182091c4cb1292252c07994970df61a2436e834125220e242bb40f9a6ee0a8426586cf065e4a4436e838b0df6271ca4680f3201e097c19e92f5060a0facaf340f7807e0a8435d84cb06ee1b4c9b193cf065e03ec93386dd07161bec4e389cd291a03cc4a8900f04be0cf4a0092c5060a0facaf393de806f002c15081b109d2132c034847d0822114c01b80f701f2010c118802b035e03d408b87c90d760d9408994530b4a39bc1dd8122835f011c08b83810da6025412640f788fa01a40d8800b054200dc07c8231008e00ac07a8453022e1aec26581af0da60d94197850901ee06d4a9b90ef0dba0e2c37d82c7138e1064bab40f780d206c400582a1006e03e40d783650462011c369832f0a1211f401580f508a61f2426587c106120bd417982db003644d407b90ef21a20e2c2da846719250c26369803f0d761f0416383bb1cde04842cd85a5116222bc49b949708521bec40186dd0f461dac94342c788ce361a0d7c03f0f921aec4cc81af226d03e601f81170d76485c1be80f9216a06be17981b5096d03e611b803f0d76132c034847d008600ac089834724421694246894b292e1bec36e91b7012a22ca01bc453036200fc08b800b0f920a8435d84cb00d211f404d8021004602c4245894912a6252ca5088ab1222525c01b86fb0d0e1b7407b8495014e03e40d791c305b60cd20d7c1af06ca4bd494882db12260aa4182867c835f0e04369832f249648d41f682db058d03de89b90b501ee42fa058c45300161f2415081b109d206bc24c82c5036602cc05883090a5214b48989135226e42d441387110da61cca184c45300160a844cc921725ca0d9416d840726da0fb42e242c58a2e148c89241b3a85214b488f41af8046008435d84cb00d211f424a80a7035e1b7437d89cf11e224440d992df05b65cea0d9c51720964b920d7c0f90a2e14849409445242e05ae154951481f350e490a927d01ef1b4c197400b836213a4265806908fa0cfc11b9443244a011c1b2835d06c6517c9ee91a50f8e1b143e18453007e16bc246894912a65284a5388b71156002c1dd816b02d2048c01580f901ee12fc28b8495286d03de04d806908fa00dc899849501ee50da01bc2f3006d03e60d780f9024d048e08983470b9e119c73440f79fca3f9c04d80a7058a4bc2005c03f091a2524a5394a11fca3f9c7378123001603d407b80f9036606d401591330152029ca1b92f10a2e0b16385850105b60b1c162873b06110cfe9b981b109960cfc2d885c10d8a1d848d2803f0b5e03ec944848d077654aa2e0d22528be0ddc9ee45b1a44a0dd49ee433f88221c9419f837f0f82024c23385b10ea6545464845b193ea1d4c1d286cf065d0cfe208837f0462170402287c100d211f4154824b003616c41d283a703fe522437487b9067d1c962e0837b244907a60f48c1e8d87211c42987568bc710442338d028b831044034838106fa08c402386d3065e14242d8c4530822) (ReplayFast.packedGroup 6 0x7a40158f590342421a0f4c8b30cfa1bb416580b3015e576c2ac849329d21dc43fa87e70c110446459867d046611f40a585ff0036566c08894e9299e044e089802b059610fc1c3414b8cfa077c06d88b30dda08cc23e86cb0d661ee43b5958106a2124c05985528223566c3768fb308fa557c2ac95db016609bc1c140f58ea602542a8867d03be036c459809300d21bb47d996f7046613a424f8075075e2dfcbd583a1067e00843a1959b1eb2068410182050442088c10a81110ab20fbc08a857101ea421c320859308223aa442d83cd10ba10a4245814b08e60cb45e98c611ab630cc6a2414b82960e340f49535052e1266305914682970cb44a3893f1286221c45f88c9177a5a140a581e718ba358c6bc8d5689170e0424488870bbe2ef40a58de2891331b4ac58bde88e73b7461285391dd107a60f4814b1da510a62fd865087df008433e87432b363d640d08b7f06d65c5c205411180d21bb47d980952f5619f406d96f7067e1d4c010847d046622cc3a1959b1eb20684101821501ce088c11082050aa2024c2748075299e18dc08841df8e1a1c4cacd4111804212d445994cf0b1e1454088858516fe0ebc33e871f0e86566c7ac90870ca255ec76b971710ba102c20881df07020fbc44384871b5d0fbe66684a6870331e46dc8bed1bfa22746f341df8702077c1968bd31ace31846ad85f91a89077e7758cad1dc63b1405e81de870319441c0838d07de32a42438ebe87df189ca9a829724450e365e58c5487030cb462f8886867f025433e808d00d21bb47d9823308fa00ac3a1959b2b3e02cc2ac94eb012a22cca67867d08fa01a4046823300560e8437697ab075e1d4c2a880db01263eccb7b84e900ea566cacf82bb059602cc05781dd040a088c10a833f2af63b5c42e884510da10fc1c0832d07de30746308d69071a346a1f7c32d07de319421083f1a3ee0bbc88043ef883e117c4a1893b110a24a41f78bd71ad61cacb3e43efabd235dc68e43818e3e0fbc1c08c2917763054316842518a10fbe60e8eeb195a3a44628860d0c6a18843048ec287030e0462a8cb1192a106c9ee829723ed0e06b0183811d2a10649e493cf2772145c76443818e3e18b42128c511d1e597c32993da867f0ebc38f957b1dae2174436833f18da36e46cd8dbd083a32ba19fc43f07de0e045f88bb7067e2f721f7cc1d18f2369c6fe838d91e6117a1c0c4b5070231ec6398c7d18d6105c91691f72772594ca644381ac06606c6f58dab2cbe10546fc8615110d0d066738cd9189a606c675433f91e65f6a143c7490226533a122c7850f221aca10fc56b0d76390c01d414b829205dc0a585da83bb043409180ee836b44bc2d19136824f0ddc15685fe807714b401d848a824708d4034847d0086407a090d7b90035030672b833f09d2132c1c081b503ba0304a0a9293050e04841b7837106d20d5c8d4946527ce4de401f8690818313a419f81b503ba0e0413e84cb2816048c10f82450182512c1b893a0818314ac244894912a6253407988b71156543c060836f06e20d5c8d593e926f600fc17a80fb024e1c9c340841d0d1a0d0a122c287251903069d8938b0da60dec17a917f0182275487c421f86d20ddc94a82872761048e274833f070206d4a0581dd0996087c0d88123050e4a0c2958489129e25344e2950f0f0209143b0926906ba4932091c1230912253c4a689c52a1e1e04122876127160d749b0421f86de0da41ab821f0a5612244a6950f1cee091617a9518843f4f4c8cf936f101600fc3b095670f0507760ee86c10d7e0fba0eed415252613041438371024106d619f84e9051606d435b86bb24ed06d619f828b036a0a842748381099607741f7834108e600fc246894912a62534455950f043e0e3492e928524d60d5c29582f50182493cba296df048a430c07d92390d0e1a3493f80a902490e36023827d0e2d087e92d8371252d07761458e7724e64a0494782f5101614ac2518680836b0a2c150833f09d2132c1b4837706ea06c4655914d043e497492d812303ba318a060c1b501810e061c683f10702454c946836f0542495a1f8c38d07e249d48a9836f19550fc6145940a871b0e341f7c3ef050e0a2c9ca8371282d0fbe93a927906e232aa1c6c381251a4a44150837124ad0d061a082a1071a49741b79158871b0dec1b8914c87030a1c1458381071a517c1b893a8871b16bc8d2438186de4ea21a0d15706f64a5219fc27d067b154472b433590e6015a197c8732f061d5a184c6570ca617ec2e742c79606194a055c71301550b16362928883631d4c0d880950aa1090692b8307256d087e36286bb276106c604a821f011a1d4c00081b1099601a4162827f23d2090472742c588fa08cc33e88b30e8655ecacf96a884834ea436480410a06236ca4b847d0df64e7c01786dd0a2e495c9ce8233116602a438894890481087e00081b10996087ca6b8c910ea611f416282330dda19f445987432b3631a43898d0a843f00040d8827d043d0b1613f8e4f215247ac8d8803b0d761b74b7f424188fa08cc3768241116509fe0d791b1051647aa10fc4cb29ae393c8f441c98ea6006c1ad8732836721b442141af852e09fa091c1210a564e84145925482434ebc145925a8017567c0654003a79e145c9e440018006000414981b100821b2428188db292e132c2f98769012a)) (q (ReplayFast.packedGroup 6 0x15aa0f6c44f04360224101810d015e03820d8c87b29c90306c0d8c56816b3164c0d8d48803b1d4c2148001048a5edc4e4867d016a07b4060801b003a19ac0348099008e38a46408c910eae085442e884710da06ccb7581b107561d241d783550682312c6418565048106c64fa83e9218e06c2214c001016a01a426286950d3e07220f6c0b50036000403482451c52112421481ed0dd20204bb74429816a006c09b438d8dd21efcb7541ed844240c41c681ed0d2a3204bb7438da06221ec00241ed8e6621c40f69492803b000403482450132011c33e8e57016a006c0008069048a38a400e8c892bc60e3200ec0b50036000403482450132011cbdb8e292062131434f86e905a600741c68ce710f650b422490a310b6101640e8842803b00041228069098a1a8434a801d08fa21e402b40c1800201a41228099008e0302062c7ab01890fbe0c9862b083202f402943a1a7fa511c2d7919a848b000400982450ead0e1e20b96c0848b1d4c000821b048a03bc06e806903661312122c7530002039442688470112086c818806908fa09142a98a7d0956056422a802b021a537a122c0e5109a211c10d800108fa02a4b7981dd0d4a5baca4e860129bd077604489fa83632be44fa83412f1e06c46dd8bdf1ae215a46c341b18656319cc0d8d7e835f06bcbe4827e818319f472b40b5800221cc3ab80138e82199a000c753000221cc3ab88530fae1b2c386847d00260304bdc83710e661d0439f870d10e60914413882901d208d45418a850cee320c2b08a8e800b1c34387885a80031d4c000872f0e620722000c0132a9e024c00080c109d202d40d880050d2e027c76595e310ba211c4268af904820774202424199ea33741948d2083bb58941c6820f1922594424f862912be26c44cb96b9070e0e842f481dd0ac233dc66f83291a45077672d97e5288102d626d8752800b58940098001012603043a9806900ea127c0d881dd17a635a400284a91abe578c695820d078214e2002c85f2c4a35140498bd32ca20234274806900ea11f425a83ef01de02d41108215000a34246958c3718c107760d880130002023404980c10ea613a403481dd17ae2f34314954f10ca090425495e3080b584c5e14241aa9e2f145e6849f08fa12d41f78bcf01de081412041dd83622194009954f00020304274849f041e07746808d4901ee19c412089b11aaa265c25a96b91ac503de07b8e670a62442a0eed70900023244b28808d0026030423e81dd0c1a1894314862d0c2634fc62c8d43042a199449a820283bb083c0009651011a004c060875300d201d424f847d0ce226c445f89972d7207746a081e91a0e0a1cb5980b483d3051c1dd968483bb004c06080012ca23244b84849f041e19c44d889972d720e1c432954f011a024c3a984e900d211f41d083ef01de08840f480b588fa077414387110e2602d21f7cc9101ae5accbb68591050e03e4af189f507d24e4a1d0ccfb048235321c3c4b50e8219a4af182151a4e125c62e41b1ac4a004caa7808d01260004060849f1ace2f546b58d4719fe083c43086290482354c25a80dd0aa606c407780b30a0e085432989b28483035439d86ee8363359c4308bd5041e01a403a847d1ac212a40a495630eae578c4d88847117e5a141d7969913e900063a9801301ca0e1c95180e70126010c06084e900d211f400d80b12c4a1d5c425884d10da2be41c682411b42584c1d081b1075e0004194981b189d000600980c118aa5d6400043a1803611f406384db108600acb0880ad020a043426483e913ea12bca54811109f50906b128cd314da333c1a08241015a0fa21c6c3f919cd00061078865016e01d46bb8ce31362079c45f9685075e00021c3c01b06490d4695192e483d30fa40d841dd89761efc797414b8e860d6a091c31d2c163d62089c7470d661c4ca5741118e22190436584ff0f161cca07ac3a30809004e23e806904665bdc3768fb3011a0254459867d01b602b407a801304425e14a7588492b1a566c44b81dd092502b6b078215040603bc06394888027025433e80db015a282c111801b01de566c0098122815b03d404a88b3011a024c034823308fa044408980ad0d865a62089c11101ea0254459867d011a08cc3a984e900d211f408981e90036566c0a580b30e96563431b826f0fee59442058829105617220a5c0950cfa22cc07a811303d2006cacd8111012601a43768fb3046613a423e88970ab2124ca7487bf0bc21614b2f86370b76048c16581b106be327c0a5839d1e5227949c4414b9b1a4f449db853521f9044e07a8753012a0234034814b0bfe006c3ab80950cfa03d40348753011a052c2ff801b2b3622cc119847d108e044c059874b291209bc1d4411381ea01a43a9808d012a052c2ff88470cfa006cacd811111661bb47d9823308fa154c2ac849329d21784b2f86370b760b2c0d8835f193e2fdc9ed411181ea1d4c04a85510cfa036c459808d00d21bb47d996f7046613a423e811106a2052c2ff85cf0036566c0ee81f50eae211c08983a886a3077c23e81e90036566c1a8838710b61ee43df86b30ab21b2c0598640870f206440d85d286a3207c41185d283d31ed43c9411181ea1d4c04a855111660234034811103d21ed419fc86b0fbd07a60348753011a02542a880f5022219f445986ed1f6608cc23e801b2b36) (q (ReplayFast.packedGroup 6 0x51c515442788fe12043f584268a0311f4b1294d516a6082c4308b410c6a13c456d847f09022d142738673135a26bc4b5895513ae57fcafe8b4d04aa2c6c32c852708d5128e23e847f16ad125e24b84a314d513fe16a959489f721bcac344f18d361aa40a5973689c728ec12a8a24898311fc2408b1d04aa2d9a25fcb132d122e7a25dd689161112de0fb95f8896b219433644a988f61204a2c944f0b3a502a21dc47f171e2ea45d7942b1701085e10b843b29fd128e2518bae894f2944b448a6088db211423644a38c2a2ea224fc47f090240ca24bc4970c4218b45d1449794ca184c5314493892618cc3168b948927297c3128a64891725ac4d6866e891304f42e844738c7a0662235c41d2d81038e3a680e2884f2c6c3f482551699038e23e847f01c6157211cc47b090208e21c0c7b321ad08e6a2694090b46516a10fc47d090205642f341d988f61204a2694090b4a468a0cfc48508f611fc2509825173506660cf8604822718bc30b8ba8819b297c01d819f1726067459481fd004a1aa4b1a8b952bf62d1c55d82d51aa25604574403b80762e5406694b1168d03365b78605172603345cc861d03b1033601d95831729019607587f706ce20c201dc1ed146a087c01d8b29210e03ac5868065168e066408988690199044e3fb8112819b1dd43ca8b972e320e02032c871042e08e201dc1ed146a087c107838d0c0a2e4c32e847d08fe110c0cb87f1019a2d1cb3488711c4a00ec5448065172e045c1e183c706e621940b9978d161a20c445d88bf0f56214444d89bd0aaa151c5c140cd8c0a2e4c06683e58c222dba066c8690c0a2e4c3f88197088607b451a821f041e0e3432e9563135a266c44d95af017e03321c6c47d0902051c0a4812c819b11f423f80cd0aba2e0c27c8b6e843f18145c98b990c26087c5cb8e2503b22d1a10fc21f165218145c98b990c2607b451a820f0ce226e44a29833168e105c1e08946843f18145c98b990c2607b451a820f043e2d1c7128b970ce226c448f838128e255921c0c337068a30e45864239aaae019210fc60517262e6430981d883db084c09881d683b32e6434d86a915762dbc39984210e424f920ccc1d90d520ebc1e083b3077a2e5c5868a890f6a0d141d3840704ca411a0c1c34507c904b658696891721044e436883082131a5435083b88177066409681d68077085c21b81d6803b083c6bb8925187100060009031003a113c00981130306000400e803b002602ec245903108fa036caa78e051d6622cc3ab848903da21ec4368c81042a0424667834082130004034847d2062007400980db091602ecaa788b303da02640238049005a113c3768eb30912594437b8c81042a00ec702875710da21ec1c495db2e2e042410f83af16fe102c1b68411190208543ab886d10f608e41c08c55017a34821c0c0b5017a318463282438c52221a05ac0b51a8908e624990b8843f53a41ff821f2eb20bcc22990a8843f42ac8f991e5084e47ba0b1d81f23ed044e374838d2ede22ccb234109803a553c000801d002602ec245903100d211f408488b30226090c01681ed0131044e10f800111660074245816300263acc24486ed021208e401d96c900ea127c23e86b50d7a1b24363838105de4d6c88781131a7a5bc21c0ccdb19d21f444b084e2843f000400e848b11663acc10f95da84870004009801d11665c5c2458109017611cc1c48eb3091200ec182838113a22dfc12182ef08d63d641f5850311b25944079840b06da44dc81590ee88d70bc4177823905fe2d4488290f101f65d541b6913c8487090c46e890d06610e06000801d11663acc24598412bb509166ff981b18f5087e1d79840807700ec3a9418390e65c5c42d40bba8ce0424a57403b80020074009903100761a7c37486ed1d3202ec421403b8aa2000400e848b0026113c81880692ede1504b2380e32a8e22cc3898389071a058c23982d5091209141ff84010752080c37b8183013200b4024836d0076087c1c090b923c6486c903922f01f614b4ba3908c87030004818801d089e004c24585512ede1504b2388b307121224aa38713071a038c23982d5048a0ffc20086f702c60ea4101818300d20264016804906da00ec1c0846a843f0004818801d089e004c24585512ede1504b2388b307121224aa38713071a038c23982d5048a0ffc20086f702c60ea4101818300d20264016804906da00ec8a48381213d00ee14b8493043e1ae424b9145228614b426c803a843f487c905852d09b2087a24bc49723be477429684d90482225224bc0fb0ec2423448c80f312a2276c90286b920ed124e8539099216642b485e80fb09b21aec2d7952921190e0617783808913591c459954701c6122c818806908fa07b4714446b8e260b5445981632ede038c22790310802080c0739132870300048188013003a5dbcb2388b3071a551c389848b01c65b2423982d50176058c2a8844f00d201d4122841107fe100420183a904061bdc42d846b08ca060c07394a910ba026410a804906da0a4c14b8111070212244b991a522664dcca0589d9110d091600e80012ede551cb2388b3071a122c07180132d9211cc0b1855108fa124c4e885e9048a37a2249c71330820b52245c1452c8e12aa239d03108fa5edc0f6c16303da533a214cd850cad09163b586cb022500ee01d82419c86) (ReplayFast.packedGroup 6 0x1f4aae82a90902514c2bf9290831714541fd818b00fa0dec25e955d055211f4240944f28424a34370825e8a2b0fec03e955d055a0dec2ff851506ea0d742b493770f924dca28ac54d0a2a15da2a6c07d2aba0ab41bd85ff1ba61534981457787f601f4aae82ad06f617fc9ee93e126c61f242a6c3630ad114561fd807d2aba0ab42a643fb86f6062c03e955d055a11ec23e8481198a4e8c9d685a307f64d7c1b1950309d62d8a1fdc07d2aba0ab423e847b198a14549c3809507f5145603e84cd2aba0ab424093a302020dec9d6875f0552495c9d486dd261e11f49cd847b198a062c25e827d004a11c416d92b7024a3b9a1bdc18b099a01f4aae82a9055a0094238847b08fa12041b2837b06ee14549d493a327364e1c257917d261e4d7c92b86bb0dba0b6c84080fd0eca3eb495b451586ee557413e847d0ae215dc131838b0afe14bca10891529221452131c07d099a557415480252486499c17a82db251e098c91a457f83161aec36e825e8aef13341bb8365004a4c0c9b182f505b64dd413192aa84bf0e2c12f4571899a0094240934f27ae0bd416d945125da098e27889c884bf08ac266955d04fa0094354847108fa1d942978915122e5244349851504be0afc18282d325b1062e03e955d05520ab413e847b08fa12049f6940528164e4c93986db00be062c1b29369071614bc4738262831701f4aae847b055a4e4ca05932d281e17fc3e4856906ea062a2b4c5072a062e5a2acc3b115a514d60ce8406899b1334aae847b0a6a502c23d847f27ea11f49f6807d012a4ff45ab84d30fb514d603e84d7012a2aba26bc47b08fa155a266c4d70a6a11ec23e8559099a2bf22acc53508fa135c23d942109b22bf22abcafd099a1364a10454fa78613349e7453589ae11ec23e93ed2816134c9fe4531a40a483c2669216892711fc2408b93093e18140cc8603173207cc422867b092514ae149932c8a4b11ec23f8531281d13b623d847f01f2396c9fa851d2215121e243853527ea149488544d789ae11f423f84ed242a483c90b854309462ada276c6ad0d361aa4351847f09023854ba888e112a25ac429580f92756128cb128ab71c921584a20943d039a16948cd44d788f64cb4074847b08fe4fd423e93ed27fa15542a18ab683170ebc23d854d277101f623d847d20da13b45af847b08fa41b40128029003e005c2768aad08f611fc03e93f50d52128c5b084f909820fac16a92cf2b2a0af456e407d8ab213b42a784d709e22b740a7807d031600a400f869b004a1aa400b847f155a0b4c51c87332c4a154ca16882b085e127c5b584e116c22c742738b6689af153c2768b5f09ae01f42a7818b09da00a400f80250d52005c23f8aad06522b742a9959516c20b541f584c109f2485417693c889af153c27685590aae135c9d545578ab213b42a7807d08f611fc29a8487155e1a6c354974128f114d628f8535223d135e23d8481039607442e58b630a560762152c86119c501f6aae854f054a053c276818b07f6155c014801f004a1aa400b847f04fa2ab41948add0aa65654aa78b6105aa0a9c13283eb160e130403e845320a24e749d484f90d76135c7fa407da0c64f249c393dd00ba13e47fa86db00f90a9627683fb054a119a2acc4ed0a9e2d7a2abc54f09da11f42ab83fb2785155e2a7818b09da00a400f80250d52005c23e8aad05b64b6427882d28a9f11ec23e906c8a9b119c229814e8a8f2a2c2508a868a8b0d141d383a5109e17321fdc47b09020ddc1ba85cf0a0e2d8a152c36f06e2141ca818b62839f1ed41fd418b89da410c23d847d039e15148ea82a526ae0dec1b8916f261e062c0b68a2c854b0a9413e847d266e0174240934f08f64cb436285a32a15151623d932d0d9213b4821847d039e0a9413e8e27266d0a9654082a523aa0a749a942a588f61204152837106de4d5caa985cf16c50a96540930f054a4d4a298d1370a4650e2295c47f0902147c2ce942e8a4f1e943d490d716e514563708d7c8a0f11ec24084fbaaa6503c8d385a528a50a3e2518b6c835f06bc14741698d5a1a6c35486a308fa12040a081690bda269a273c61112d9109e01286a905a63ab20a7c14f09f62d4c2138b5d08f611f423f8b57168a158c5a084e714b21f545a684f928564fcc3258485168d139e5a084fb16a6053c23e847f16ae2d142b184f115b6035439d865b084e2d7422386ad0052007c23d86a30902082c315866f135a25ac2a795ff09422d345a48255093e18fc191968906a62d1c0c8827b160a121444d926f07224d9a0a7c029003e009400b8b3d0946155c27d8b530cb6109c5ae84f115b6111c2408b4509ce1cec06a8515169a521424f863f064629643068b47032207cc105866f136226b44d7899112d6226c4aa854f0a9a141c5a481490bae053c5158b05012652b408b81b90a4616ca283c47d09025a2410f85068a2b13ec2738b450a1313e4280c47f285113ee21384fb16b90c8e23f84810645122e30b848b2bfd109e2138b410e422aaa213c509084e128c27344279682140452c84f115b611f42138199169a149c4d6896b2bfe53545a244279006142428a85ef0c9a2d042808a590a4e04f421345278a1220b45a944278a122d4c3148861084e11ec24089af13ae53ec40645158a0229645a6847f09025c5cbb245098a0258c452c4507960a)))) (q (q (ReplayFast.packedGroup 6 0x16741468031159e12cc554459d841e5e32238c575071a02e426b85ab173611fc2518b73170a158423845558d76420436d88d0871b02e426b847d09022e7cb44821f16260e3451e4427812a01f21c6c38d040e08342478a64871b11fc2a98b8b0776051c2d58ba30cba0e342aa891d2d22093caa78af701aa226c0ca819714ca109c5994555917614bc0bb447189f250a21c0d4f3029d02e605c81b98702135a0b7c41f02dd033e23e847f0aa902e626b85ab0052007c012801708fa11fc2d480b91476285c0dc896b133615d451e8615041605c44d7895512ce02fc2ce8537019e155451940cf94221ab434d86a908e21a8c0678ee08b3b00a400f8025002e168429b45758aea135a0dcc4d70b5628ec0ca87a10052007c012847b002e12044d688c302e228f432285d1022e14dc30f81b9041216d20dcc6ad0d361aa435181b90b3a3b820b8c865146d02e626b85ab01721e840a4857502e22e8a2bac7a108f6120432285c88a730ebc23440b98a5e16cc26b85b10b7605243d4865f1006166c238844110ce08340bb97eb0a7252fc45d88bf0d721b6c4c9893f2d5a118c2ba896f13b627744e2948d292e170426586f5099e02e43498d19142902e600f847b002e11fc3f789bd0e121cdc837938d01720264155926c8b835c8c19684cc8b77135c2dad675029d16ce26b87a1029205c22d8c3af078238740a74171841e11ec240807d2a06172403a81170c1a05c4ab986708b5718fc24f45a989ae1226325847b09021e8424445a18ac2128c519459d8052007c0128017017a14da171d0c72532472c17190dc8b2f083c4af4593812201f207fc73b01fd1646049807c8b1f0caca91457f877e606a2bbc721099912fe23e84810f521eac25f45718cbe19745cd44e388fe120427144af85a61a6c35484ae8ad31074aa4454d88fa12045859689170914be03a807c894f11f424087a90f56129a295c73b2e99135e34d80250d5213c416984af8e6613340c5818089532e6cb448b10892733f44d7448fa932053a1fdc86910c62eba1c0c13907010e3622384f115ed0e063d0950286f70be470a426389f252ea0eccb2b04aa2e6a0dac17523a9060651c8c9723a905d60ba90d105de4a820bac2d905c6439a080c18b08f60dec0808175030247a49c986c900820fea0c0c18b099a01f423d86a3090206041b9836d0b962e5c1ed83df079a1e540a78a8920d22e642108e5883030dcc23d8481091e07642d085ab280905d6080837b0316133403e802908f6005c23e84810b9212bc0da815d0a0e08e408b8181027e54240cc836b04c60bb40ba9689079a2e845d28573280a16a4a29417582ea2c4458a860f14162c4a131c47b09024f5c2ce93b882eb062c23d84812a1205d423d827d09525a34996417582ea2e941f4860f044a2eaa0bac07d00ea0e041ed8a0b029e05d451d860f147905d60a381750a6622ec41a886913262e8cc118b9e836b133403e80750a562e5c51a83db07be0f341c6814f15122c34196820d141605dc5ca88bf127e2202080c22f031601f4012847108f61a8c23e847f0902124c2578571036a481490a9221241e48a408086c504c6168c3c0838913b641a48db86e111aa049438591c2836b124c25784cd090206d417c82ef0072135c364852f0a0e0dac9eb85a327c114be23d847d185a12042b8854c8a5701f40c083e10ad1135e23d932c836b12042498571095e08bc03e80250d5211c423d86a308fa11fc0da84d727da4fd4a02940f02021b1c3c089db01e614bc1a1838907d641a416a9273259e1b8477744d78d92010426b41b580fa00a423d80170902166c2838181027e07340da910a89af12042b884af045e01f401286a908e211ec351847d08fe135c9f693f5280a503c080878113b6278c079852f06860e241f5906905aa49cc29592ce89af12042b884d70a9b12344a4895301e615322b8c7650ec2514a2a6c4af045e01f401286a908e21a8c23e847f09025344a1c9453284a0404297834307120fac83482d525224bd4295c05f01420032257c37b031611ec24091e927264e8c9d680410eca168c26b94d089270dec24984af0a560de49c3452b831647a426682ed261d12be1bd8481092611ec257818b23d211ec9c9847d198a4ea4a7c875a89270db40c5849323aa062c8fb84cd0d361aa417a838f244d124e266869b0d52124c17682fb071e4d52249c4cd0d361aa498f82f1071e4f7a1fdc47b08fe12049c993a3273a4e9ca3b83fa891f11ec23f84812316172c8c991a1234617c42ce849287f7147c24788b486f7062c1fd837b0f3d14561d7953104be27e21bdc3fb04fa0dea1fdc51507f6062c23e91d5266e5a349a9451587f614541fd852b031611f42409221241e14bc48a94972db64892295c389071613c40c584cd004a1aa4a3a82d3236e0b6491a4515899a009435484810d920b64bf388d911b603cca4b852b289e4bc408087650a2914ae01286a908fa1204b6d86f9283a4b6434481010a2b0b541f5834287f7062c266802508e211ec23e848127da501490281010eca0fec996940b05b21b6c35e92cf0df204944e344bd8f6a03421fdc47b031614ac902437b89e2556a131c6c50ec214bc48d89e32e71097e3da83a6831701f4aae82ad06f617fc1fd85150316097c3e4856906ea15c42bf826284bf062c28a83fb06f6) (ReplayFast.packedGroup 6 0xec05c86ad0d3611ec07187a3171e1dfc3f484432825038e0b48b2529e610cc0a78ab702de29740ce81ec818b050c432866d136227a448f819902d213e41c68b2f01c62c440cf80c514c6098c3fb886d086620c43ba87cf29e60ed40a7426382860e34432866d136227a401d8ba90bfa11849ff40c582d22cbc01d80b90d5a1a6c3548ac304c61e8c5d487330e420312131c19d086a07b20cfcb1102d22cbc0a1838d10ca00ec05c847b0902193c326920d091e0cdcc0b83b5072a04c450287cf05161dd454683dd0ad9038e27c819908fa1204b448169165e00ec0a180b90d5a1a6c0cf80e30f4619345d4877f2891067e05c847b08fa193c131803b02d211ec23e84c1090a067c9f64263812613ba0ccc1690946066451984f909c506660a184a30616219433689b113d200ec131819909f25f042a64199841e050c432803b08fa12045889689173606646768461829e0ebc1cc430b974613e45c54263828614bcb40412d88fe1204a198517287d044e185862f022629aa071c7f72bb1033631186171745031623d8481018900ee0a180e310ce02e4240847f02d22ca412a8b93157600ec52f81950c3e107c05e826300a6006c7028b94807702e455d80e3019a2e640b48b29025a050c01286a9033a10d4756920d00760b4c19b860d0c921d0c5ca954d1362247c230832d1512034c1278265161a0ed41ca4461817205a45948143140a0ed48438b0c84c7065430f841f0b71038e05c80cd173205a4594814f085e50b2066d625017205a4594814310be200c2bb848108fe09545c9861d0fd21974096847d172a19340668171135a26bc4cd89d704c6595c5c184110846038c0a78ae9088e26ec39a84b70ab9033605c81691652297c21880cc870f0e1ca8f954c888718a428b8521092620b211cc443047105a60b484d68887195c29281cd0a0d06661088865078233b2089c60d0332044a1fec3b5128d0c5e330852a86170c2c31a863117310c2e5c0863316dd05a60b48323090252140fe81f3004a005c06580ee851307f4ad541e38c1a5afa0d1c47b08fe12049fb94310b4a46520b4c1e310de19dc0f195830346065c3f8886f0286183425f816914b6128c5b6864315c21cec06a8289029e12745598419057a0ff44978903062e1d52144c1970fe219742218029003e009400b847d0902219c104841506162dccb44821f16125ed429b416982d2190c0f141698c1a078cac181a302d2293c2518ae52b9e268c4658509029e1e7454d41698c1a078cac181a30886050c23d847f02d2129c2518a5d0e7627bc43384a9029d05a625f860d03c6068c0cb865d0886050c284814f10ce082420a84a305120c2c5c295cf0e7603544d189ef1172232c4a287a5037630840a881688617219c0cb87f10cba110c3d487f3134624e44a28933137e118418583fc8513053c20a82090286219c0cb847d09025a2410f828908be250c46489390376573c08f8a328a13560c23d847f09534eac25444bf8c1a078cac181a30fe219742218143017211ec23f8b6f025a128c5c195cf127213c4574873b137e219c0a793ab285a20ac3ac412d828602e423e8481025912a63ac849d905652c216bc7a90f5612ec5b941a381722e4c0f18ac309462e1c23d847d08fe560c531841916ee4eac31880bd0eb2068c9fd82d707df20acb5f42d788f6120487d85a321fd078e0a180b903c62e4c5d184cd16ee21941f7862314c60fac01286a905aa11f4a6a94992b2a2e1c0a78af10ac2104c194959283c7078c2da80b907ca11fcaa689ad13361274ae7855305ad127605c83e5028611f42408b6f141a2dccb448b09076a221c2098ab287cb183c1f242d7828602e45c18a0d0a9a0ed44438413156d078e05c8b7905ae050c43383eb004a1aa42518b8b03c61cec27f8af685af2de45ca861707d61ab434d80250d521a8c23f84f1029e0b5c57b84a3171613e4a4c8e490c9e0af497044898ae660aa096c7a90f5604b2238c56109cd0e3623e84810f521eac25441e3871a18442b081e2871b110c0a180b9097e35945ca4381817e033a0a1c1432c4a2eac05c8b9716f6188c23e847f090253545c6856107022e9412a9485166a2ecc430882d135e275c1c683872d82053c20895fa871b050c2408381174a52145d98b7b0d5a1a6c35486a30e423b6a1c0d62517562dec23e94d5171a1584284414396f658945d580b908fa11fc0a1864f174a5354a158b8c828711fc2408255166a0e04b128bab14ce082c05c8b9716f6188c23e94d5171a15840a18411285a546a1c0ca6716f602f4266428d88fa11fc24091912332150c8c641b988fe1204b6240c5a8aa50442d19462817302e42ba8bab018a13c457f40c581721ab434d86a90d463b6c1c080b9037228fc107828d029e21a468680c5065254821c0c0b908fa11fc5ab8b8d0ac22dea146d67509ad031605c84d7083e122453340b9851a164406280b90aea0e34146821f09ae086c1c083d1012204e40c2438196ca2a2c1c08471077e35641968abe818b02e42ba838d051a087c5b28471161e01f40488a8b018a13c4576447188fe158c2a98b84851b11f423d84eb0aea11f4238847f090212742709689071a02e414644b38d72528a146c69b0d5211ec23e81c9185a28b4bd889ad12d626c44f48865145a2c1c5b0814707761eacc0297f52d02)) (q (ReplayFast.packedGroup 6 0x1e41de83af019a29d400f847b0d4611f413d8ad3056e025454f8b07065230b203cc03b0f6a01e403283bd041a1104240847f04aa0ebc23e8183068a056c0a081fb03fe097c0a18265018a038c1fd80b90aba033c08940b98076060c0fd8345004a1aa405c4113970e2e2c4478a5c81c700ec1d787b52c2e21d40c181f50cf6120423f8255075e00ec3da815b068a097c13280e30ca903161d7803b0f6a019410683bd00f2050c096803b068a097c13287b502b611f42409689041a11fc12a83eb07f603145788ba303b203fc21384c0818b00ec3da815b07f60d1412f8265049e060c0fd8141090211fc12a847d2d1215c4106844107d605745cf8af7142a2ebc39d87e9019e299424b81950226108c44d88cf119a031419489f7133a240c3d687af1f5e1bf4a5d40cf804a1aa4067415d80761ed40ad83fb030605041068441111e057468695630ac2184c5c0415d80760d1412f8265030607ec4dc8945004a1aa41698407082210c4b318a4f0652292a0a1c03b075e0d140c181410f6a056c240844108a211fc12a83eb03462a3454b88630fd2190c548888f0c26291c218955d14de0dfc21087752c9d038e21880e2825b21d43ef40cf8862033a089c441032a57ba071c03b068a060c0fd80250d52033e1698406819b00ec34d86a90e865b0c2bc873280f301941d984f1075e00ec03c87b502b6135a05cc8512b4d01e623f8ad301aa154c585406589e20ebc03280250d5212ba032c079029d00ee0a18065025a00ec1e081128077033c01d8a5b007602e45b7812d019a483419b806501c6050c0ae812d019a1fdc01d95d91611057610788650f56051c216412d807605a459040cf807605a45908029017201940b38017035604fc07180cf007611fc240825516de193c6da4113819a053c217853881c7033c0e64079885e11a2032c01f002e00ec01480250a6e087c5b980b9019e2de40cc83e5019a019403c89b12a9a123a03cc03b02d22c840ce80cd02861ea405c819916de265c244908716110196071801f002e00ec01480250a6e024c0a1821f16e61ea403280b9019e2de40cc83e510ca120423f816916420954265847b08fa296c3278171283e501c84489b100ba01e44f486c50d761f32071c0cf019a00ec0b48143017211f423f8481025a2c845bc819914b609541f281710c9e26e407189452d122c240899675029e107c1fe412d842a033c066803b02d2050c05c8029003e0094354801716422de40cc853716be112c756819d07020f945b684e1096a26c44cb82d301b652745b980650a4e12842ec411380762aca071c48100ca5132067c03b0052007c012801701c6087c29b847d0902038cb4480cd007605a40a180b916422dbc0cc8b090fee044c32e84450f56051c1dd8a5b040e047c30d819502e6486445d88bd123a25541cb81bb066e104420581fb0bda214c0678b6d01aa13c457041138fee21bc21a8649241a08640ce883106ce075a071c0cd0076560c03284a316da054401d8a5b01722dbc014801f004a005c29b813f023e0a32032c03b017201945b740cd80762e040cc812d01c6050c3bf885f02261984356869b01721e8c01d847d09021fa471f80cd02ba3fac4fb854905ae26ea096c12d01c618640cc412d825a06e4356869b01721e8c07181430efe3fac066811302ba152442f8661007611f4240881113ee26ec3d487ab097600ec5b941d988fe12040ec415d88f611f4240815c825b1ab434d80b90f46038c0a1877f0259073601d8b7883731fa40cc41a3aab629e41a28514833300ec0b4847f09022c8412a8b76825b13340c582fb2451044e01d828e80cb0194a3940e3807602e45b740c5888e14aa032c03b02d211fc2408255164100ee0b4814301721ab4014869b08f6005c23e847f090200ec06284a300ca1e8c071811304aa11cc59c8b250efe4fc428b812d02a2169409f9196822702e403280e32d7e21e4396865481c702e401d806502261ab434d87a3018a128c0b4814308f611fc240819904aa193421d80e30efe145ca094065818a128c01d816901721ab401286a908fe120443680652c4a066412a864f1d5a13b40e682d30e861d54b8e850683332ccc2b08b2482df14b42d1912280cb5afc062847b08fe538c0b7886d094605a40dc8561164a066428b910d275610d40ce80650c71066624f80c5094606e42b08b8702d22c940b7803b017200a400b847f090250c40d180e30ae60d9c0cc8b848373128c24f816f007605a405c8029002e2ccc5d18b8b061606e40d180e3173e0d9c0ccc21f241a04fa0b7c03b0c1a188c30b81e3093e2e8a071c47b08fe12049fb94310b4650ea062c0c50a01033623f9438818b589401d80b9018a1834066849f0225031601d8169028611fc24080c50bde095459988650cda26bc4aa80e3290a0c8c52a8191041605bc2428523098258841448a2482df120423f825502d2521452a820b064606443fa814310ca19b44d7896712aa120423f825514aa007c23d801715465a2c9d580bd219614fc17481bc81c7050c0b4848108fe031412a803b01721ab434d87a316721dfc11c40c58946066401d8169028602e418588650cda26c44cb80c5164a2e1c071864f02de19320cfc7ab076a1f3a0b7c7f71d5a084c0ce844b004a1aa416995d916161eac24480db293a2e12071c14310ca) (q (ReplayFast.packedGroup 6 0x101c0ce80391491001e00389a0807350b401c8423154d00e600f80e30072094453640e382b62a7201cc233046246cc11b82352466101c0ce84090fc600ec1f5942d003e29ec5538a6d158229241d88621041216fc071825700721b1c123870682b708dc11982350812101c427980e8207389411b823107b608741be837f0f36040a09cc3f707220e4ca6c411f882e2a8208bc1171492105455041178826107c52940bd954e2d6c20d8b18803f33940ae8117023e2a641188235003e2bccb5f8e351056136a00fc0bd022e2b7c09c801f15b2008c35595930c5618a4308815b149902f60ae8adf023e2a6411882352146136c41596bf15e6059c52680bd0c56434c16c90b682cf2a64118823502ba428c08f843d09b5057608b811f02722a6400f8ad9046208d441b81d12d7e2bcc0ae9593087a136c0bc415d823e20dc0e896bf15e62b7c01186ab0c5218440adcb0115de1f9428887d4822f005c56f811f02722a6400f8ad90d5e08c434e86ab0d4a08d40ad883703a258d457982110ac22b8c2a987e509fa2c0426d803b0e4218a497c922b15aa0b6408b415b95be056c26d815d15e615843f28ae282bb047c1f784da82b72a6411882351939047e09c8a99046208d40a1811f177e056c16c81c282b708c411a8acb23f9050e11882350286053c85582dd237d053e16c82ef2191050e11882352bed04e654c801f15b2104c2108ad502862c0208fc01f15b208dc01186ab023e293456f84db196a560c3f28ad515e62b8c2888869042215843ea8aef032e1fc42de411f835620da08bc7eb2bc9023e04883dd055d007e54c81b1143e045c538801f15f6047c1eb8439086e2c045268207011e26bc6bb846f15e5023e00f8afb023e10e4580885f029e2b543f58437149a045c53883d7011e2b440d88a1f077605c409c82311256275caf4880f05ca0b7c8e5411f822e170c538401f822e29c41188233003d045e0d88a1f011e2b440a381710272053c56a8a1304660edc0ad8199031610e47128b01149a068c08f815d0532045c0b48166823f023c56881b1143e0edc0d18e25149a10e45808147029e2b5411983790f362b9c08f8633229a0a0c0b341a39c4a29340d88a1f027208c48f683790f3644fc08f8ae683330f6c0adc15b28590656119923e831708dc1188233046a47949ae92af031649420adc15b06da0e620adc1b1143e05c421c84371602056c526408f878e08dc11983a7074a211c047418b85860b0419d8339047a08ec12941838f42085ca798102827304e40b8c14f15aa2a6420d8419160252645264139827229343ba82370462389421b8afb070a04f4573877f29322c0209cc1392cea2c0209cc59f027105a6306862d044a2bca0aec23704620e0a09cc775046e08c457d877f15ce056c50f813907b20e0a0adc15b0c6a2b7a0adc20715f6217c0a78ad50fd6064c11b823102b629c41eb8383022e2a64482872115bd056e1038afb10be053c56a8237046208cc1e18a9902d2056c5688749078e2bac1c181491add056e0a78ad515f6217c103815b153205a41e1814702ba581a0b4c7eb032622ec45e892912aa275caf481bd05d6204a0b3c2072b1215a20aec075073208840a78ad508ca561c4628af282b70f0c103885f029e2b5411b823106fe0e141e3811715a215a408988c6829f08dc11a842b080e07cc2368408807706a401d4143846e08d42199538825b205c419881482271eac0a388bf123e27a40b98c390f9e045cb5241018816101c38d904681eb037407840e390c61b7c22e40cf819e353c9a08517265d033e99e93490a3e4caa062c6e103b502e63a0812880cb344c399403b846e08d4400840e8053356c62d8d2530363572012c6c50919007e1f182b0802f005c0c5827d004a00ec3e0847b08fa0f7c8f4939327365a349d44017802e007c03286a304f2062c72b4017803e0194351827914ea11ec23e954f14e613ac00f8017150200a423e94d5150e1cec01d84811e9a589454588fd152101f64348cd080cb00ec1e684bd007500a604c807c804b009405c847b08fa30b2012c3af0076019422c8457017200a401d8481019e128c01280c51e9a58940718a8b150e2a4407f8a7281c7033c012955b007600a406283d506561562062ca1906562882012c643019e128c22c8457017200a4356869b0d521a8c23e8481004a28645198a3d05420a7c1d8856309ca288c25080c4804b033c251803b09023d3410d80db089e02e41d7803b0f820094354847d031604042a597b90a8e566c19282d51fa24dac07a86b0819f164c01d8029143a0ca476b8a20819b18a41c340c5ad12269a05cc0c5084e02e2062c0b90052164c51640b980520ebc01d80b9019a164450c80c51445033605c83af00762a0458380c58762019205cd62508c200ec01480b9145a55641ea955b068a009435484fe817300ec3da8029075e1a8c2c88a19147a21cc76b87d92ab65ebc510900d067e0d842a2832b146a290c5128625017100a6014807c80cb37b40a7402980ca0ebc01d8ded029e0ef40148a0b012a031453c8a910f6a21a4806833f0ea62a2454b871f0c4a0e1a014c06502ce005c00f8099075e00ec6f6814f077a1ab4014818b039e0d4c01d87c108f611f4080936923c24dccb46936a818b0ecc1de8a748173105ca914079a94e388a032c0650766) (ReplayFast.packedGroup 6 0x42600b81088417005cb254209802e18da030c01700c107c600b849483db005c1dc4057802e015a070c01701c107ae00b961083c7005cb0741db802e1e9a0ecc01716a9075e00b8c8a839b005cb0a41c3802e281a095c0170255066e00b819a837b005cb5941bb802e5a620dcc0170fb906a600b87468347005c1374199802e55820cbc0172a65065600b89d28323005ca444153802e054a0c6c0172915062e00b947e8057005c0154183802e1aca096c4232fba577c0964181802e02343b680ee82f308c41198e5682e308dc11983cd04bd05be1068e5282d30fa44fa82e28287082c0a1416784160a9208bc20f022d05763a186d082b729ec00f401180223e820a7c3b73051050e4308cae82732184c2f411f8862326208bc6230be9044e4308c5282070f04be340bd853a38ba047c2071aed00ee3738ad680470eccb6540158046005426d8231046a0602011c0232c4a2b12011c007004610dc5534023802a001c208801f0b1e2b343148ab0802b10f4003c01f046a023c05e8103057a4a6c00f80bd0206005400380230d560ca4a4c803b169e1f9459f851116861f542388b4a8207001c3f28007002a1aac01185110faa023c00f8233046a2ac455a8ac109f24b049318307263502f611b8235000e54e458f808f002a007c01186ab2b061f94a4c8b310a22040c5508b190faa0ca459686112b25023e00a8237046a001ca9c808f2b0602f408984130fca040a089c15b002a001c0479583169e2cfc3f285611685040e5988b230ac22c7a05ecab1002a001c0479583158a15843f28ab4811f005411b8235000e54e401186ab2b06023c3f29499020614443ea80bd163208445984103811e00540039583046e08d4a9c801f00461aac3f294990a221f5405e8b3116462c7c596942b0916192c59340bd803e104c59f8b4f1686139c5a5408f802a08dc11a80072a72007c01186ab1542560c3f28ac5156a144455887d509ce2b0201dc0072b06005201cd0c505c24292013d7b10776044c4d84015804e00540a78a48804f0054013942d14ad009e11b8235000e54e408b4015807600e411b8235000e54e400f86af004e1a7401186ab002a20dc0478aa1154e2ac408b8c89156a144468c96bf157255f4306863b0eb22b042cc882709f225b49da816f278d023e0038837007608dc11a9539023e2c6408b8142807752c401cc03b046e08d40039539003e08cc04781671542292456281930416040c0ae923f07ee0c4418780bd153a00e4a498aa6817b007c18783110cb6111c128813914da21a405e41038cb629241058237046a001ca9c8aa10326007c2238231022e0fb41f98aa729e6040c50d8ac910ca05a41d783c7153a1eac0898679062626f20b4c007046e08c41bf818306f900e632d801f088e08dc11988692cc6250c49d81f1007226ea0b3c03b046e08d40039539003e0af4529814f083e59d458c414f906e050a047c03b011e0b6c16c8178811f007c11b8235000e54e4118823314922b14a498aa714f6045c04786af0d3a1aac3528a1b029e3b6c1ef814c829f1cac55840bd9a0a2a9a01dc007292600ec11b8235000e54e45538117258900ee11b8235000e54e401d815b017a2c6201dc235046200ec20c91bf02ce20dc0a74167846a00ec20c929a82b7524c003403b846e08d40039539003e50b401d8a56823f10640a140bd846e08d40039539003e00ee19481172535001e00f8007017a0af401d823509b6047c96440bd817a001ca16801f046208d458c832909b62efa08fc2350462001c01d801f057a46fc178871f177d02f605e8237046a101c0ce8836817b00ec0a18006807700ec003942d046e08d42108425017a14d452b403b800e50b411b823516b600ec209841f166e14d4534403b800e007ca168b5b065208d401d8a95023e094458b815b2c022cda08fc007003e50b45ad8329032900eea168b5b046200ec1d783c907ba0f7c0b8403b846e08d400f8007023e0af459b8407033a0afc0138231002a0df41bf803b0f3604fc048818c807708c411b837f06fa2cdc01d96d302b62c5ca168b5b003e089c1198bb10b120ed42e3935d23ca49449c2937d04b21b2423c411fa85a2d6c11b8233046a48cc95492af07162c5c0b3953117620f045204007a85a08dc11a8169159a001c08f8423080e0674524400783162b340b480070d5e1a7435586a503220f74770419187920ebc10689f3127e0f7c56488630462044c54e418b829a001a0bcc01f046208cc11a91cd237e0c1c8d94171962e29045d8820d10ce3084089893e82d350b45534167846e08cc1e9825e82bb007c11b8233046a4aa498083072491038e0088fb6800f50b4553801f14da0cac003942d0d5e08dc118869d0d5608cc3528235159a2a8408f8863247e3e8c8e6929b04a20c441408a9d08ba1d244a1893b157a038cb66820d0f523b841ea8eda823f047c55340e3803e111c11b8233046a48fc94d930104a20c4418783f5153a5b340f880398f4a2912003d42d003e08dc11a803b0812101c0ad87e3032207cc0ce803916b62a5458b8ba714d20cac1d8800701c617dc30f8b7c81c7268c4a287e10cc62eb2003c039152a056c58b83eb003e0944a168b5b065608dc1188233046a07ac91f91af246248eca6d870b01421a0c47794a12296245c46c8373000e491a01cc237046a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e1c089807f20ce417c835905d043214643af90650b6e418203fc009054e119c37183890e3e025413e8161004a132c112807f1146249c1e28329180a30245dc8bf5177a4152089c28102da419c83587c91e5a3a847988cbf022638f20b6c16d23090a0660d832917f508960b684f32abe46141b194e882c300240b082248483440417b93de844b00240768047055253dc3a94181806a0b920b0c181044a013406d9709000e530cbeb8697013e567cacd94c7048254ec07380e103220582120c007141e13bc03988b303760d142854225809a001c04a81630709060602680db054e5f5c34a8697013e5eacacf959b298e08940f98a0f03420602112c0db2e12080c073836083535c241018191057d058e04f813a804b00943a941618342080a09dc01b225206a2091c2cd01fb001c1258280804b0b6cb848009000e1b3cbeb8095054e03b438a8a0f08ce013414992a304ae006c3ab8847108a21b443c840d30aa58bc1f887330e220094063821503860afa012d7092ce62f2464f8a9306ca26d4304826325ee4bec3e492b8801305840b1954f0702058c004959501ce042a004c1230702406400481630e86567c80983d9201647bc8f991fb006a1aec151822523e23acc2a095db112e551c12082cd2de614a40bf83610bde47e4365804b2dda47fc8a091f50b5e009407e953f02750f6600481230702406480981630e86052caf1977b05db0bb41f78ca285db108420f8cb88247058c1c0812305da0e3e0278743070b567c1b0d77b01950bb609184f482c300241c291f682470e04004816302c20bd4aa7959501ce489c085c7432b3e010c070844f0e9e048c0d0810b2cd6102a149c1df02fd09061208ff482ff052c3994161a3ee002617882ed00124f7a02ec6cb071d00260b1954f02c61d0c3ab814b07b20e04053874f0e260bb42278007063a0fc439986b50d961b34149816112c605fc83393bd27a64fa4019805d2de617bc727852927c65bb49ec85a30ebe1234b9f8949001215f202ed06700664f4c9de93cd07fa145c02e93c482ff052c38987330d9a113c3a787430eae0c7400383f102c2258c05382930d961ad41828409276e41649df8033044a4ecc1fa854101e20854065804b230658b40bf8361191e1bcc47088df11ba0024344897d138a243483f856f0f06606c199440982961c4c39986cd089e1d3c3a18757063a001c1f8816112c6029c14986cb01e2085406583f380960fca1fec89707eb13d47594161814e001c02180670056032c07381a103d602b4a38829f02c20592149c27d05260a5c1fa938b0086019cbb0947101950fee36d839487ef188c44343f5852e0a5483343f3ac5a1d6a0b1c1630ea50fc634a869f0d42005c0e443d587aa13ca1f7c4251d750e5635d96fe864f0c9c1ca43db80b61b7415180350d765cca0b1c3ef05b60f6c0b192a32385058e1ed816287df0f6c8fb43e5908609ea1f1c22101dd0f6e1c083d925460bc417693de87b30b6417692c487ab0f24b7a43b980b61b74b9943b79d620ca47154397843603ba1a7c04300ce0d3a1cac8c11a450d3e82380a70d3e0d3c16743939c362fe41e08e3080f3145c35d97310a8601e44e34391ae2e10321c6c2530439073e43994e1039e0e2e14c827a870b0bd4913434f800e00ac13d81a1069e04021c0d81f07e10dfe1a381bc82bf11341d581ff02be1c54648804301590df662a8329189d0de68e990e505f24c721b9c1f9040203ba0b2c10b02c90d9e76783b31d050d863639702864f0cb41938e1e86a302fc21f427f84fe4c3a150c0ef2ca204540de42198f925c4c15089dd292e086219dc3b3078239fa19ac2a52ce506de1b5875b0b5e06da191d0e1265614749944313985a199c6f9431184961cca187c7530617406436684b885f73794836422f83ee5742061c44d02ae080a037c21b01b6080a006c22f01860034446830511a62464381834307d60b42035c06f00d6080a174c0470e2d0b962d78491299600920f4c8652fea52f40f440598e8621ec2248221285a0e6406d954f00b2080cbd581370d2a1a7c14c881d0e650166aca942d10f61004057805883870f240e142df8a22143c38c860684273fec10942179ff6085a091cffb024500167fd8004815b3fec05642d79ff61412161cffb08a90afe7fd8ec082f73fec0bd42af9ff654ba152cffb20e10a7e7fd966e83733fec0dc410d9ff60432031cffb00c50a667fd86ea851f3fec50441059ff60412146cffb10b5080e7fd8202823b0ebc83c811d1825087e054821f2ed9017626a854300ba3fdc2b542399ff608e42624263999a098a145c3ff068a1bc2144d4a509610a0e3b0838b2e9e52ccb8942818b4e060a137c4770456028436a426384c633043098cbc84c718543168f2a84bf18a443e42598046051c12791c9020508a6abc822904ed095e43987572f2a08f212ac6291dbd094e3cc87890305091e17a82db06a2511211ec1292252065a11dc3af073227d211cc07127d508de215942c816702cc38e82d28427103c101831d2aed074e10981fb03a6031c0648152844f19f444b8eb2844b01744529730843f1b3438887e50e65029602580a482c3212c4249709040651bc0ab81532b3e09ea052c0a502c1087642988490fb10866380867f0dfd085e3728906802f005c19a41dd802e0772056c0170159) (ReplayFast.packedGroup 6 0xcec1dd8e64835710040e2843e832b43cc16e92b083034aec16e90f882eb16bc2d6940882db4adc16e90f682cb1ef43dc818282c3054c101413b87060a2c1a980211eb1049675e82ef0a610486acd80db04ce09a4182801f05960a2c0c5812f07050406073874f03720a2c1c140fda38a0b7485c40eb82ea42d416e91c281c74adc16c91e880130c1400f844f05aa063400440d3880202bc7ac40098802080a001c7530012000c062c6cf2fad02ae36781df0e65026e227815300dd01fe1dd8c24802307e410080f080070044001824100220bd4001812080f3001439940118006004403f800305b600440b6405586525cf470483b3180d00fe7748c270ac60d9a008c009007e2724057871305a203f400383f0801b0e4c19480e280071d4c006901900aa0024125800700f2000c008823d012f0fc40e4976f004b1c442a940118a9e1432001c079010a024400482ad0552170c01f80550492092c13e8007047a000c0e68df48007003400d8757109a211c07280e7254640640038203004a031c0af819507e207240b296eb05ae1c4400893b900065f32012c00d00361d5c43c92a32032001cac6855307e25dbc04b809b1c560e4c012409b801a0ca4183858b258501e601f800d20320154004809b056e044ca6a971f254609f496293c327724f3c9ee80792791026e01f92a3141e003480c805512c6001c004824b047a006c3ab8845081a213438a824904fa0a9c1b7837106ae026c0d58215054a034c1f881c901ea13140b083070e061c4406282c11c1d026e006901912c6006c3ab884d141e1c5495180072b1a154c06583f103920cd404d8703098a031202ac10101d60bd416d803f001a0024055812525fa2f1c26c805525a504960428007014e411c167871b03ae0492055c10101d602ac17a82db007e002415b8a0f06ae087c81b92fd09be2f1a080c03f2546003480c80eb0b860b6c004824b000e08f400d875710f233e4156810108a60fc40e487110aa6162cbb7813a82c7001c0eb840c827760449734101a5624aec26c92b481d71d4c01f92a3001a406416d80090496001c08082ad08ce08f400d8757108a21b4176966d01d60722080c03f2546003480c80ab05b6002412582b7141e0f5c1ab83df0202006c3ab81c910da03ae38880eb259e4b7c28b8246815702ac3a94113854e092cb7a81451d6601cca7487bf03b61d14051834703b100d601a86bb2ff102ae006901900120aa41258007015608f41f8801b03921c4407dc05f20da12b403640eb89a23ac2055c009054e119c01f800d2e120aa4124824b000e08f4507801b0eae211c43682ed018e08540e183f1057d00fe3a9803f000e0024125813b064a0c840fe80ab0492082c1a5871301d500fe01f800881c75cbc60c403f855200fc076405fa9523acc836403f800e058caa7959f04d2099c089959a801b002400695052fad00969be93810a2e4e0a006c00d004a038a008d177271649449be9381255e4d749bf86dd007e03ec02f826e801b0034008821882c34b1c112902881a7407492f9249229e0604935401180120d5c1b78249055a004400382150ea61c5450780f10c7206f408a80d30b6e58ba069c2ad09e900361ef801b00120d5c1b8836f0492092c156801104fa009426580d303ee02cc0b0800d048107de0038325041607dcb3f40d3814e034c10f819d059d08961ed92bc8023170c008412583b25a5c167407b8326059a02dc40d0ffe03f2008c0110ea5003617a82f322723fc4850913d224243c486086dd00b600c407d86b90ec211dc03d800d113e026c092421f814e0404167421980fe0b6c0b6c2f321a10046012801101c7025415b4097a466497c932926924c601e493040118012092415680111bea0272008c009004a092c1ab83df0036025c0b082ad06e20f741b783af049209f426580ed0eae563443c886d0dc6004407180cb0622026c38184f52002166c933822b043241ac824906702da417210cc22b00b60864018807b113e5284a46821f060e4fbc164826104ba4d9419c868b10fd087e02d803100f64b2c963821f296908668c3915d23120c1c259401187ba0f7c00d875710f21b8c0048249055a03b4ac6886d004a092c1ab809702c2101c1b8836f075e09f426582db193e0044065831101361c0c91a822b0432087c8129035205a05b481c421f8456016c018807b113e229c4e7821f25c64ab423b8a28843f5234018805b04561b749f7965d0df6111c18686851db221fa10cc22b22ca456c8b3915f02db1b743b086b908ee235a0b0c713139202ac05780eb81d61cca04bc249000e519ca5c820b015607f404b80eb108503160b6821f0456031482c906b1ff24124833821920b503160b080c5230e34cc8c1421fa466497c934914f24d64924930822d043316bc3b0855482c3016c01881612df105b623a847727810586a46803100b608ac062887f060e03ec7f99364818b457495492bf25964b1c01880fb0ec21ae406241239ce20eec614412185e644d2089c1d91eb2025e0d0812280ff4b1416e9100804b0584004807f012a0094076407fa9865f5c33e86952b5213ba012c75330aa087cb8480950e2a283c00381610012013419a98552c5e025c153900d0242166c9518467016e009426584ad07e21d5c436827b072221744238879152606ec1b28363018e)) (q (ReplayFast.packedGroup 6 0x103c0d281a103b103f63a9800301fa04e4414832e827303f4439818681fb006c00180fd104a1d5a081c2c3019503f610583990016007404a808d041636840499613003638141fc8757109a040c64888470aa2000407e811109d503f60058da1000603f4bcf81688207002c951801d01ca039c00094d5064e2be42a8871f00ea000c208884304525e8c0d782030282040c6788d210ac204e47ad87c92d25082e00d95e30036007404a808d010e024c005800302b60fa4b8b875706aa211c0ff83ad07e256a20ffc44d03f607fc64880ad254606a2030c73d00c25e0a07ecec701fa1f241714199842e131c3db8198838b100c16840fd81fa0b6417790d48353103c21f4113822641b20b3cec5065238ea071ceeb0652397200ec75301da000c00e843d042a002c06380c9038a210c26d80e306ba0da4a7b82b703525c240ff80d91526211c0c340e38006002c00e8215038a10f44218219306600440c380e3061e059a0c3c20b0ead038e00e80c9000610f426d82150016071442182190452004438a8335306603d40e592a3018e211c43983590006061c6e781bb13ea038a10cc11905720f24b8482be84173b2c3b9416782ce312a00ec75301da0074110969f0161007605f967300164a8c1059515000610fc4218af904ee2bd41be9717141e103c19b835506be0d341a2815b00161c54a9e801d1d96015a00ed61310e621e46d089f507f20074c0d8d02842708044218101081d082e001820b040202fe43680bf0ead082e0768003001659cc3a9843302322b1c951884304f60f2415c804d06225e8c387840e840310fcb63839883b7076c63a913883b70b7417b92fc838f0f3c15c41bf84c6323471d86351cb9063e035827282cf41b400590131bca0b6434f904719f1048614c82be82331654159400b8016565207dc271060a007c22783ff059610040c8821281832fac17b82f10241026e1d583550759002e00587528133347c69d80c11a6d017e129978280971ed41e6833e80330c1400f844f01b60854aa7820300d609e40c880c91921002e001871300be002c2198825103a3d6400c8305003e113c3a1873104023a62005c31f01b6000c0698305003e002c05a843f0596012c044809a8097000c06d80b500be002c00094d50e52553c03386430e261ccc367811101320cb40258e290b16049472d8eb0816b10c410a874f01dd026602f800b0002553c03388432a0e1d0c3ab8873108e190c38987330d961b3c35a800302221c7c21f83ff009638a404c8c91005a0ea41d780b5024a34da05ac05f000610fc1f5841104161b8c182812503b5012e02f800109d5002e3a1875710e62174321954f01b61c4c39986cb0d9e1ad4001811110861c7c15d977b2ad603b421f86e3016e002c1ff804b07060ebc05a832d202213d408c80fb1d6e309477480770dea423a07dd011065a03ec6528565194503ee808832d000610440b380fb290e079c809856513620a540e38c1a82333aec77585651d9103ee00184110c5a521c0b3818f136226bc0f388bf12aa23d40df8303052e0a5483a9685058a413a05ac0ed2ef6002c0258003087e0ffc1c183af005a0fac05b80db2ad61b8c02f83050822082c27a80b51a6e31846a28d2b1ace2f4c07d906d202617e431a845f04b613dc76a81450a0600a40968763128623642c08777023225a40798981068615ec29d853d09b24dc205ac1db2026140c46e890d066602d42b2978a83b7076c62c824318a9076e316981b031e34b4199877f03b5082e6328d2f17ae35ac6b4872b1a910806146829902ca09e2090c121215907de60c8eb91d6e3aecb298eb480bf017caca418386aa103a080c70f0ff6060a02fc14b00be1d0c08089b7026e1c4c1008e9904d207da100c1010856000a0fbd54f20d20e62080c05f02020aa4aa7413b8d321b2c09d4121a15e133c85c41018ea6000c02f80db02ba553c13490690e861c4c39986990d960404090843f1eb204f410041018006113c02f874301b60574aa7826920d2021438981f70e661b2c0808111011602440fe4201ae6a0e0a0fec0db02ba190c76b949f042a00bc21f865707fe0e0c5f996b71daa160c44b84870eba0cec2c5412382463bb20fbc09500bf052c02f875280ff39b403f8ee880bf017c125977082eb398c75c968f1831017e02f875282231b34bb8405f85660c74001805f08621d3cba9405f8ea603b400182b907ba0db41ef835506d60ebc159831d04d21d0c182801f071e567c3a783eb02ea075c0fb811100bd07de2cd87432b3e190c132827d060a000c20885d30c1a23ac06586b5005a076c0fb41f984c6221a0fbc333110e30c478482591cf1076e484890f121603cc4a888db091a140c90591dd2ec6479a0bac0030e9e10cc1c7871305720f5c1ee86430dc60db41ef836b075e0acc132824f0e8609f4182841103ae195c0ba977100161ad4765802d2026140c42e88dd121a0ccc22f893f123e076c0fc81f718822ef444341f9998e3cfcc0d8f4083ef5a447428e7d0aca5dca0edd5350742136426f907282eb0994001841102ea30bc75a8f0304b239d20bac27d03b61264a9a803d0d7a0ad446d94972e4650940ba918e83b713ec13e83050006104475983a10a82154cac696ed039200b424c86b50a06238446e897d121a15bc2b583f70665075e1c784f48373) (q (ReplayFast.packedGroup 6 0x2fc10081d102b9007e004809f008e0f5c045809f2f46002402380950ea64064b8b80e501ce021400180f9014e1d5c426886d1086136c07e80c7039607ac0c596eb003e535430382df0b96201a053c013014d03e60e8882b01f9029e3a987412e3e000c80c8313268e4754950932d266e4cfc050c0a10e16069a023c0e501ce022c042814d07320ac4b8497170ea65654bd18203008e21b4421827b074607fa023d7092e2e1d4caca8757025e02b41d18046813f027c0768125014e02fc154836906ba32441d2965106e60e643678231012a01d4004841100060c3c188884304261c4410a8553047230b401e80f9265905766e2930f22de4d4c921935705064c0a02ac30f02b900760458085012a53543a080dd028a5bd402a80ad00390576759858b0eba30b41e097cd1e12158477f413b80063e7cb228f6a825f5c2413d8405071504960048100821b0c8c296851721c502a62c5875d07660f040544101800606d2054c1251cf6157c74140a78012000c950935505d6439a01ec12502750026208800305761d4c38f8101016e4a8c180954f04ca23dc47c891f1282002401e83dd2a9e0ebc1c7824f01b6104400188ed01e237cc102845b09ea05d201ec1010ea64a8caa780090e260ae40a5831080134a8c13480db0e9e029c38996e1046a09f40018095011605ac073818b015240642418009021a5adcb7596f3185a4cdc9a991d5007a4cb406783fa820303b43a98713025e0404155954f2732025404283e30166579c1b4807504fa0f24219815c82cb0a24b91415d86da154c1d7841100060c3c42184c5185a04ec2898567036e0c8a09dce7318563ac409ac14702dd04be048821b2b8220ec06d8096820303b41cc87530e2608d404a80850116040406d954f0e86057413482a9029603bc10a820105960c3c0bf818b0d9604ec09781fc820302143a995e7026a0ac42198100826b1c4cc23818d2dc2324409a816184f606cc1c541358d860ea2095c7b10571049e758807d1ded0496b8781250b1a306a092c1b92e15048e0b295bc81fb060c21f40eb810e56ea069cd351a96158c6ad40c1812656ac06c80d700fe08ba058d7c3141d02a607281050315027e1ee80910dad01fe09a812a808f103c1a8403f86aa0dac08a401fae12043200ed841040100362f294c52db1000e00187528017039407380430336031c0b0400380060074006800129aa589400581ad0161000e001801f003a010c07e800d2f6e120c71480e700025354b5f800b08925e8c031400b801a00742a8801f01fa406400592a30002129200fc01f00fe51e200fc01d003e0224006824d013e530c03f800101fa002c09b803f1895007e00e80fd001a5edc005807f003e428c16986972c32000409b8c4b2dca030200fc01d01fa0034bdb800b00060da417480472986093434b809f05a601fc0ed801d001a000407e800b07321d446258873003e368203fc07f01fa002c00680a90362312a054c00d003a154400080fd0349025e4e480d32dc2035c101407f801a00742a880fd00165edc4e480ea80ab01a401bc86d03320a3200fc1810f920652006c1270036007401b875710da2134b8b875300164a8c07280e70116021400197a3040605040b380fd024e006c00e80372bc61d4c00592a3203201540018757108e2134436809700fe007c04881cd10ba039407396250116021403a8411018e07440e580ad0316003408689ed0b9607da04bc08501ca039c26d88432dd65dbc054855280ff48442ab82d9259d0156093801b003a00dc3ab884d108e2174af1875301fa406400580e501ce5894045809100ea000c2088231055a0aa41bb83750d9e025c1ae97a329aa0e9c101814102da1d742c5805513d900de093801b06b600dc3a9403f9d7a0bdca11945c806f048c01b8847108a000c01f8c91024a594443d885d0e3e5894093801d0122002c07580b30e26611c2a9807e82db4db4a2183a1273e4a04a2382832335049601b8003108e324443d885d2c4a049c00e80910016048c07580b30e26611c2a98bfd01fa0074255800b01d602cc03a800308220c2c09281cd076e003439c8e5b13da162a091c01d000600fc10080850203210c26d86cf2ee2040409c403fac4a049c00e808b010a024407e800b042a320401b884710f6324407780d7139206fc2f585e914fa3accbb78209037a1a840e282870b0a5c740e080eb04160ab40b6800d00aa00fc091877f190d06fe0058003042a03bc06b89c919025894093801d0116024407e84ab01d6082c11882ad06ee0dd41ae8c7702da07040e282a1001a015474d8ebd007e155c16e87c925a100de093803682cf080409c97a31086103c14583550561038e06384db03d501fe5fe801d00ea03f40058003082210a4ae2807f01c6449c3ae858b065207e40ea40e384c606fc0718167065218d4656407f8dc601540e7812300fe18b468a41d5b042381a0e7c00308220154091807f2ac626bc4eb96570ab63b92093c00b003a0214001812701a30f7c15880d110aa073a00fc01f06522cea03cc8730f321e243ca807903d9073607e800b11d107160e681d4831b1c6c0e240a9808602a40f8818d021a17a2105d2e505ba44920cac1950416133c89d82dd25fd082e96a82dd2225065688d82dd25b506060ca8181099e43d416e92b2834b3954092413986ba) (ReplayFast.packedGroup 6 0x4c4c8e593070dba010428b85292616058c9884063832202b4acf843f068a07fa022c0b101ce002403140298ea600a43a18c91008a086c04b4045805232443a180091ca2214c04d80290e7a1d0c02283e327320402022c0290e7a1d4c05f80f30e6500a63a9809f0012000cb8b86c31922578c3ab886d10f2136c4218045186a021c046818b0d2e1b2c36680f3013656a4aca80db015a10fc16581bb00560ebc1b58c85024e1904184935121ce39140144127990a0b1c06785d302d503ce004823b1bed00a679080291d7e32ec78f857f1e3901163a98c912ca2027c022821b00de025a022c30f0ea61d5c436884309b621e4af18c912ca21b0c00480032f6e062c35a86cb02d20e240ae809b005a0114ad48c852b2a00647ac83eb07fe049c7598541265a4d1c054848d1292252c07989770ad6159c296902b21b5049e18787530012000ca6a8c2d2eda049c086858b1df234c477b8efb0afe32ca093d0e526564cf4291812682d31d4c00481692a0e553c4e4418b90861cccbb881df2b52062a031ce292e12018a04bc0970201062e04d816882db1f5c1b697b882b3072c0b6407180e205642644031806205c20c1ce3907550606128802280830104142839482eb07ec07e80c70192054e0c8815307d105c614883b882db0d7c0d4415d93560572081c21b0266040a0b5c1e526a1059ebbd822882c70744ac6416180c6080c0be8e2882bb5edc0c8809a821701a4714410582a600ac0828188807b042c01e8c95083632c2084c3cd02e221cc08496bb0ea21f6439e8252824f0e74093413b8d2a5c9a09cd321207a137498b412f8236347c6988d3b04aa34da05ed1cd264240f405e931880ff000c4fa805b87d24c3a023c21b00fe54f200fc0af05aa0b4c0d0874301c1002600f8231008e002201ec41308423282004c05b003e1d4c367812f0022283c38a804d001250b4118803d066a04e403986c3017e1ccc42181df0e261cf41c88e0509ea55f409d80c7042a04f401581c30c720afc2db82b706ae045209dc13b0216000c64f8bc902ba0d5c9509303268e0fb42b08c9a82bb04ac1b28dd282771344746841b1d9104e60978715141e016c00f87530d9e0024a168231007a000c80c80bf0e661c3c6f980d181420344205412f80b6007c04a80850ea640640018009285a00f405f97170552553c9518163014230b40098757109a013442181250071042e20f842508323a5202dc01f0ea602fc3678733004a007c0768753017e1b3c04a9651001250b401e80390e66210c050871300b502860508ebb08363a2a050c42108263a7a039c9c30aa60854ac6403d801200d6001931e803f00f400f80a1056600d4039838f07a901ce01a801f09e900d60398753003e0accb84803d001250b413e80032032283c38a97171be6042c2068b59006a08543768de4806b000c01a410bae2e50b4003874f2546102c0a580d0806b380401a82e1000641b470097e3253a408c35e97f880e7007c15980a1007a002413e8003021601cc376812f071e5fc2097c27d0012007c01e82b30ea6000c8e6810b09ea00de0398003207a4c84b84800720323acc98b87410aa603d405184dd2e2e1c4410a80370e66032c36583f2806b401c8e88035239d042e8e69321207a38bc98c40d185da0d2c10a80c9037a0a7a050c01f057100f6076801f8012001c12b808b010a0254004827d003e028415580030ea6553c9518e01203250b405f80d100f200f43a98843024a5894085412581ca039ca6a85532dd6038cac6410b8ea600e42c5842113fe3c2a068d31d239a48fc98b86bd0dba1364b8a40a1803e02543a990192e2e0394073808b010a0024a16800700060ac4b8480a702c60344056958d0aa63acc6168b59263a473498b929b2636028498c40d1ab2a5c243a9971702c1029e085834e80f3000c7cf82e11f1d015600191cb05c24a6201ec00323a60b8494f401f807a0f2400f403980060c3c421976f1859007e00480a7003e00e401e871301220254a16800300f20ac413280b32732154c84d8054814f000c1bc403d801200e40488095014e0aac01e40398006388401c82f905ce46ea01cc003007100f6aa780bf003e1c4c059939901de085401e40b98006439c17c91d481534d4c26c932c807b154c03a942d00060c3c421976f185a0bb498e810d0079029eb8b8009012201e4b288095000e029caa7864304d2527c10a80a90aa6576cbad840b0696062a054d76f285a02fc001830f015230b4176931c814f002400f8085056202fc1f2409fadc204ea03cc003260a437417c91ca803f000c17f91cd21be0bf49914009803e08c400480478ea61b3c11e401f8012007c04883e70571007e004801f0012011c3a988732b72000c03a80950116039c07290192af602e4094831325465c7c42c8079075e5c5c80c841100065e8c10180f90282033c615816f1d61011e0048047003d01e6429814d00f20872023c085008e56540688008808f1d4c00488730e2603b4648957b02520214c2388530e7e2ff413d96ee803f0f7c15c4009813e0024aca801f008e08c402697a300221c543a983350d9e0da456380bf0622210c353812b108e015a023c01f013e0024aca82b90566283c38a8753017e5c2419a88432fe1007e04f800900060254042801f06ee0da415487532e2e40641ba835d0272)))) (q (q (ReplayFast.packedGroup 6 0x85408080b5002a000c058805b100a019419580d301c1040613e8451002a0fa4001805b01c60402062c27d0ea603140d7410184fa00bcbeb827e81c70854075827301a71d4c42180d281c335fc6b68bd91ae601dcbd640d3842a565406d954f01be42ec14f8f5880cb016c22880d300fa038c1068d951bfa01dc0a395ca802b0054208806481770c2c18940b59902535408580f480cb001c02f40158006005402dc3bd07622f6a00ad625002a016c13e845107d24c1400d8215000603e444380b50c1a04f405d8d7b0c72019406380c901c2283a05ac0030016221a02dd625002a03e422888870006016c032959501b602d43a9406584fa01943148af880b709f4228805a81f3000c5f68dfb1b2a008c12782512a9e35fa068c0cd01a23b7a00ac01500bd03ce5f080cd17c6159476f405f90e6017c3ab40e59bbe15846eb40e38132371c6e5825f1b7d034e5f680cd140903465f1856117c903365f8862917c502f65f8841717b902e6c328dfc8163219c4318dfe814b36445db40a197e2108c5db409d842221a45f48bd9013a2f8204fcdcb084631ba04ec0ff17c902666d683bd17c101e603c8dfb2caa37fa02fc73d0e7e017a04bce0d1b760ec46cb407f80fe36ec1de8bee80ff0efc1e18bde80a7221c0298c6c80f336eca918dfa80d336b46c4813517c101966ba8daf1bae362c0c08be280c715946eb405599ce336466e8cd710c20332022c73d0e7e0e3201ecdad2f16371a01ccdad140a371a01bcbdf00ee336201acdfd17da37ec6f38c7f18f100ce6dc8dbb17be36f4b298db28017177cbf9400997c637440a48be302de36ba001c0090ea6031405f80630ea600d401c8033254600f4aa7806300161d4c00191cd207a4c8405e829d006d00ce03187530072406401a800b0012000caca8e01006600f603187530072406401a800b285a001c0018df32e2e283c38a80d0806704e40194039806a018c005875300125c5c50780390e264a8ca63954f071e102c2778345116500e601a80110e2a283cb8b84cb00c6002ca1680070ea6002400195951c021034019803d042a031c06482a5108603d401584f30d86132427a86cd14fe55f2019d1cd207a02f435e80330cfa05c491f4035808a015403c80630ea600d480c97170086002ca16800310865de40508039185a01a4092405580c61d4c02280352032002c0018e012b2a5c5c0218009263a4c5c26c805500ce025a02ac0032536390467982bd2ef23442022c06301ce002c3a992a3014e553a01ac08700c6565404b803500c65c5c021800b285a0114bbc803c808b00d403c80870126018c36180e501ce010c005942d000e1d4c00480c7008a078c8298203002e054c4fa805480c702e401a404f88160b2c0d14035801600d2022c0c7019211340c8802b0406043c1d640298a3600a4856401790e6005a005c753017e002c439905309b6005e3618d13002d003e0028064801701140d88753017e01140058063089a055c00780ed009e01fa007c44d0ea6210c10d8009109e2114abd800f03c101fe022806302ae113410d800b01da01fc33487530016011405f806301da5c7c80c8157089a210c10d8009000608e4037906d0d8608a457a92a3013a56b2031c00b008a018c18d80ec80c7011410d800b01ea5c5c0058a0f2e121d4c04c971f203202fc42180450436002c2088009047241b438a8335013e09e457a887900c5027e04c87530016011405f87152032086c00480032af60abc95181592a7a2bd404ec0f9019e34c204cc00b01d901fe05294ac809f13d4b17804f020501c608e9008808b01c403f82230c861d4cb5f882b10860262007c277001e011403540998016002436187152af2026a03fc071001601fc22680ed0d86283c38a838f066a026c04bc7530012369411481b30ead01fe03f858700e101fe00584f500fe01c4226800b08221d4c38f800900062bd408e9009073e03b45078df3017e02dc19a884304ee059caca86e305760c0447d88f9110a250422d8eb71d763ae460c85971d6101fe00580090822000c05f8df3012d01c600580710ea601fc004887b2f0a0c7c1b6823720a6136c04c8c3b00ad0266af38003013240640804099908609d46c18df3208647546779242812f34c468f8d3b1a6e18a4a91407f887201c6004807e808b5e8c04e404195fa155c9f684d3281500a628d8e4c80171d4c00480030052039c07280b10082024c061830f008a136c421950700e221643a0831302c2002c1cc81af2c4a046c04c4071801200a407380e501620104061875301260c3c02288432a0e020c02184110006578c3ab884d10f2080c0b0812500e206bc61680639a622654097404581ce039406180932e2e1d4c0048003105221b44158757051e5afc42c874102c205ec0d79347190a174c0694041805202c4b8b80e501ce010c3a98009000601142658087008213a436694d52e3e02fc26d884302221cccaca86a70e7a08a402b95e3109a080c0318175047606bc986923d2626472c98593090d7a0592020c753005201043a0971f01ce02c4072885904061cfc39e8045010e5c5c00180bf0e661b2c04b84c92c4a038cae285e10ca617244034097805213ac02240418052011404384cb01625c5c07280e700861d4c00480032bc61d5c426886d0406136c42180630476541c1f4930d247a) (ReplayFast.packedGroup 6 0x13d2006c75301da00040018cd314da003c43987570e7e00340308d92801b004407680010006336c80c82fa8017553c006820503e608841118215001602fc1d7800100060f241a0400b817e5c5c03a83af0006005c156809507be004c00f800b100a154c05980fd0721007e5ef8bed014203ca009c013003e002c01085651bae362c6d78c0104b1007e5ef8bed014a03ca00bc75309b6414c00b83e8801b02fc00683c9003d00a60148c80803f00040018ceb0ea61c7cb8b83af078e589466c8ce730360154aec8c4c803302ec66d401597be2fb405e80d08017002c0a38d951b0e5e446cc400b82ee22fc49f800b1b0e36ecb408db8801702c4bf7800b08bd0036aa78015001a007a009cc6f1b96371cc0d8dac801b1d4c00680292e3e025480c80750006006439e80e900260c4c6e48dc11b7e033c306805d267602fc1d780031b961dfc6e183d71b5a01a401c8647013d00663a9800d0052025480c8075075e0062014c753012a022c04287410eae1f9442688430249007eaa7800d012a0ab41d780ef1902007a010cdb91bf636540058258803f035c3a9800100060c3cbb6801f01d2004c1898dbf0052368c191810d24f61af4b80401f861e1d4c03a8019800638143ab880510ba21b4421976f00822f846c497ad1b8d0056aa783df001b00040018cd3001e000c0008bc319aa051c03a83af0019003e000800307d2003c0408cde801b00040018873001a1d5c3a08cde801f000c0008bc319aa051c2238ce907d21eac11b96753066335c6758c4d0fd6217c1038193062d0036001800114da21cc505875719ce1cfc0308ce12d0a22fc4d8811719b9002e05c8db88003002c000821b04fa003c00a8071001a0064b5d8157030a0d8c1d4401984fa002c000821b003e56543a180db2b7e2754acf804d0031007e13a813b04e5005600083cb0002002c00a80db2ad5006606980ca802b003c13e97090002086c0058a0f031d003e005803e801b545441d94f700a254f2005c001001a055c005827d00b25b3c11980890106086c007959501b601bc0578104801f09f402c80010436020c04496cf001a055c0058189046656a434a869f0246041c0de802b01860b0cb28400d80b2003400583990006025c032930e801b09f402c88570251002e000805902fa0f2c13e96cf00020224041827904e61a7caca801f00dd000605f80010e86002c07687150e7e005413e822910a6060c57a400b80021d0c13e8e5100b1002606380c900550006021800f00320004702827d00061d4caf180ed203200248368dc91b96371c6d6857f18de210c0b34009801e09f4af180010042000c03f9009008600541cd80ed016e1d5c42e87530e3e283cb8b80191c0a3acc3768145044e19f4aed80a302ce175438283eb08161044004859b0b025adc306800b1b7237ec5f68dfd1b8e31e403b86f5025a413c006908a8017014c44381e717be36f46d78dad006e15947ad4009801200cc00580348087000401fc27d15ea00863a9951501d9006613e80010ea603b4a8a8af509e613d41c7867c80031d4c4218000801300cc4438034800309f43a99717002a0024bdb800100b256a44d5959503be010c16a96512b6d0006af180150d86003c0018e0502f2002413e815d0086324404d95a92f6e594400c804908220004a6a88050082012a000d5e3000201e49a380a91b5a2f846e58dc718de29dc6df40098006578c0bc800f00fe5c5c3a9801504fa023402c95a92b2a077c00f8009009e1d3c13e95a92b2a1d4c00a9717011a077c00f804f02f2021c22680db015a05fc3a986cb0d9a1d4c7ac8021011a1d4c2a88de9027e166c27584cb00024c7c99690e706f64752004c08d010e1134ad480db015a1d4c0ef9595003e578c3619717082210fc16580fb005606440dd80e7007e0db41b597710ea6077caf197171c0a1b340048e9d09d60004093400980ea000c2a994d51bb657ac000800901ee4d4202cc27d067a1d4a025c0990079003e00a804b002a04243da8873089a003a00dcbf117ba01ec5db401580be005413e800300b6006c0478e05015621eca16978500b20da421c80e1154902ae13e8bdf1b0e36b46dd8db9006e1bd40f4408f80be016c00d801504fa000c70295e30eae36e45ef8d8707d236ec42e886d041e03146de814f01c626c40478c6c80b709f402f823b002a000c02d80d510f650b4bc2822100b20da421c80b5046e038457a80ab0ea6578c009830b185902ae6e48d891b8235cc6e580ab1b39038670b8275108604da06ac27d1b5a0fa46dd86f52625016e13e805b10f650b4bc2957b06d20c5472b40ab8f56217c06a82510fd60c6202dc05f002a09f40018bdf1b0e0fa46dd805b018a36f412788b301c65a44a6a8c6d124624846d888851206023c7168db90c8635c202fc27d01c2031402f942d06d2395a02fc003002a2a9c02f405b90da09f40a583150189005605f962504fa114406f83e9002a000c02d80f90202056c081827d2a9e02ac3a941038656114413e8102815702ac80483f12a0d040e57c8d810afe319a080c4510006037c13e83e900b64c3a07cc0df002a000c05c80f88177000c3a9875701d202ea070c8732af60c5206fc8730d861d5c439805f02da001a00ad6250029034e34a869701be42ec14f82d480cb4ea4151829720a254ec8f4401584fa)) (q (ReplayFast.packedGroup 6 0x1c5400680108013000c0008a6d01be00143a98009001e21b424d87310e5e1d5c66d81c9061e0c4a007c00100060014536800919be1d4cb8b80070732336410d8ceb001e213443c8ce70026336cbfd981b0822105c6268cd70262074cb36819d2ce201bc95140138002000c0038a6d000a086c060401181ae011a007c00100060014536800900321d5c39e8753000a30fc39940098ea6086c06e85530e8203d464087110eae028c449884d03b9001605f80052a9e001c1cc80010006037c00481ef04ca333a004c0050ea6077c3998007005d00160078015002e09ac13680110ea61c7c36197090466001c1cc800320a60c3c0028715057203b409586cf068e0d140cb8113001236745ac8e051b96371c0a18c6e800b0044187801701be1b0c3a9800f2e12001c1cc800300ea0aa400996bf044621e40148005030e02ec02e8be11b5a372405883c1260e4c548e58db70a65004e00b808b001e005413580df00221d4c38f86c32e2e5c2411980070732000c00f801b0046004c6dc8dbd1b5e083c43086750c5226bc0e189d701ae02b4636846b1b3605541a281ff0751004e38f97090466001c00180b1041a0f046ff8dfb1bae18a41c38da93082055400e80128047037c38f97090466001c1cc800317be2fb45f880cd01620e1c5ee984102aa007404e401b804600941e08db9003636b2012cdc900c637ea011cbe117da15945f1401f800e4e7c0088753000e000c40285530e2200bc399401b8aca36ba008c0150ea61b0c00797090466037c00383990006005c04a826d04d61c5415c80ed02561b3c05b804d068e0d8c1a4834500e6070c0048197058638141028011003624c400f83c12fa236e200fc0e51bf5006e5ef8bed0142006a00bc753001e005c07688430451005e3a9800f108656a200ad7170ea6003c12780df000e0e640018017002a007c15c80ed141e4a8c80c811317c236b46e58dc91b12008c2088417081a367200fc00f002a1d4c04283e4802b00543a940178ea65c2400a80950e2a03b45078843066a09ea00ac84304e9003e0078752802737246c08dfb1bbe03fc6f8400f81be001c00186c3001e0ac415b814d0d9e025400983ab0d1e0e9c0fa8c9106920d940149019032e130c70288050082345c6e4401381be001c001839903de4e7c003814d0d9e0254009887900060c4401288048027414c02b400f8d865c5c38f80df000e0e64000800314da33645e18ceb19d202c410683c1001e03a47028ce7068208540af8cd52f76338409e805505364a8cb38400f8006001c1cc800119b20f0410686c3247a4c342319313127e22fc4f48013075633540a3800f09be05da009c1412f261c52007c3c1041a051c0cf817702e61df4018400b90e61d5c022814d14d9001e0039709001e002c10d800d00260aac1e8956b141e1d4cb8b80db071606cc15f4013800e003c005821b002a21b40a58012802b001c007800b09361d4c10d9709002a565406d956b072e029c0d58160802b001c007800b043600341e58272801f001c43d8221002a0aac15381c72af6283c01d95e2801b5c240338a0f00d5002e0078007049e5c241d78003002e0aac0768a0f0e2a1d4cb8b9019001621b40a5875705320cd4074874104f60c4c1e98be11ae636b46e08dc9041a38b443396608017001c00b97170556283cb84800b0446190c43c83c90241002e00380170ea6003c15580ed20320a9c1d7800100060f241ef800b1d665bd42a983052ef65634006802d1be6404c19897a1047d002e001875301da4064a6a906d100a002a00bc00f0002000c00f8ce7002e008605f8cea803f000c0008cdb044621e405a80ba802f000c000800f19b633645e183af3036313410a80b519be5e1c2b1841700fa335c07497170eae576443983e8801f001cb84800f10f6088400a82ab054e071cabd8a0f2e2e048200ac22110f6001cabd8012801f589405f800e80275c24abc97170531003e003800f055603b40eb800705560f52007c007001e5c2411983af0002000c1f48341042a03ac00980db2ef602340564013800e55e44218752801f21cc1e683df1dae0c52003c0bf000e06c4b8b8753001e001c000800307960f7466a8ceb0026336c00a8879296e02ea00ac0030002001c1ee8cd90e3e086caa783af19ce606c626805505364a8c08f40138002000c6748cd9000e0ebc04981510e2a339c10897bb303633840998c4c801f0f84003400b8016371a006cbe11b9236246d6809f04b1002e5f08dc91b1200f410788650822009a003c0bf000e002c1d7800100060f1c1e496250681002e00580070002000c1e48a6d042a03b438a86c301e203241bf83ac800f02fc005954f075e000400180ed141e1d4cb8b80b725461c7c00682050442088c10a80fd000e103400782b30d9e01341ef958d0aa600463a9871f0006414c00a805710ba00446ea8dfd18f25a9c6d34011802236f46368d9b083a050a008c2450022376463e8de11b5610546874011b03631c46398c6b082e343a007cceb19b2339c6268cd710c65a82006c7532a9e002c07692a300225c5c38a8a0f01ea03c416180d9001a0acc11886cf009a04641ab83d703b20dbc2068115001e1d4c07690190e3e283c00190531086032c02b806d0c72217443c906d0c1a371c6e58dad070e3672007c0ed141e013406586391a72) (q (ReplayFast.packedGroup 1 0x1d4c361871f2b7a0d1402a40098002000c003839919b2002466a83b5001633a2006c00d00090026002800700120036048814d056e001410d80072ad6) (ReplayFast.packedGroup 0 0x3800d0002000c0108003000217740008003000e0e6400480050cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36838 : (runProg 6 (evenMask 217) (s36838,get4 s36838 0) p36838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h72 h86 h88 h90 h102 h104 h108 h116 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3166 127),Z6746,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z3879,Z7249,(R u79 Z754 79)⟩,⟨Z1481,Z4960,(R Z7752 u104 104),Z1481⟩,⟨Z2339,Z5431,Z2339,Z2339⟩⟩,⟨⟨(R Z167 u8 8),Z3318,(R (R Z6858 u44 44) u108 108),(R Z167 u8 8)⟩,⟨Z972,Z4216,(R (R (R Z7378 u44 44) u104 104) u108 108),Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),Z5628,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3539,(R (R Z6987 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1100,Z4366,(R Z7490 u88 88),Z1100⟩,⟨Z1894,Z5221,Z1894,Z1894⟩,⟨(R Z2673 u56 56),Z5767,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z605,Z3697,Z7117,Z605⟩,⟨(R u90 Z1337 90),(R Z4620 u102 102),Z7635,(R u90 Z1337 90)⟩,⟨Z2110,(R Z5325 u86 86),Z2110,Z2110⟩,⟨(R Z2989 u26 26),Z6095,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3215,(R Z6776 u116 116),(R u65 Z28 65)⟩,⟨(R u79 (R u72 Z792 72) 79),Z4064,(R (R Z7278 u44 44) u108 108),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1515,Z5006,(R (R (R Z7788 u44 44) u108 108) u116 116),Z1515⟩,⟨Z2358,Z5457,Z2358,Z2358⟩⟩,⟨⟨(R u1 Z213 1),Z3352,Z6899,(R u1 Z213 1)⟩,⟨Z988,(R Z4266 u86 86),(R (R (R Z7406 u44 44) u88 88) u108 108),Z988⟩,⟨Z1770,Z5137,Z1770,Z1770⟩,⟨(R u113 Z2531 113),(R Z5678 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3577,Z7014,(R Z480 u26 26)⟩,⟨(R Z1177 u88 88),(R Z4480 u102 102),(R (R Z7519 u88 88) u116 116),(R Z1177 u88 88)⟩,⟨Z1930,(R Z5259 u102 102),Z1930,Z1930⟩,⟨Z2773,(R Z5801 u102 102),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z656 79),Z3739,(R (R Z7158 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1376,Z4688,(R (R Z7670 u104 104) u116 116),Z1376⟩,⟨Z2143,(R Z5355 u86 86),Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R Z6323 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3242 63),(R (R Z6799 u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R Z886 u26 26),Z4118,(R Z7311 u88 88),(R Z886 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5038,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2381,Z5481,Z2381,Z2381⟩⟩,⟨⟨(R Z271 u8 8),Z3437,Z6930,(R Z271 u8 8)⟩,⟨Z1031,(R Z4294 u86 86),Z7436,Z1031⟩,⟨Z1812,(R Z5164 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2547 49),(R Z5719 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z512,Z3617,Z7042,Z512⟩,⟨(R Z1259 u26 26),(R Z4520 u102 102),(R Z7542 u88 88),(R Z1259 u26 26)⟩,⟨Z1977,(R Z5279 u102 102),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2840 120) 127),Z5852,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z697,Z3773,(R Z7195 u104 104),Z697⟩,⟨Z1413,Z4920,Z7697,Z1413⟩,⟨Z2172,(R Z5374 u86 86),Z2172,Z2172⟩,⟨Z3071,Z6539,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z113,(R u63 Z3267 63),Z6833,Z113⟩,⟨Z940,Z4168,Z7344,Z940⟩,⟨Z1630,Z5069,(R (R Z7848 u44 44) u108 108),Z1630⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5587,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3495,(R Z6949 u88 88),(R u79 Z343 79)⟩,⟨Z1081,(R Z4336 u102 102),Z7464,Z1081⟩,⟨(R Z1840 u44 44),(R Z5201 u86 86),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2610 49),Z5742,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3656,(R (R Z7077 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1321 90),Z4560,(R Z7575 u116 116),(R u90 Z1321 90)⟩,⟨Z2032,Z5301,Z2032,Z2032⟩,⟨(R u49 Z2921 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z727 15),Z3848,(R (R Z7222 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u90 Z1436 90),(R Z4942 u86 86),(R (R Z7726 u44 44) u108 108),(R u90 Z1436 90)⟩,⟨Z2230,(R Z5396 u86 86),Z2230,Z2230⟩,⟨(R (R Z3123 u108 108) u116 116),Z6667,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3194,Z6752,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z3883,Z7255,(R u15 Z761 15)⟩,⟨Z1495,Z4965,(R (R Z7759 u44 44) u108 108),Z1495⟩,⟨Z2345,Z5441,Z2345,Z2345⟩⟩,⟨⟨(R u72 Z178 72),Z3323,Z6870,(R u72 Z178 72)⟩,⟨Z976,Z4228,Z7387,Z976⟩,⟨Z1733,Z5094,Z1733,Z1733⟩,⟨(R u49 Z2515 49),Z5643,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3545,(R Z6994 u104 104),(R u65 Z441 65)⟩,⟨Z1132,(R Z4436 u102 102),(R Z7503 u88 88),Z1132⟩,⟨Z1913,Z5243,Z1913,Z1913⟩,⟨(R u49 Z2712 49),Z5784,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z614 u108 108),Z3704,Z7127,(R Z614 u108 108)⟩,⟨Z1341,Z4634,Z7639,Z1341⟩,⟨Z2116,(R Z5342 u86 86),Z2116,Z2116⟩,⟨(R u90 Z2995 90),Z6147,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3221,Z6782,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4079,(R (R Z7286 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1526 u26 26),Z5011,(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z1526 u26 26)⟩,⟨Z2362,Z5463,Z2362,Z2362⟩⟩,⟨⟨(R u65 Z227 65),Z3375,Z6905,(R u65 Z227 65)⟩,⟨Z999,(R Z4271 u86 86),Z7412,Z999⟩,⟨Z1782,Z5141,Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z5694,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3589,(R (R Z7019 u104 104) u116 116),(R Z485 u26 26)⟩,⟨Z1184,Z4488,(R Z7523 u88 88),Z1184⟩,⟨Z1935,Z5263,Z1935,Z1935⟩,⟨(R Z2777 u56 56),(R Z5809 u102 102),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u79 Z660 79),Z3746,(R Z7170 u116 116),(R u79 Z660 79)⟩,⟨Z1390,Z4708,(R (R (R Z7679 u44 44) u108 108) u116 116),Z1390⟩,⟨Z2153,(R Z5361 u86 86),Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z6431 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3250 127),Z6807,(R u65 Z65 65)⟩,⟨(R u90 Z904 90),(R Z4126 u86 86),Z7321,(R u90 Z904 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5047,(R Z7829 u104 104),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2390,Z5487,Z2390,Z2390⟩⟩,⟨⟨(R u72 Z284 72),Z3456,Z6935,(R u72 Z284 72)⟩,⟨Z1049,(R Z4306 u86 86),Z7442,Z1049⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R Z5724 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3632,(R Z7050 u116 116),(R u15 Z519 15)⟩,⟨(R u90 Z1265 90),Z4532,(R (R Z7548 u88 88) u104 104),(R u90 Z1265 90)⟩,⟨Z1989,(R Z5284 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z5864,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z713,Z3794,Z7201,Z713⟩,⟨(R u90 Z1422 90),Z4925,(R (R Z7707 u44 44) u108 108),(R u90 Z1422 90)⟩,⟨(R Z2183 u108 108),(R Z5380 u86 86),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3086,Z6563,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3274 63),Z6837,(R u65 Z118 65)⟩,⟨Z950,Z4186,(R Z7350 u116 116),Z950⟩,⟨(R Z1654 u88 88),(R Z5075 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5601,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3503,(R (R Z6956 u88 88) u116 116),(R (R u72 Z400 72) u88 88)⟩,⟨Z1085,Z4344,(R Z7472 u104 104),Z1085⟩,⟨Z1848,(R Z5206 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2634 113),Z5748,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z568,Z3677,(R Z7085 u88 88),Z568⟩,⟨(R u90 Z1325 90),Z4574,(R (R Z7592 u44 44) u108 108),(R u90 Z1325 90)⟩,⟨(R Z2052 u8 8),Z5309,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2943 113),Z6043,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z732 15),Z3860,(R (R Z7233 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1445,(R Z4946 u86 86),(R Z7731 u116 116),Z1445⟩,⟨(R Z2238 u108 108),(R Z5401 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3200,(R Z6757 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z3898,Z7263,(R u15 Z768 15)⟩,⟨Z1500,Z4986,Z7764,Z1500⟩,⟨Z2350,(R Z5445 u102 102),Z2350,Z2350⟩⟩,⟨⟨(R u72 Z184 72),Z3327,(R (R Z6876 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z980,Z4240,(R (R Z7391 u44 44) u108 108),Z980⟩,⟨Z1752,Z5101,Z1752,Z1752⟩,⟨(R u49 Z2522 49),Z5659,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3551,Z6999,(R u65 Z450 65)⟩,⟨Z1142,Z4452,(R Z7508 u88 88),Z1142⟩,⟨(R Z1920 u102 102),Z5248,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2732 113),(R Z5791 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z618,Z3710,Z7146,Z618⟩,⟨Z1355,Z4652,Z7646,Z1355⟩,⟨Z2125,(R Z5346 u86 86),Z2125,Z2125⟩,⟨Z3002,Z6199,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3226,(R (R Z6788 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4088 u102 102),(R Z7293 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u90 Z1532 90),Z5017,Z7804,(R u90 Z1532 90)⟩,⟨Z2366,Z5471,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z238 65),Z3415,Z6909,(R u65 Z238 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4278 u86 86) u102 102),Z7424,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1788,Z5147,Z1788,Z1788⟩,⟨(R u113 Z2539 113),(R Z5708 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3595,(R (R Z7027 u44 44) u108 108),(R u90 Z497 90)⟩,⟨(R (R Z1205 u8 8) u56 56),Z4498,(R (R Z7528 u88 88) u116 116),(R (R Z1205 u8 8) u56 56)⟩,⟨Z1939,(R Z5268 u102 102),Z1939,Z1939⟩,⟨(R u120 Z2790 120),(R Z5816 u102 102),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z682,Z3760,Z7176,Z682⟩,⟨Z1399,Z4730,(R Z7686 u116 116),Z1399⟩,⟨(R Z2157 u44 44),(R Z5365 u86 86),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6475 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3254 127),(R (R Z6824 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z922,Z4140,Z7332,Z922⟩,⟨Z1606,Z5060,(R (R Z7835 u44 44) u108 108),Z1606⟩,⟨Z2397,Z5494,Z2397,Z2397⟩⟩,⟨⟨(R u15 Z317 15),Z3463,(R (R Z6941 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R Z1071 u86 86),Z4318,(R Z7450 u116 116),(R Z1071 u86 86)⟩,⟨Z1822,Z5189,Z1822,Z1822⟩,⟨(R u113 Z2575 113),Z5731,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z536,Z3639,Z7058,Z536⟩,⟨Z1277,Z4539,(R (R (R Z7557 u44 44) u88 88) u108 108),Z1277⟩,⟨Z2003,Z5288,Z2003,Z2003⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z5879,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z717,Z3810,(R Z7206 u88 88),Z717⟩,⟨Z1428,Z4930,(R Z7714 u104 104),Z1428⟩,⟨Z2187,(R (R Z5384 u86 86) u102 102),Z2187,Z2187⟩,⟨(R Z3095 u44 44),(R (R Z6584 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3294 127),(R Z6841 u104 104),(R u65 Z129 65)⟩,⟨Z961,Z4194,Z7356,Z961⟩,⟨Z1659,(R (R Z5079 u86 86) u102 102),Z1659,Z1659⟩,⟨(R Z2477 u44 44),Z5607,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3525,Z6969,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1089,Z4352,(R (R (R Z7480 u44 44) u108 108) u116 116),Z1089⟩,⟨(R (R Z1868 u108 108) u116 116),Z5211,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2656,(R Z5754 u102 102),Z2656,Z2656⟩⟩,⟨⟨(R Z587 u44 44),Z3684,(R Z7091 u88 88),(R Z587 u44 44)⟩,⟨(R u90 Z1329 90),(R Z4598 u102 102),(R Z7620 u116 116),(R u90 Z1329 90)⟩,⟨Z2083,(R Z5316 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6055,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z741 15),Z3864,Z7239,(R u15 Z741 15)⟩,⟨Z1454,(R Z4951 u86 86),Z7740,Z1454⟩,⟨Z2300,(R Z5406 u86 86),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6729,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3208,Z6764,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4056,(R Z7274 u104 104),(R u79 Z788 79)⟩,⟨Z1508,Z5002,(R (R (R Z7777 u44 44) u104 104) u108 108),Z1508⟩,⟨Z2354,Z5452,Z2354,Z2354⟩⟩,⟨⟨Z191,Z3341,Z6884,Z191⟩,⟨Z984,(R Z4254 u86 86),(R Z7399 u88 88),Z984⟩,⟨(R Z1761 u102 102),(R Z5129 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2527 113),Z5664,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z460,Z3560,Z7007,Z460⟩,⟨Z1154,Z4470,(R Z7513 u88 88),Z1154⟩,⟨Z1926,Z5253,Z1926,Z1926⟩,⟨(R u113 Z2743 113),(R Z5796 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3721,(R Z7152 u104 104),(R u79 Z645 79)⟩,⟨Z1366,Z4672,(R Z7653 u104 104),Z1366⟩,⟨Z2134,(R Z5351 u86 86),Z2134,Z2134⟩,⟨(R u90 Z3006 90),(R (R Z6215 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3235 63),Z6792,(R u1 Z41 1)⟩,⟨Z864,Z4100,Z7306,Z864⟩,⟨(R u90 Z1539 90),(R Z5027 u102 102),(R (R Z7811 u44 44) u108 108),(R u90 Z1539 90)⟩,⟨Z2375,(R Z5476 u102 102),Z2375,Z2375⟩⟩,⟨⟨Z255,Z3427,(R Z6914 u116 116),Z255⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4286 u86 86),Z7430,(R (R Z1022 u88 88) u116 116)⟩,⟨Z1798,Z5156,Z1798,Z1798⟩,⟨(R u49 Z2543 49),Z5715,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3613,(R Z7034 u116 116),(R u90 Z501 90)⟩,⟨Z1247,Z4512,(R (R Z7536 u88 88) u116 116),Z1247⟩,⟨Z1946,Z5275,Z1946,Z1946⟩,⟨(R u63 Z2824 63),Z5833,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z693,Z3764,(R Z7185 u116 116),Z693⟩,⟨Z1403,Z4906,(R (R Z7692 u44 44) u108 108),Z1403⟩,⟨Z2168,(R Z5369 u86 86),Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R Z6515 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3261 127),Z6829,(R u1 Z89 1)⟩,⟨Z935,Z4148,(R Z7340 u116 116),Z935⟩,⟨Z1624,(R Z5064 u102 102),(R (R (R Z7843 u44 44) u108 108) u116 116),Z1624⟩,⟨Z2401,Z5502,Z2401,Z2401⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3488,Z6945,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1077,Z4326,(R (R Z7456 u44 44) u108 108),Z1077⟩,⟨Z1830,(R Z5197 u86 86),Z1830,Z1830⟩,⟨(R u49 Z2595 49),Z5736,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3645,Z7067,(R u79 Z545 79)⟩,⟨(R u90 Z1317 90),Z4548,(R Z7563 u88 88),(R u90 Z1317 90)⟩,⟨(R Z2027 u104 104),Z5293,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120),Z5957,(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z721,Z3830,(R Z7213 u88 88),Z721⟩,⟨(R u90 Z1432 90),(R Z4937 u86 86),(R Z7720 u116 116),(R u90 Z1432 90)⟩,⟨(R Z2210 u44 44),(R (R Z5389 u86 86) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3119 u116 116),Z6615,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u127 (R u120 Z3298 120) 127),(R Z6849 u104 104),(R Z163 u8 8)⟩,⟨Z967,Z4208,Z7361,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5613,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3531,(R Z6979 u116 116),(R u1 Z411 1)⟩,⟨Z1093,Z4361,Z7484,Z1093⟩,⟨Z1873,Z5215,Z1873,Z1873⟩,⟨(R Z2669 u56 56),(R Z5759 u102 102),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R Z591 u44 44),Z3691,Z7108,(R Z591 u44 44)⟩,⟨(R u90 Z1333 90),(R Z4608 u102 102),(R Z7630 u116 116),(R u90 Z1333 90)⟩,⟨Z2104,(R Z5320 u86 86),Z2104,Z2104⟩,⟨Z2968,Z6071,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z745 79),Z3874,Z7244,(R u79 Z745 79)⟩,⟨Z1469,Z4956,Z7746,Z1469⟩,⟨Z2321,(R Z5411 u86 86),Z2321,Z2321⟩,⟨(R u127 Z3162 127),Z6737,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3177,Z6748,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z3880,(R Z7250 u104 104),(R u79 Z757 79)⟩,⟨Z1482,Z4961,(R Z7753 u104 104),Z1482⟩,⟨Z2342,(R Z5434 u102 102),Z2342,Z2342⟩⟩,⟨⟨(R u72 Z172 72),Z3319,Z6861,(R u72 Z172 72)⟩,⟨Z973,(R Z4218 u102 102),(R (R Z7380 u104 104) u116 116),Z973⟩,⟨Z1712,Z5091,Z1712,Z1712⟩,⟨(R u49 Z2511 49),Z5630,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3540,Z6988,(R u65 Z434 65)⟩,⟨Z1101,Z4368,(R (R (R Z7496 u44 44) u88 88) u108 108),Z1101⟩,⟨Z1896,Z5236,Z1896,Z1896⟩,⟨Z2700,Z5772,Z2700,Z2700⟩⟩,⟨⟨Z608,Z3699,Z7118,Z608⟩,⟨(R u90 Z1338 90),Z4624,(R Z7636 u104 104),(R u90 Z1338 90)⟩,⟨Z2112,(R Z5326 u86 86),Z2112,Z2112⟩,⟨(R Z2990 u26 26),Z6103,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3217,(R Z6779 u88 88),(R u65 Z29 65)⟩,⟨(R u79 (R u72 Z793 72) 79),Z4072,(R (R Z7283 u44 44) u108 108),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1516,Z5007,(R (R Z7789 u44 44) u108 108),Z1516⟩,⟨Z2359,Z5459,Z2359,Z2359⟩⟩,⟨⟨(R u65 Z221 65),Z3355,Z6902,(R u65 Z221 65)⟩,⟨Z989,(R Z4268 u86 86),(R Z7407 u88 88),Z989⟩,⟨Z1771,Z5138,Z1771,Z1771⟩,⟨(R u113 Z2532 113),(R Z5679 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3578,Z7015,(R Z482 u26 26)⟩,⟨(R Z1179 u88 88),Z4482,(R Z7520 u88 88),(R Z1179 u88 88)⟩,⟨Z1931,Z5260,Z1931,Z1931⟩,⟨(R Z2774 u56 56),(R Z5802 u102 102),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u79 Z657 79),Z3741,(R (R Z7163 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1381,Z4696,(R (R Z7673 u44 44) u108 108),Z1381⟩,⟨Z2144,(R Z5356 u86 86),Z2144,Z2144⟩,⟨Z3012,(R Z6359 u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3247 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z887,Z4120,(R (R (R Z7315 u44 44) u88 88) u108 108),Z887⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5040,(R (R (R (R Z7824 u44 44) u104 104) u108 108) u116 116),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z5483,Z2384,Z2384⟩⟩,⟨⟨Z272,Z3451,Z6931,Z272⟩,⟨Z1032,(R Z4296 u86 86),(R Z7437 u104 104),Z1032⟩,⟨Z1813,Z5168,Z1813,Z1813⟩,⟨(R u49 Z2548 49),(R Z5720 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3618,Z7043,(R u15 Z513 15)⟩,⟨(R Z1260 u26 26),Z4522,(R (R Z7543 u88 88) u116 116),(R Z1260 u26 26)⟩,⟨Z1978,(R Z5280 u102 102),Z1978,Z1978⟩,⟨(R u127 (R u120 Z2841 120) 127),Z5853,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z702,Z3774,(R (R Z7197 u44 44) u108 108),Z702⟩,⟨Z1414,(R Z4921 u86 86),(R (R Z7700 u44 44) u108 108),Z1414⟩,⟨Z2179,(R Z5375 u86 86),Z2179,Z2179⟩,⟨Z3075,(R (R Z6549 u44 44) u108 108),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3268 63),(R (R Z6834 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z941,Z4172,Z7345,Z941⟩,⟨Z1631,Z5071,Z7851,Z1631⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5598,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3496,(R Z6951 u88 88),(R u79 Z346 79)⟩,⟨Z1082,Z4338,(R Z7465 u116 116),Z1082⟩,⟨(R Z1842 u44 44),(R Z5202 u86 86),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2619,Z5743,Z2619,Z2619⟩⟩,⟨⟨(R u79 Z557 79),Z3661,Z7078,(R u79 Z557 79)⟩,⟨(R u90 Z1322 90),Z4564,(R (R Z7583 u44 44) u108 108),(R u90 Z1322 90)⟩,⟨Z2035,Z5302,Z2035,Z2035⟩,⟨(R u49 Z2930 49),Z6023,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z728 15),Z3849,(R Z7224 u116 116),(R u15 Z728 15)⟩,⟨Z1438,(R (R Z4943 u86 86) u102 102),(R Z7727 u116 116),Z1438⟩,⟨Z2235,(R Z5397 u86 86),Z2235,Z2235⟩,⟨Z3124,(R (R Z6675 u44 44) u108 108),Z3124,Z3124⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3195,Z6753,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z3884,Z7256,(R u15 Z762 15)⟩,⟨Z1496,Z4980,(R (R (R Z7760 u44 44) u108 108) u116 116),Z1496⟩,⟨Z2347,Z5442,Z2347,Z2347⟩⟩,⟨⟨(R u72 Z179 72),Z3324,(R Z6871 u116 116),(R u72 Z179 72)⟩,⟨Z977,Z4232,(R (R Z7388 u44 44) u108 108),Z977⟩,⟨Z1735,Z5097,Z1735,Z1735⟩,⟨(R u49 Z2516 49),Z5653,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3546,(R (R Z6996 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1133,Z4440,(R Z7504 u88 88),Z1133⟩,⟨Z1917,Z5245,Z1917,Z1917⟩,⟨(R u49 Z2719 49),Z5785,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z615 u108 108),Z3706,(R (R Z7132 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1343,Z4636,(R Z7640 u116 116),Z1343⟩,⟨Z2119,(R (R Z5343 u86 86) u102 102),Z2119,Z2119⟩,⟨Z2997,(R (R Z6151 u44 44) u108 108),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3223,Z6783,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4080,Z7288,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1527 90),(R Z5012 u102 102),(R Z7799 u104 104),(R u90 Z1527 90)⟩,⟨Z2363,(R Z5464 u102 102),Z2363,Z2363⟩⟩,⟨⟨(R u65 Z232 65),Z3380,Z6906,(R u65 Z232 65)⟩,⟨Z1004,(R Z4272 u86 86),(R (R Z7418 u44 44) u108 108),Z1004⟩,⟨Z1785,Z5143,Z1785,Z1785⟩,⟨(R u113 Z2536 113),Z5698,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3591,(R Z7020 u104 104),(R u90 Z488 90)⟩,⟨Z1187,Z4492,(R (R Z7524 u88 88) u104 104),Z1187⟩,⟨Z1936,Z5264,Z1936,Z1936⟩,⟨Z2778,(R Z5810 u102 102),Z2778,Z2778⟩⟩,⟨⟨Z671,Z3756,(R Z7171 u116 116),Z671⟩,⟨Z1392,Z4716,(R (R Z7680 u44 44) u108 108),Z1392⟩,⟨Z2154,(R Z5362 u86 86),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6455,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3251 127),Z6810,(R u65 Z66 65)⟩,⟨(R u90 Z905 90),(R Z4128 u86 86),(R (R Z7327 u44 44) u108 108),(R u90 Z905 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5052,(R (R Z7831 u104 104) u116 116),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2393,Z5490,Z2393,Z2393⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3458,Z6936,(R (R Z298 u86 86) u102 102)⟩,⟨Z1063,(R Z4308 u86 86),Z7443,Z1063⟩,⟨Z1818,Z5183,Z1818,Z1818⟩,⟨(R u113 Z2572 113),Z5725,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3633,(R Z7054 u88 88),(R u15 Z525 15)⟩,⟨(R u90 Z1267 90),Z4534,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u90 Z1267 90)⟩,⟨Z1998,Z5285,Z1998,Z1998⟩,⟨(R u127 Z2850 127),Z5865,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z714,Z3795,(R Z7203 u88 88),Z714⟩,⟨(R u90 Z1423 90),Z4926,Z7708,(R u90 Z1423 90)⟩,⟨(R Z2184 u108 108),(R Z5381 u86 86),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3089,Z6571,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3291 127),Z6838,(R u65 Z126 65)⟩,⟨Z951,Z4188,Z7352,Z951⟩,⟨Z1655,(R Z5076 u86 86),Z1655,Z1655⟩,⟨Z2454,Z5603,Z2454,Z2454⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3517,(R Z6957 u88 88),(R (R u72 Z401 72) u104 104)⟩,⟨Z1086,Z4346,(R Z7473 u104 104),Z1086⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5207 u86 86),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2635 113),Z5749,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z577,Z3680,(R Z7087 u88 88),Z577⟩,⟨(R u90 Z1326 90),Z4576,(R (R Z7600 u44 44) u108 108),(R u90 Z1326 90)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5312,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2946 113),(R Z6046 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z734 15),Z3861,(R Z7235 u116 116),(R u15 Z734 15)⟩,⟨Z1447,(R Z4947 u86 86),(R Z7734 u104 104),Z1447⟩,⟨(R Z2240 u108 108),(R Z5402 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6685 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,(R (R Z6759 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z3915,(R Z7265 u104 104),(R u79 Z785 79)⟩,⟨Z1502,Z4989,Z7765,Z1502⟩,⟨Z2351,Z5446,Z2351,Z2351⟩⟩,⟨⟨(R u72 Z185 72),Z3328,(R (R Z6877 u44 44) u108 108),(R u72 Z185 72)⟩,⟨Z981,Z4248,(R Z7395 u116 116),Z981⟩,⟨Z1753,Z5116,Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z5661,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3553,Z7000,(R u65 Z452 65)⟩,⟨Z1145,Z4456,(R (R Z7509 u88 88) u116 116),Z1145⟩,⟨(R Z1922 u102 102),(R Z5249 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2733 113),(R Z5792 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3716,(R (R Z7147 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1356,Z4656,(R (R Z7647 u44 44) u108 108),Z1356⟩,⟨Z2130,(R Z5347 u86 86),Z2130,Z2130⟩,⟨Z3003,Z6203,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3232 63),Z6789,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4092,Z7296,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u90 Z1533 90),Z5020,Z7807,(R u90 Z1533 90)⟩,⟨Z2367,Z5472,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z239 65),Z3417,(R Z6910 u104 104),(R u65 Z239 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4280 u86 86) u102 102),Z7425,(R (R Z1019 u88 88) u116 116)⟩,⟨Z1789,(R Z5148 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z5709,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z498,Z3596,(R (R (R Z7028 u44 44) u108 108) u116 116),Z498⟩,⟨(R (R Z1207 u8 8) u56 56),Z4500,(R Z7530 u88 88),(R (R Z1207 u8 8) u56 56)⟩,⟨Z1940,Z5269,Z1940,Z1940⟩,⟨(R (R Z2804 u86 86) u102 102),Z5819,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z683,Z3761,Z7177,Z683⟩,⟨Z1400,Z4732,Z7688,Z1400⟩,⟨(R Z2158 u44 44),(R Z5366 u86 86),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3050 127),(R (R Z6476 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3257 127),Z6825,(R u65 Z70 65)⟩,⟨Z925,Z4142,Z7333,Z925⟩,⟨Z1617,Z5061,(R (R Z7836 u44 44) u108 108),Z1617⟩,⟨(R Z2398 u102 102),Z5495,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3464,Z6942,(R u15 Z318 15)⟩,⟨(R Z1072 u86 86),Z4320,Z7451,(R Z1072 u86 86)⟩,⟨Z1824,(R Z5193 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2576 113),Z5732,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3641,Z7062,(R u79 Z539 79)⟩,⟨Z1287,Z4540,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z1287⟩,⟨Z2016,Z5290,Z2016,Z2016⟩,⟨(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120),Z5883,(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z718,Z3811,(R (R Z7208 u88 88) u104 104),Z718⟩,⟨Z1429,Z4933,(R (R Z7715 u104 104) u116 116),Z1429⟩,⟨(R Z2188 u108 108),(R (R Z5385 u86 86) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3096 u44 44),Z6587,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u120 Z3295 120) 127),(R (R Z6843 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z964,Z4196,(R (R Z7357 u44 44) u108 108),Z964⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R Z5608 u102 102),Z2478,Z2478⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3527,Z6972,(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1090,Z4354,(R (R Z7481 u44 44) u108 108),Z1090⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5212,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2657,(R Z5755 u102 102),Z2657,Z2657⟩⟩,⟨⟨(R Z588 u44 44),Z3686,(R Z7094 u88 88),(R Z588 u44 44)⟩,⟨(R u90 Z1330 90),(R Z4600 u102 102),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u90 Z1330 90)⟩,⟨Z2084,(R Z5317 u86 86),Z2084,Z2084⟩,⟨Z2961,Z6059,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z742 79),Z3866,(R Z7241 u104 104),(R u79 Z742 79)⟩,⟨Z1456,Z4953,(R Z7741 u104 104),Z1456⟩,⟨Z2317,(R Z5407 u86 86),Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6731,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R Z6765 u88 88),(R u65 Z25 65)⟩,⟨(R u79 (R u72 Z789 72) 79),(R Z4058 u86 86),(R (R Z7275 u104 104) u116 116),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1509,(R Z5003 u102 102),(R Z7781 u104 104),Z1509⟩,⟨Z2355,Z5454,Z2355,Z2355⟩⟩,⟨⟨Z194,Z3342,(R Z6887 u88 88),Z194⟩,⟨Z985,(R Z4256 u86 86),(R Z7400 u88 88),Z985⟩,⟨Z1762,Z5130,Z1762,Z1762⟩,⟨(R u113 Z2528 113),Z5667,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z463,Z3561,Z7008,Z463⟩,⟨Z1155,Z4472,(R Z7514 u88 88),Z1155⟩,⟨Z1927,Z5254,Z1927,Z1927⟩,⟨(R u113 Z2744 113),(R Z5797 u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3733,(R (R (R Z7153 u44 44) u104 104) u108 108),(R u79 Z646 79)⟩,⟨Z1369,Z4676,(R (R Z7655 u44 44) u108 108),Z1369⟩,⟨Z2136,(R Z5352 u86 86),Z2136,Z2136⟩,⟨(R u90 Z3007 90),(R (R Z6216 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3237 63),(R Z6794 u88 88),(R u1 Z42 1)⟩,⟨Z876,Z4104,(R Z7307 u88 88),Z876⟩,⟨Z1542,(R Z5028 u102 102),Z7814,Z1542⟩,⟨Z2377,(R Z5477 u102 102),Z2377,Z2377⟩⟩,⟨⟨Z256,Z3432,Z6915,Z256⟩,⟨Z1023,(R Z4288 u86 86),(R Z7431 u116 116),Z1023⟩,⟨Z1799,(R Z5158 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2544 49),Z5716,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3614,(R Z7035 u116 116),(R u90 Z502 90)⟩,⟨Z1248,Z4514,(R Z7538 u88 88),Z1248⟩,⟨Z1948,Z5276,Z1948,Z1948⟩,⟨(R u63 Z2826 63),Z5834,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z694,Z3765,(R Z7188 u88 88),Z694⟩,⟨Z1404,Z4910,Z7693,Z1404⟩,⟨Z2169,(R Z5371 u86 86),Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z6519,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3263 127),Z6830,(R u1 Z91 1)⟩,⟨Z936,(R Z4156 u102 102),Z7341,Z936⟩,⟨Z1627,Z5066,(R (R Z7845 u44 44) u108 108),Z1627⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5504,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3489,(R Z6946 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1078,Z4328,Z7460,Z1078⟩,⟨Z1831,(R Z5198 u86 86),Z1831,Z1831⟩,⟨(R u49 Z2597 49),Z5737,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3647,Z7069,(R u79 Z550 79)⟩,⟨(R u90 Z1318 90),Z4550,(R (R Z7564 u88 88) u116 116),(R u90 Z1318 90)⟩,⟨(R Z2028 u104 104),Z5294,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z5959,Z2912,Z2912⟩⟩,⟨⟨Z722,Z3842,(R Z7214 u88 88),Z722⟩,⟨(R u90 Z1433 90),(R Z4939 u86 86),(R (R Z7723 u44 44) u108 108),(R u90 Z1433 90)⟩,⟨(R Z2211 u44 44),(R Z5390 u86 86),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3120 u108 108),Z6623,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u127 (R u120 Z3299 120) 127),(R (R Z6851 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z969,Z4210,(R Z7363 u104 104),Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2504 u104 104),Z5615,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3533,Z6982,(R u1 Z414 1)⟩,⟨Z1094,Z4362,Z7485,Z1094⟩,⟨Z1874,Z5216,Z1874,Z1874⟩,⟨(R Z2670 u56 56),(R Z5760 u102 102),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z593,Z3692,Z7112,Z593⟩,⟨(R u90 Z1334 90),(R Z4616 u102 102),(R Z7631 u116 116),(R u90 Z1334 90)⟩,⟨Z2107,(R Z5321 u86 86),Z2107,Z2107⟩,⟨Z2971,Z6079,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z747 79),Z3875,(R Z7245 u116 116),(R u79 Z747 79)⟩,⟨Z1470,(R Z4957 u102 102),Z7747,Z1470⟩,⟨Z2326,(R Z5413 u86 86),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3184,Z6749,(R u1 Z5 1)⟩,⟨Z758,Z3881,(R (R Z7252 u44 44) u108 108),Z758⟩,⟨Z1490,Z4962,(R (R Z7754 u44 44) u108 108),Z1490⟩,⟨Z2343,Z5436,Z2343,Z2343⟩⟩,⟨⟨(R u72 Z173 72),Z3320,(R (R (R Z6864 u44 44) u104 104) u108 108),(R u72 Z173 72)⟩,⟨Z974,Z4222,(R Z7382 u104 104),Z974⟩,⟨Z1723,Z5092,Z1723,Z1723⟩,⟨(R u49 Z2512 49),Z5634,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3542,Z6990,(R u65 Z437 65)⟩,⟨Z1129,Z4428,(R Z7501 u88 88),Z1129⟩,⟨Z1911,Z5237,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z5775,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z612,Z3701,(R (R Z7123 u44 44) u108 108),Z612⟩,⟨(R u90 Z1339 90),Z4628,Z7637,(R u90 Z1339 90)⟩,⟨Z2113,(R Z5340 u86 86),Z2113,Z2113⟩,⟨Z2992,Z6131,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3218,Z6780,(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4076,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u79 Z794 79)⟩,⟨Z1520,Z5008,(R (R Z7790 u44 44) u108 108),Z1520⟩,⟨Z2360,Z5460,Z2360,Z2360⟩⟩,⟨⟨(R u65 Z225 65),Z3357,(R Z6903 u88 88),(R u65 Z225 65)⟩,⟨Z990,(R Z4269 u86 86),(R (R Z7408 u88 88) u116 116),Z990⟩,⟨Z1772,(R Z5139 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2533 113),Z5683,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3579,(R (R (R Z7017 u44 44) u104 104) u108 108),(R Z483 u26 26)⟩,⟨(R Z1180 u88 88),Z4484,(R Z7521 u88 88),(R Z1180 u88 88)⟩,⟨Z1933,Z5261,Z1933,Z1933⟩,⟨(R Z2775 u56 56),(R Z5803 u102 102),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u79 Z658 79),Z3743,(R (R (R Z7164 u44 44) u108 108) u116 116),(R u79 Z658 79)⟩,⟨Z1388,Z4704,Z7677,Z1388⟩,⟨Z2145,(R Z5357 u86 86),Z2145,Z2145⟩,⟨Z3018,(R Z6371 u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3248 127),(R (R Z6803 u88 88) u116 116),(R u65 Z63 65)⟩,⟨(R Z888 u26 26),Z4122,(R (R Z7317 u88 88) u116 116),(R Z888 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5041,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2386,Z5484,Z2386,Z2386⟩⟩,⟨⟨(R Z273 u8 8),Z3452,(R Z6932 u88 88),(R Z273 u8 8)⟩,⟨Z1046,(R Z4298 u86 86),(R (R Z7439 u44 44) u108 108),Z1046⟩,⟨Z1814,Z5170,Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R Z5721 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3619,(R Z7046 u104 104),(R u15 Z517 15)⟩,⟨(R u90 Z1262 90),Z4524,(R Z7545 u88 88),(R u90 Z1262 90)⟩,⟨Z1981,(R Z5281 u102 102),Z1981,Z1981⟩,⟨(R u127 Z2846 127),Z5858,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z705,Z3787,(R Z7199 u116 116),Z705⟩,⟨(R Z1415 u26 26),Z4922,(R Z7702 u116 116),(R Z1415 u26 26)⟩,⟨Z2180,(R Z5376 u86 86),Z2180,Z2180⟩,⟨Z3080,(R (R Z6551 u44 44) u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3270 63),Z6835,(R u65 Z116 65)⟩,⟨Z948,Z4176,(R Z7346 u104 104),Z948⟩,⟨Z1645,Z5072,(R Z7852 u116 116),Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5599 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u72 Z380 72),Z3498,(R (R Z6952 u88 88) u104 104),(R u72 Z380 72)⟩,⟨Z1083,Z4340,(R (R (R Z7469 u44 44) u104 104) u108 108),Z1083⟩,⟨(R Z1843 u44 44),(R Z5203 u86 86),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2632 113),Z5745,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z562,Z3663,(R Z7079 u116 116),Z562⟩,⟨(R u90 Z1323 90),Z4568,(R Z7585 u116 116),(R u90 Z1323 90)⟩,⟨Z2041,Z5306,Z2041,Z2041⟩,⟨(R u49 Z2932 49),Z6031,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z730 15),Z3854,Z7227,(R u15 Z730 15)⟩,⟨Z1439,(R Z4944 u86 86),Z7728,Z1439⟩,⟨(R Z2236 u108 108),(R Z5398 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),(R (R (R Z6677 u44 44) u108 108) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3198,Z6755,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z3885,(R Z7258 u104 104),(R u15 Z764 15)⟩,⟨Z1497,(R Z4982 u102 102),(R (R Z7761 u44 44) u108 108),Z1497⟩,⟨Z2348,Z5443,Z2348,Z2348⟩⟩,⟨⟨(R u72 Z180 72),Z3325,(R (R Z6874 u44 44) u108 108),(R u72 Z180 72)⟩,⟨Z978,Z4236,(R (R (R Z7389 u44 44) u108 108) u116 116),Z978⟩,⟨Z1736,Z5098,Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R Z5654 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3547,Z6997,(R u65 Z447 65)⟩,⟨Z1135,Z4444,(R (R Z7505 u88 88) u104 104),Z1135⟩,⟨(R Z1918 u102 102),Z5246,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2727 113),(R Z5789 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z616 u108 108),Z3707,Z7139,(R Z616 u108 108)⟩,⟨Z1344,Z4644,Z7644,Z1344⟩,⟨Z2121,(R Z5344 u86 86),Z2121,Z2121⟩,⟨(R u90 Z2998 90),Z6163,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨Z35,Z3224,Z6785,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4084,(R Z7290 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1529,Z5013,(R Z7801 u104 104),Z1529⟩,⟨Z2364,Z5465,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z233 65),Z3412,Z6907,(R u65 Z233 65)⟩,⟨Z1010,(R Z4274 u86 86),(R Z7420 u116 116),Z1010⟩,⟨Z1786,Z5144,Z1786,Z1786⟩,⟨(R u113 Z2537 113),Z5703,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3593,(R Z7021 u104 104),(R u90 Z491 90)⟩,⟨Z1193,Z4494,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1193⟩,⟨Z1937,Z5266,Z1937,Z1937⟩,⟨(R Z2779 u56 56),(R Z5812 u102 102),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z676,Z3758,Z7173,Z676⟩,⟨Z1393,Z4718,(R (R Z7681 u44 44) u108 108),Z1393⟩,⟨Z2155,(R Z5363 u86 86),Z2155,Z2155⟩,⟨(R u63 Z3030 63),(R (R Z6473 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3252 127),(R (R Z6813 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z913 u86 86),Z4130,(R Z7329 u116 116),(R Z913 u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5057 u86 86),(R (R Z7833 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2395 u102 102),Z5492,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z300,Z3460,Z6938,Z300⟩,⟨Z1064,(R Z4310 u86 86),(R Z7446 u104 104),Z1064⟩,⟨Z1819,Z5186,Z1819,Z1819⟩,⟨(R u113 Z2573 113),Z5728,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3635,Z7056,(R u15 Z530 15)⟩,⟨(R u90 Z1268 90),Z4536,(R (R Z7551 u88 88) u104 104),(R u90 Z1268 90)⟩,⟨Z2001,Z5286,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z5868,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z715,Z3799,(R Z7204 u88 88),Z715⟩,⟨(R u90 Z1424 90),(R Z4928 u102 102),(R Z7709 u116 116),(R u90 Z1424 90)⟩,⟨(R Z2185 u108 108),(R (R Z5382 u86 86) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3092 u44 44),Z6579,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u120 Z3292 120) 127),Z6839,(R u65 Z127 65)⟩,⟨Z952,(R Z4190 u86 86),Z7354,Z952⟩,⟨(R Z1656 u88 88),(R Z5077 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2475 u44 44),Z5604,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3519,(R Z6958 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1087,Z4348,(R (R Z7474 u44 44) u108 108),Z1087⟩,⟨(R (R Z1866 u104 104) u108 108),Z5209,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2636 113),Z5752,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z579,Z3682,(R (R Z7088 u88 88) u104 104),Z579⟩,⟨(R u90 Z1327 90),(R Z4592 u102 102),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u90 Z1327 90)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5314 u86 86),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u113 Z2947 113),(R Z6047 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z735 15),Z3862,Z7237,(R u15 Z735 15)⟩,⟨Z1452,(R Z4948 u86 86),(R (R Z7736 u44 44) u108 108),Z1452⟩,⟨Z2241,(R Z5403 u86 86),Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,(R Z6761 u116 116),(R u65 Z22 65)⟩,⟨(R u79 (R u72 Z786 72) 79),Z3958,(R (R Z7267 u44 44) u108 108),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1503,Z4991,(R Z7766 u116 116),Z1503⟩,⟨Z2352,Z5447,Z2352,Z2352⟩⟩,⟨⟨(R u72 Z186 72),Z3331,Z6879,(R u72 Z186 72)⟩,⟨Z982,Z4250,(R Z7396 u116 116),Z982⟩,⟨(R Z1759 u102 102),Z5127,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2525 113),Z5662,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z455,Z3555,(R Z7002 u104 104),Z455⟩,⟨Z1150,Z4464,(R Z7511 u88 88),Z1150⟩,⟨Z1923,Z5250,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z5794 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3718,Z7148,(R u15 Z622 15)⟩,⟨Z1363,Z4660,(R Z7649 u116 116),Z1363⟩,⟨Z2131,(R Z5348 u86 86),Z2131,Z2131⟩,⟨(R u90 Z3004 90),Z6211,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3233 63),(R Z6790 u116 116),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4096,(R (R Z7302 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1536,(R Z5021 u102 102),(R (R Z7808 u44 44) u108 108),Z1536⟩,⟨Z2368,(R Z5473 u102 102),Z2368,Z2368⟩⟩,⟨⟨Z244,Z3418,(R (R Z6912 u44 44) u108 108),Z244⟩,⟨(R Z1020 u116 116),(R Z4282 u86 86),(R Z7427 u104 104),(R Z1020 u116 116)⟩,⟨Z1796,Z5152,Z1796,Z1796⟩,⟨Z2541,Z5710,Z2541,Z2541⟩⟩,⟨⟨(R u90 Z499 90),Z3598,(R (R Z7029 u44 44) u108 108),(R u90 Z499 90)⟩,⟨(R (R Z1208 u8 8) u56 56),Z4508,(R (R Z7532 u88 88) u104 104),(R (R Z1208 u8 8) u56 56)⟩,⟨Z1942,Z5270,Z1942,Z1942⟩,⟨Z2806,Z5824,Z2806,Z2806⟩⟩,⟨⟨Z688,Z3762,(R Z7181 u104 104),Z688⟩,⟨Z1401,Z4904,Z7689,Z1401⟩,⟨(R Z2160 u44 44),(R Z5367 u86 86),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3051 127),Z6487,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3259 127),(R Z6826 u116 116),(R u65 Z71 65)⟩,⟨Z926,Z4144,(R Z7336 u104 104),Z926⟩,⟨Z1620,Z5062,Z7838,Z1620⟩,⟨(R Z2399 u102 102),Z5499,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3465,(R Z6943 u116 116),(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),Z4322,Z7452,(R Z1074 u86 86)⟩,⟨Z1825,(R Z5195 u86 86),Z1825,Z1825⟩,⟨(R u113 Z2577 113),Z5733,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3642,(R (R Z7063 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R u90 Z1315 90),Z4546,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u90 Z1315 90)⟩,⟨(R Z2024 u104 104),Z5291,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),Z5887,(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨Z719,Z3813,(R (R (R Z7210 u44 44) u88 88) u108 108),Z719⟩,⟨Z1430,Z4935,(R Z7716 u104 104),Z1430⟩,⟨Z2189,(R (R Z5386 u86 86) u102 102),Z2189,Z2189⟩,⟨(R Z3097 u44 44),Z6595,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3296 127),(R Z6845 u116 116),Z141⟩,⟨Z965,Z4204,(R Z7359 u116 116),Z965⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5081 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u44 44),Z5610,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z406,Z3528,Z6973,Z406⟩,⟨Z1091,Z4355,(R (R Z7482 u44 44) u108 108),Z1091⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5213 u102 102),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2667,(R Z5756 u102 102),Z2667,Z2667⟩⟩,⟨⟨(R Z589 u44 44),Z3689,(R (R Z7102 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u90 Z1331 90),(R Z4602 u102 102),(R (R Z7625 u44 44) u108 108),(R u90 Z1331 90)⟩,⟨Z2095,(R (R Z5318 u86 86) u102 102),Z2095,Z2095⟩,⟨Z2965,Z6063,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z743 79),Z3868,Z7242,(R u79 Z743 79)⟩,⟨Z1464,Z4954,(R (R Z7743 u44 44) u108 108),Z1464⟩,⟨Z2318,(R Z5408 u86 86),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6733,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3212,Z6768,(R u65 Z26 65)⟩,⟨(R u79 Z790 79),(R Z4060 u86 86),(R Z7276 u104 104),(R u79 Z790 79)⟩,⟨Z1510,Z5004,(R (R Z7782 u44 44) u108 108),Z1510⟩,⟨Z2356,(R Z5455 u102 102),Z2356,Z2356⟩⟩,⟨⟨(R u1 Z200 1),Z3345,(R (R Z6896 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z986,(R Z4262 u86 86),(R Z7402 u88 88),Z986⟩,⟨(R Z1763 u102 102),Z5134,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2529 113),Z5668,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z470,Z3572,(R Z7009 u104 104),Z470⟩,⟨Z1167,Z4476,(R (R Z7515 u88 88) u104 104),Z1167⟩,⟨Z1928,Z5256,Z1928,Z1928⟩,⟨(R u113 Z2745 113),(R Z5798 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3735,(R Z7154 u104 104),(R u79 Z647 79)⟩,⟨Z1370,Z4678,(R (R Z7662 u44 44) u108 108),Z1370⟩,⟨Z2141,(R Z5353 u86 86),Z2141,Z2141⟩,⟨Z3008,Z6219,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3238 63),(R Z6795 u88 88),(R u1 Z43 1)⟩,⟨Z877,Z4108,(R Z7308 u88 88),Z877⟩,⟨(R u90 Z1545 90),Z5032,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u90 Z1545 90)⟩,⟨Z2378,(R Z5479 u102 102),Z2378,Z2378⟩⟩,⟨⟨Z267,Z3433,Z6916,Z267⟩,⟨Z1025,(R Z4290 u86 86),Z7434,Z1025⟩,⟨Z1800,(R Z5160 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2545 49),(R Z5717 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3615,Z7036,(R u90 Z504 90)⟩,⟨(R Z1256 u26 26),Z4516,(R (R Z7539 u88 88) u104 104),(R Z1256 u26 26)⟩,⟨Z1949,(R Z5277 u102 102),Z1949,Z1949⟩,⟨(R u127 (R u120 Z2834 120) 127),Z5839,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z695,Z3767,Z7190,Z695⟩,⟨Z1411,(R Z4912 u102 102),(R Z7694 u116 116),Z1411⟩,⟨Z2170,(R Z5372 u86 86),Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z6527,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3264,Z6831,(R u1 Z92 1)⟩,⟨Z938,Z4160,Z7342,Z938⟩,⟨Z1628,Z5067,(R (R (R Z7846 u44 44) u108 108) u116 116),Z1628⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5505,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3491,(R Z6947 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1079,Z4332,(R Z7461 u104 104),Z1079⟩,⟨Z1834,(R (R Z5199 u86 86) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2598 49),Z5739,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3651,Z7071,(R u79 Z551 79)⟩,⟨(R u90 Z1319 90),Z4552,Z7567,(R u90 Z1319 90)⟩,⟨Z2029,Z5297,Z2029,Z2029⟩,⟨(R u49 Z2917 49),Z5963,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z723,Z3843,Z7217,Z723⟩,⟨(R u90 Z1434 90),(R Z4940 u86 86),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u90 Z1434 90)⟩,⟨(R Z2212 u44 44),(R Z5393 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6655 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z165,(R u127 Z3300 127),(R Z6853 u116 116),Z165⟩,⟨Z970,Z4211,(R (R Z7372 u44 44) u108 108),Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5618 u102 102),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3536,(R Z6985 u104 104),(R u1 Z415 1)⟩,⟨Z1095,Z4363,(R Z7486 u116 116),Z1095⟩,⟨Z1892,Z5218,Z1892,Z1892⟩,⟨Z2671,Z5764,Z2671,Z2671⟩⟩,⟨⟨Z599,Z3694,(R (R Z7113 u44 44) u108 108),Z599⟩,⟨(R u90 Z1335 90),(R Z4618 u102 102),Z7633,(R u90 Z1335 90)⟩,⟨Z2108,(R Z5322 u86 86),Z2108,Z2108⟩,⟨Z2976,(R (R Z6083 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z748 79),Z3876,Z7246,(R u79 Z748 79)⟩,⟨Z1471,Z4958,(R (R (R Z7749 u44 44) u104 104) u108 108),Z1471⟩,⟨Z2330,(R Z5414 u86 86),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6740,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3188,(R Z6750 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z3882,(R Z7254 u116 116),(R u15 Z759 15)⟩,⟨Z1494,Z4964,Z7755,Z1494⟩,⟨Z2344,Z5439,Z2344,Z2344⟩⟩,⟨⟨(R u72 Z174 72),Z3322,(R (R Z6866 u104 104) u116 116),(R u72 Z174 72)⟩,⟨Z975,Z4224,(R (R Z7383 u44 44) u108 108),Z975⟩,⟨Z1725,(R Z5093 u102 102),Z1725,Z1725⟩,⟨(R u49 Z2514 49),Z5639,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3543,Z6993,(R u65 Z440 65)⟩,⟨Z1130,Z4432,(R Z7502 u88 88),Z1130⟩,⟨Z1912,(R Z5238 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z5779,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z613 u108 108),Z3703,(R Z7125 u116 116),(R Z613 u108 108)⟩,⟨(R u90 Z1340 90),Z4632,(R (R Z7638 u44 44) u108 108),(R u90 Z1340 90)⟩,⟨Z2115,(R Z5341 u86 86),Z2115,Z2115⟩,⟨Z2994,Z6139,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3220,Z6781,(R u65 Z31 65)⟩,⟨Z811,Z4078,(R (R Z7285 u44 44) u108 108),Z811⟩,⟨(R Z1525 u26 26),Z5010,(R Z7795 u116 116),(R Z1525 u26 26)⟩,⟨Z2361,Z5462,Z2361,Z2361⟩⟩,⟨⟨(R u65 Z226 65),Z3359,Z6904,(R u65 Z226 65)⟩,⟨Z998,(R Z4270 u86 86),(R Z7409 u88 88),Z998⟩,⟨Z1773,Z5140,Z1773,Z1773⟩,⟨(R u113 Z2534 113),Z5685,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3585,(R Z7018 u104 104),(R Z484 u26 26)⟩,⟨Z1183,Z4486,(R Z7522 u88 88),Z1183⟩,⟨Z1934,Z5262,Z1934,Z1934⟩,⟨(R Z2776 u56 56),(R Z5807 u102 102),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u79 Z659 79),Z3745,(R (R Z7166 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1389,Z4706,(R (R Z7678 u44 44) u108 108),Z1389⟩,⟨Z2146,(R Z5359 u86 86),Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R Z6379 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3249 127),(R Z6804 u88 88),(R u65 Z64 65)⟩,⟨(R Z889 u26 26),Z4124,(R Z7319 u88 88),(R Z889 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5043,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2387,Z5486,Z2387,Z2387⟩⟩,⟨⟨(R u72 Z275 72),Z3454,Z6934,(R u72 Z275 72)⟩,⟨Z1048,(R Z4300 u86 86),(R Z7441 u116 116),Z1048⟩,⟨Z1815,Z5176,Z1815,Z1815⟩,⟨(R u49 Z2550 49),(R Z5723 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3620,(R (R Z7048 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1264 90),Z4528,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u90 Z1264 90)⟩,⟨Z1987,(R Z5283 u102 102),Z1987,Z1987⟩,⟨(R u127 Z2847 127),Z5859,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z706,Z3793,Z7200,Z706⟩,⟨(R u90 Z1421 90),Z4924,Z7706,(R u90 Z1421 90)⟩,⟨Z2182,(R Z5378 u86 86),Z2182,Z2182⟩,⟨Z3084,Z6555,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3271 63),(R Z6836 u116 116),(R u65 Z117 65)⟩,⟨Z949,Z4184,(R (R Z7348 u44 44) u108 108),Z949⟩,⟨(R Z1653 u88 88),(R Z5073 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5600,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u72 Z390 72),Z3500,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u72 Z390 72)⟩,⟨Z1084,Z4342,(R (R Z7471 u104 104) u116 116),Z1084⟩,⟨(R Z1844 u44 44),(R Z5204 u86 86),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2633 113),Z5746,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z565,Z3672,Z7081,Z565⟩,⟨(R u90 Z1324 90),Z4572,(R Z7590 u104 104),(R u90 Z1324 90)⟩,⟨(R Z2051 u56 56),Z5308,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2940 113),Z6035,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z731 15),Z3858,Z7228,(R u15 Z731 15)⟩,⟨Z1440,(R Z4945 u86 86),(R Z7730 u116 116),Z1440⟩,⟨(R Z2237 u108 108),(R Z5399 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3199,Z6756,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z3886,(R (R Z7260 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1499,Z4984,(R (R Z7762 u44 44) u108 108),Z1499⟩,⟨Z2349,Z5444,Z2349,Z2349⟩⟩,⟨⟨Z182,Z3326,(R (R (R Z6875 u44 44) u108 108) u116 116),Z182⟩,⟨Z979,Z4238,(R (R Z7390 u44 44) u108 108),Z979⟩,⟨Z1737,Z5100,Z1737,Z1737⟩,⟨(R u49 Z2521 49),Z5656,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3550,(R Z6998 u116 116),(R u65 Z449 65)⟩,⟨Z1141,Z4448,(R (R (R Z7507 u44 44) u88 88) u108 108),Z1141⟩,⟨(R Z1919 u102 102),Z5247,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2731 113),(R Z5790 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z617 u108 108),Z3708,(R (R Z7140 u44 44) u108 108),(R Z617 u108 108)⟩,⟨Z1349,Z4648,(R Z7645 u104 104),Z1349⟩,⟨Z2122,(R Z5345 u86 86),Z2122,Z2122⟩,⟨(R u90 Z3001 90),(R Z6178 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3225,(R Z6786 u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4086 u102 102),(R Z7291 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1530,Z5014,(R (R Z7803 u44 44) u108 108),Z1530⟩,⟨Z2365,Z5469,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z237 65),Z3413,Z6908,(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),(R Z4276 u86 86),Z7423,(R Z1017 u88 88)⟩,⟨Z1787,Z5146,Z1787,Z1787⟩,⟨(R u113 Z2538 113),Z5704,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3594,(R (R Z7022 u44 44) u108 108),(R u90 Z495 90)⟩,⟨(R Z1204 u56 56),Z4496,(R Z7527 u88 88),(R Z1204 u56 56)⟩,⟨Z1938,Z5267,Z1938,Z1938⟩,⟨(R u120 Z2781 120),(R Z5813 u102 102),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z677,Z3759,(R Z7174 u88 88),Z677⟩,⟨Z1394,Z4720,(R Z7685 u116 116),Z1394⟩,⟨Z2156,(R (R Z5364 u86 86) u102 102),Z2156,Z2156⟩,⟨(R u63 Z3035 63),(R (R Z6474 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3253 127),(R Z6815 u116 116),(R u65 Z68 65)⟩,⟨Z917,Z4132,Z7331,Z917⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5058,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2396 u102 102),Z5493,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3462,(R Z6939 u104 104),(R u15 Z315 15)⟩,⟨(R Z1070 u86 86),(R Z4312 u86 86),(R (R Z7448 u44 44) u108 108),(R Z1070 u86 86)⟩,⟨Z1821,Z5188,Z1821,Z1821⟩,⟨(R u113 Z2574 113),Z5730,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3637,Z7057,(R u15 Z531 15)⟩,⟨Z1273,Z4538,(R (R (R Z7552 u44 44) u88 88) u108 108),Z1273⟩,⟨Z2002,Z5287,Z2002,Z2002⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),Z5871,(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩⟩,⟨⟨Z716,Z3800,(R Z7205 u88 88),Z716⟩,⟨Z1425,Z4929,(R (R (R Z7713 u44 44) u104 104) u108 108),Z1425⟩,⟨(R Z2186 u108 108),(R (R Z5383 u86 86) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3094 u44 44),(R (R Z6583 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3293 127),Z6840,(R u65 Z128 65)⟩,⟨Z960,(R Z4192 u86 86),(R Z7355 u104 104),Z960⟩,⟨(R Z1657 u88 88),(R Z5078 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2476 u44 44),Z5606,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3522,(R (R Z6966 u44 44) u108 108),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1088,Z4350,(R (R Z7479 u44 44) u108 108),Z1088⟩,⟨(R (R Z1867 u104 104) u116 116),Z5210,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2655,(R Z5753 u102 102),Z2655,Z2655⟩⟩,⟨⟨Z586,Z3683,(R (R (R Z7090 u44 44) u88 88) u108 108),Z586⟩,⟨(R u90 Z1328 90),(R Z4596 u102 102),(R (R Z7615 u104 104) u116 116),(R u90 Z1328 90)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5315 u86 86),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u113 Z2952 113),Z6051,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z737 15),Z3863,Z7238,(R u15 Z737 15)⟩,⟨Z1453,(R Z4950 u86 86),(R Z7738 u116 116),Z1453⟩,⟨Z2295,(R Z5404 u86 86),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6695,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3203,Z6762,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4052,(R (R (R Z7273 u44 44) u104 104) u108 108),(R u79 Z787 79)⟩,⟨Z1504,Z4995,(R Z7767 u116 116),Z1504⟩,⟨Z2353,Z5450,Z2353,Z2353⟩⟩,⟨⟨Z187,Z3333,(R Z6881 u116 116),Z187⟩,⟨Z983,Z4252,Z7397,Z983⟩,⟨(R Z1760 u102 102),Z5128,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2526 113),(R Z5663 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z459,Z3559,(R (R Z7004 u44 44) u108 108),Z459⟩,⟨Z1153,Z4466,(R Z7512 u88 88),Z1153⟩,⟨Z1925,Z5251,Z1925,Z1925⟩,⟨(R u113 Z2739 113),(R Z5795 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3719,Z7151,(R u15 Z634 15)⟩,⟨Z1364,Z4668,Z7651,Z1364⟩,⟨Z2133,(R Z5350 u86 86),Z2133,Z2133⟩,⟨Z3005,(R (R Z6213 u44 44) u108 108),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3234 63),Z6791,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4098,(R Z7304 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u90 Z1538 90),(R Z5025 u102 102),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u90 Z1538 90)⟩,⟨Z2369,(R Z5474 u102 102),Z2369,Z2369⟩⟩,⟨⟨Z247,Z3420,Z6913,Z247⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4284 u86 86),(R (R Z7429 u44 44) u108 108),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1797,Z5155,Z1797,Z1797⟩,⟨(R u49 Z2542 49),Z5713,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z500,Z3601,(R (R Z7030 u44 44) u108 108),Z500⟩,⟨Z1235,Z4510,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1235⟩,⟨Z1943,Z5273,Z1943,Z1943⟩,⟨(R u63 Z2821 63),Z5828,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z689,Z3763,(R (R Z7183 u44 44) u108 108),Z689⟩,⟨Z1402,(R Z4905 u86 86),(R Z7690 u104 104),Z1402⟩,⟨Z2167,(R Z5368 u86 86),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R Z6507 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3260 127),Z6827,Z88⟩,⟨Z927,Z4146,(R (R Z7338 u44 44) u108 108),Z927⟩,⟨Z1623,Z5063,(R Z7841 u116 116),Z1623⟩,⟨(R Z2400 u102 102),Z5501,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3467,Z6944,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1075,Z4324,(R Z7454 u104 104),Z1075⟩,⟨Z1828,(R Z5196 u86 86),Z1828,Z1828⟩,⟨(R Z2593 u116 116),Z5734,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u79 Z544 79),Z3644,(R Z7065 u116 116),(R u79 Z544 79)⟩,⟨(R u90 Z1316 90),Z4547,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u90 Z1316 90)⟩,⟨(R Z2025 u104 104),Z5292,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120),Z5947,(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z720,Z3823,(R (R Z7212 u88 88) u116 116),Z720⟩,⟨(R u90 Z1431 90),Z4936,(R (R Z7718 u44 44) u108 108),(R u90 Z1431 90)⟩,⟨Z2204,(R (R Z5388 u86 86) u102 102),Z2204,Z2204⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6611 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z161,(R u127 Z3297 127),Z6848,Z161⟩,⟨Z966,Z4206,Z7360,Z966⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5611,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3530,(R (R Z6977 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1092,Z4356,(R Z7483 u116 116),Z1092⟩,⟨Z1871,Z5214,Z1871,Z1871⟩,⟨(R Z2668 u56 56),(R Z5757 u102 102),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3690,Z7107,(R Z590 u44 44)⟩,⟨(R u90 Z1332 90),(R Z4604 u102 102),(R (R Z7626 u44 44) u108 108),(R u90 Z1332 90)⟩,⟨Z2096,(R Z5319 u86 86),Z2096,Z2096⟩,⟨Z2966,Z6067,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z744 79),Z3873,(R (R Z7243 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1465,Z4955,Z7744,Z1465⟩,⟨Z2319,(R Z5410 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6735,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3214,(R Z6772 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z791 79),Z4062,(R Z7277 u104 104),(R u79 Z791 79)⟩,⟨Z1514,Z5005,Z7783,Z1514⟩,⟨Z2357,Z5456,Z2357,Z2357⟩⟩,⟨⟨(R u1 Z201 1),Z3351,(R Z6898 u116 116),(R u1 Z201 1)⟩,⟨Z987,(R Z4264 u86 86),(R (R Z7404 u88 88) u104 104),Z987⟩,⟨Z1765,Z5136,Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z5671,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z472,Z3575,(R (R Z7011 u44 44) u108 108),Z472⟩,⟨(R Z1176 u88 88),(R Z4478 u102 102),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z1176 u88 88)⟩,⟨Z1929,Z5258,Z1929,Z1929⟩,⟨Z2753,(R Z5800 u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z648 79),Z3738,(R (R Z7155 u104 104) u116 116),(R u79 Z648 79)⟩,⟨Z1375,Z4680,(R (R (R Z7668 u44 44) u104 104) u108 108),Z1375⟩,⟨Z2142,(R (R Z5354 u86 86) u102 102),Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R Z6294 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3239 63),(R Z6796 u88 88),(R u1 Z44 1)⟩,⟨(R Z885 u26 26),Z4116,(R Z7309 u88 88),(R Z885 u26 26)⟩,⟨(R Z1550 u86 86),Z5035,(R Z7822 u104 104),(R Z1550 u86 86)⟩,⟨Z2380,(R Z5480 u102 102),Z2380,Z2380⟩⟩,⟨⟨(R Z270 u8 8),Z3434,(R (R Z6927 u44 44) u108 108),(R Z270 u8 8)⟩,⟨Z1027,(R Z4292 u86 86),Z7435,Z1027⟩,⟨Z1808,(R Z5163 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z5718 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z507,Z3616,Z7041,Z507⟩,⟨(R Z1257 u26 26),(R Z4518 u102 102),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z1257 u26 26)⟩,⟨Z1950,(R Z5278 u102 102),Z1950,Z1950⟩,⟨(R u127 (R u120 Z2837 120) 127),Z5848,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z696,Z3771,Z7191,Z696⟩,⟨Z1412,Z4917,Z7696,Z1412⟩,⟨Z2171,(R (R Z5373 u86 86) u102 102),Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6535,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3265 63),(R Z6832 u104 104),(R u1 Z104 1)⟩,⟨Z939,Z4164,Z7343,Z939⟩,⟨Z1629,Z5068,(R (R (R Z7847 u44 44) u108 108) u116 116),Z1629⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5508,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3493,(R Z6948 u88 88),(R u79 Z340 79)⟩,⟨Z1080,(R Z4334 u102 102),(R (R Z7463 u44 44) u108 108),Z1080⟩,⟨Z1837,(R Z5200 u86 86),Z1837,Z1837⟩,⟨(R u49 Z2607 49),Z5741,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3654,Z7074,(R u79 Z555 79)⟩,⟨(R u90 Z1320 90),(R Z4556 u102 102),(R (R Z7573 u44 44) u108 108),(R u90 Z1320 90)⟩,⟨Z2031,Z5299,Z2031,Z2031⟩,⟨(R u49 Z2920 49),(R Z5975 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z726 15),Z3847,(R Z7220 u104 104),(R u15 Z726 15)⟩,⟨(R u90 Z1435 90),(R Z4941 u86 86),(R (R Z7725 u44 44) u108 108),(R u90 Z1435 90)⟩,⟨(R Z2214 u44 44),(R Z5395 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6659,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3317,Z6854,(R Z166 u8 8)⟩,⟨Z971,Z4212,Z7376,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R Z5623 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3538,Z6986,(R u1 Z424 1)⟩,⟨Z1096,Z4364,(R Z7487 u116 116),Z1096⟩,⟨Z1893,Z5220,Z1893,Z1893⟩,⟨(R Z2672 u56 56),Z5766,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z602,Z3696,(R Z7115 u116 116),Z602⟩,⟨(R u90 Z1336 90),(R Z4619 u102 102),Z7634,(R u90 Z1336 90)⟩,⟨Z2109,(R Z5323 u86 86),Z2109,Z2109⟩,⟨Z2977,Z6087,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z751 79),Z3878,Z7247,(R u79 Z751 79)⟩,⟨Z1478,Z4959,(R (R Z7751 u104 104) u116 116),Z1478⟩,⟨Z2338,(R Z5417 u86 86),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36838 ok36838)
