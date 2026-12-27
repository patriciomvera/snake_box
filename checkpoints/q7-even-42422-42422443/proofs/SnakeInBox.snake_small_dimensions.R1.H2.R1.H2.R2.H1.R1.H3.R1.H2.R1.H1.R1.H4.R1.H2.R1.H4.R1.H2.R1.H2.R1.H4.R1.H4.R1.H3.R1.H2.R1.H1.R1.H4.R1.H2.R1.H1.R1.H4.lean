import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 801734199408476202) (lf 57349)) (node (lf 10335993998) (lf 927833892416241688) (lf 10335993998) (lf 10335993998)) (node (lf 58829174300683) (lf 981901275321548884) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 765688905688498188) (lf 7449960495) (lf 7449960495))) (node (node (lf 1188959098322862084) (lf 117660831776854) (lf 1098992666072973360) (lf 1188959098322862084)) (node (lf 129204361732267) (lf 819749701456150572) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618214931) (lf 909817291058266148) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732084797) (lf 7305649324896429572116) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 18143082815497) (lf 98966986227764) (lf 936859778536783932) (lf 18143082815497)) (node (lf 8929061901273753084066) (lf 783720899605282860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761433) (lf 1044949469739343952) (lf 1761433) (lf 1761433)) (node (lf 3260709) (lf 7674755343157132083220) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 684626314640162832) (lf 9002956974950468698186) (lf 12282159251)) (node (lf 68723570860085) (lf 981880382721572910) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 7231925392399170682888) (lf 7852597349) (lf 7852597349)) (node (lf 3178833) (lf 891802893421166628) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 3539327) (lf 882798992701292586) (lf 1204359)) (node (lf 10773348927598900822020) (lf 774702706844860440) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241738765) (lf 8322482288) (lf 6241738765) (lf 6241738765)) (node (lf 8255348851) (lf 76973062094860) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033271307) (lf 810742501865848876) (lf 97863783120946) (lf 5033271307)) (node (lf 59926403964965) (lf 95668786692142) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 107758515421232) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 974943) (lf 7305676346494193844244) (lf 974943) (lf 974943))) (node (node (lf 114358941237384) (lf 954870335869190202) (lf 127550597431356) (lf 114358941237384)) (node (lf 12148170901) (lf 8043600165833586163756) (lf 12148170901) (lf 12148170901)) (node (lf 990912328639266970) (lf 630578717843881992) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457327) (lf 1044916484659019796) (lf 3457327) (lf 3457327))) (node (node (lf 10268893333) (lf 6715389541134645952528) (lf 990907373990936658) (lf 10268893333)) (node (lf 1663171) (lf 837768494254080052) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 7453367386077380771848) (lf 7449944167) (lf 7449944167)) (node (lf 3490135) (lf 990882085223497764) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 107212048367632) (lf 1098976173398310960) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 810731504132325400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 1098955282677465100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020038157) (lf 94568939716652) (lf 7674755359649806499890) (lf 3020038157)) (node (lf 95119165653132) (lf 954863187835650102) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308438262509879364) (lf 114355585286204) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3383707) (lf 81371108605972) (lf 3383707) (lf 3383707))) (node (node (lf 14161436819) (lf 981901280086278228) (lf 7748569367438147846212) (lf 14161436819)) (node (lf 12282388647) (lf 954857687056285740) (lf 12282388647) (lf 12282388647)) (node (lf 14832853205) (lf 7231790284410349322248) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 891802890870849572) (lf 3522871) (lf 3522871))) (node (node (lf 1532059) (lf 6862999522521609830416) (lf 1532059) (lf 1532059)) (node (lf 13893165191) (lf 98963563479092) (lf 13893165191) (lf 13893165191)) (node (lf 1621361843598311524) (lf 9002956938666584981512) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3514795) (lf 7231925408891845099558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 981891931351760920) (lf 107759387836464) (lf 4765048839)) (node (lf 128104447402121) (lf 954846691403137048) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 747678908379611156) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 7748569336651822268428) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 95668451377198) (lf 9003056040948131495986) (lf 5301723143)) (node (lf 62125695672337) (lf 116559507816532) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295802005) (lf 1098986069003329604) (lf 14295802005) (lf 14295802005)) (node (lf 3227925) (lf 990873288056471572) (lf 3227925) (lf 3227925))) (node (node (lf 12147957909) (lf 13087211616) (lf 909835983628353606) (lf 12147957909)) (node (lf 1531963) (lf 810743596881182766) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 765686706665242632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 9002812838871671652388) (lf 3162439) (lf 3162439))) (node (node (lf 270363) (lf 954842293356625936) (lf 270363) (lf 270363)) (node (lf 14027366537) (lf 102262098362426) (lf 14027366537) (lf 14027366537)) (node (lf 7584194667) (lf 8559955859918876213260) (lf 7584194667) (lf 7584194667)) (node (lf 3195245) (lf 9002902911963730853926) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 909820588183748650) (lf 548869)) (node (lf 303139) (lf 92369178198040) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 116556286525524) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 8560054939110678544396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268778631) (lf 11275624560) (lf 1044956066809086000) (lf 10268778631)) (node (lf 6862972516324592599178) (lf 963864889532268588) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 90167202013220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366077) (lf 8117306064141126238228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26940249612297) (lf 107214464319540) (lf 1098989367538040892) (lf 26940249612297)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 1044950569250971730) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211559) (lf 7748569341049868779540) (lf 3211559) (lf 3211559))) (node (node (lf 14429905047) (lf 774711504548495376) (lf 1044946171472969802) (lf 14429905047)) (node (lf 11658900734477227950124) (lf 95665833902126) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315693637) (lf 8117369107938839773192) (lf 7315693637) (lf 7315693637)) (node (lf 3195219) (lf 8560199067492894195748) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597579) (lf 119859854393379) (lf 9002947950159027896362) (lf 1597579)) (node (lf 125905692598437) (lf 7822203197156533583896) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436383245) (lf 747672311309844488) (lf 5436383245) (lf 5436383245)) (node (lf 7718199347) (lf 7305712370893166362636) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 878301994438541356) (lf 7674728338052042227762) (lf 9597722763)) (node (lf 33538393350181) (lf 819754099502661684) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929206034056095482002) (lf 7248273456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3187075) (lf 8117333085738890510356) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 107214866874426) (lf 7674737355146901635140) (lf 1812111379)) (node (lf 134702322573461) (lf 819749698503360556) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337))) (node (node (lf 10268876937) (lf 8043555114444149587984) (lf 1044956067077619804) (lf 10268876937)) (node (lf 15369674949) (lf 927840487338524724) (lf 15369674949) (lf 15369674949)) (node (lf 7449927751) (lf 8560172030501967134728) (lf 7449927751) (lf 7449927751)) (node (lf 3440987) (lf 1098968476817391652) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 774708756306296856) (lf 114354578489392) (lf 11074084997)) (node (lf 100617059360903) (lf 819738702581776408) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 801717705861644300) (lf 114912858300615) (lf 114912858300615)) (node (lf 112434676557187077582389300) (lf 7748515293456293724172) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11610988683) (lf 810743601377476654) (lf 7748569357542543196210) (lf 11610988683)) (node (lf 26941189349415) (lf 100066833399862) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916741) (lf 7248535612) (lf 14295916741) (lf 14295916741)) (node (lf 3260681) (lf 7305712375291212873748) (lf 3260681) (lf 3260681))) (node (node (lf 29138736029701) (lf 116561319788628) (lf 9002947964452679057476) (lf 29138736029701)) (node (lf 100617260679318) (lf 963864886311043116) (lf 100617260679318) (lf 100617260679318)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 3178813) (lf 990882084149395492) (lf 3178813) (lf 3178813))) (node (node (lf 12550627467) (lf 810727104206766096) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 98964368916532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 1098953083654602760) (lf 15638241449) (lf 15638241449)) (node (lf 3228003) (lf 891803990382575654) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355786375) (lf 89620399194136) (lf 990900775847247920) (lf 13355786375)) (node (lf 15637749897) (lf 963853890657894424) (lf 15637749897) (lf 15637749897)) (node (lf 6510223377) (lf 882786897200971796) (lf 6510223377) (lf 6510223377)) (node (lf 66528440393833) (lf 9002947933666353479692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 878301994975412276) (lf 936856480001851452) (lf 11745239183)) (node (lf 1369155862660481040) (lf 119858042503258) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 134704470204565) (lf 990900776048754758) (lf 134704470204565) (lf 134704470204565)) (node (lf 3375385) (lf 7305793440084505690132) (lf 3375385) (lf 3375385))) (node (node (lf 14295670933) (lf 13087211632) (lf 9002947965552190685254) (lf 14295670933)) (node (lf 33539064422427) (lf 8043600166933097791534) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 8117333079141820743688) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 936838887815741476) (lf 3342663) (lf 3342663))) (node (node (lf 221207) (lf 981863890047156240) (lf 221207) (lf 221207)) (node (lf 1908945) (lf 954876377143345230) (lf 1908945) (lf 1908945)) (node (lf 7584194661) (lf 738667307924226060) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 1044926380263669798) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 93465736609834) (lf 548875)) (node (lf 1351843) (lf 6641602569237720039448) (lf 1351843) (lf 1351843)) (node (lf 5436432453) (lf 117655798022230) (lf 5436432453) (lf 5436432453)) (node (lf 62129722499121) (lf 76969840869388) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11342520453) (lf 11275624568) (lf 1099005860212703280) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 94569275260972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 936839988334166054) (lf 118211795902611) (lf 118211795902611)) (node (lf 14020088513050675347516) (lf 747678905225494548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 82209907429036952849072136) (lf 963877534855512118) (lf 114356457701436) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694811) (lf 120953527591004) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326247) (lf 9002947938064399990804) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 837761899331797008) (lf 945870278205522000) (lf 18143619751945)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549)) (node (lf 3342675) (lf 8117504231320823922724) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 878297594512916496) (lf 1098971775352274986) (lf 872488965)) (node (lf 8412526040113757855906) (lf 783709906368053272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7315628101) (lf 882780300131205128) (lf 7315628101) (lf 7315628101)) (node (lf 134156727763122) (lf 9002812825677532119052) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 11476787339) (lf 963877534184423468) (lf 882803390747803698) (lf 11476787339)) (node (lf 59927477755949) (lf 963869287578779700) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132995624981) (lf 97862910705714) (lf 51132995624981) (lf 51132995624981)) (node (lf 3252619) (lf 81367887380500) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 954876383787122766) (lf 891820485607211076) (lf 10134659219)) (node (lf 134702322458773) (lf 837764097012875308) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869909) (lf 8117197971152999383048) (lf 6241869909) (lf 6241869909)) (node (lf 3277107) (lf 765702100633337892) (lf 3277107) (lf 3277107))) (node (node (lf 3959644179) (lf 774698309066784784) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 954862084565925940) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 7674755336560062316552) (lf 15638257863) (lf 15638257863)) (node (lf 3244381) (lf 801731996492890150) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221601413) (lf 819738698689306648) (lf 7248248880) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 837753100017549336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936862535504150670) (lf 909804096918732812) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706416615636) (lf 9002893890470824935436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11610988677) (lf 837765199141748782) (lf 9002947954557074407474) (lf 11610988677)) (node (lf 96218744414351) (lf 102265856458810) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 909834883244310596) (lf 134705007206611) (lf 134705007206611)) (node (lf 3244301) (lf 8117369114535909539860) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645284720658) (lf 117660831383638) (lf 9002956971651933814852) (lf 10182981059645284720658)) (node (lf 1499305) (lf 94565516967980) (lf 1499305) (lf 1499305)) (node (lf 1585320401457348640) (lf 7231862342004387381256) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326269) (lf 801730897652367396) (lf 3326269) (lf 3326269))) (node (node (lf 14832328853) (lf 819734303461523472) (lf 14832328853) (lf 14832328853)) (node (lf 13356277897) (lf 963870383332311094) (lf 13356277897) (lf 13356277897)) (node (lf 8255283307) (lf 6567707499954620760076) (lf 8255283307) (lf 8255283307)) (node (lf 3178857) (lf 91266713354278) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 107213927809068) (lf 936859778536783920) (lf 13355901063)) (node (lf 32438747488267) (lf 83570400690200) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027448465) (lf 945837291984273428) (lf 14027448465) (lf 14027448465)) (node (lf 8389615731) (lf 990868891083964428) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745222791) (lf 954870335466537012) (lf 107759387836476) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 11275206752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 936859779543466058) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3359007) (lf 8117450179329202356244) (lf 3359007) (lf 3359007))) (node (node (lf 3691192343) (lf 13087244408) (lf 1044943972449714246) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 819750798014988334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 74770817613832) (lf 1892547) (lf 1892547)) (node (lf 3342667) (lf 7453367401470543560740) (lf 3342667) (lf 3342667))) (node (node (lf 516119) (lf 79173159485456) (lf 516119) (lf 516119)) (node (lf 1044949476048404616) (lf 981897974907617358) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8389501029) (lf 8117306059743079727116) (lf 8389501029) (lf 8389501029)) (node (lf 3482023) (lf 891806189405732906) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 7674728333653995716650) (lf 1138821)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 6241738821) (lf 119854821277786) (lf 6241738821) (lf 6241738821)) (node (lf 13577312605488242360368) (lf 936825693676109836) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6198790635083801870468) (lf 11275305027) (lf 909824986230259762) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 837765199477293102) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605361377491) (lf 945849386612178986) (lf 133605361377491) (lf 133605361377491)) (node (lf 1007735) (lf 765693303735009300) (lf 1007735) (lf 1007735))) (node (node (lf 114908697043081) (lf 107214598438966) (lf 1098993765584617532) (lf 114908697043081)) (node (lf 64325524299813) (lf 810742499248603180) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 134148204101727) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260715) (lf 9002956945263654748180) (lf 3260715) (lf 3260715))) (node (node (lf 1261025489527685128) (lf 92368641392656) (lf 9003002014245277368400) (lf 1261025489527685128)) (node (lf 614467) (lf 819754095744565300) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 990866690986704904) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 8117513238520078680100) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 963877532305375248) (lf 936846584397054000) (lf 1409392645)) (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 990866691188293640) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 66528306159669) (lf 936825693676208140) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624500363) (lf 94564442988588) (lf 7748524321546269409330) (lf 13624500363)) (node (lf 59926403915789) (lf 98967321772084) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 97863783145522) (lf 64327672045637) (lf 64327672045637)) (node (lf 3318163) (lf 936830091722620948) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 113262784675918) (lf 8117477227315245695044) (lf 12013723795)) (node (lf 65424633258023) (lf 7896161321232462676012) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 6051198663690790535176) (lf 68725987057749) (lf 68725987057749)) (node (lf 3408183) (lf 765702103854563364) (lf 3408183) (lf 3408183))) (node (node (lf 6107389979) (lf 783705507516235792) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 981883681256456244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 936839987327270950) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 927848735823216664) (lf 936856480001851440) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 927825092565123096) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1044912086343999500) (lf 1712209) (lf 1712209)) (node (lf 1103514964915290292) (lf 8117477196528920117260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1140973575) (lf 981891932828155950) (lf 8560280139982768406578) (lf 1140973575)) (node (lf 11745411214) (lf 113260972736590) (lf 11745411214) (lf 11745411214)) (node (lf 14832804037) (lf 1044942872669356095) (lf 14832804037) (lf 14832804037)) (node (lf 3457297) (lf 882786895388966932) (lf 3457297) (lf 3457297))) (node (node (lf 10268876947) (lf 119859854639194) (lf 1044942872938086468) (lf 10268876947)) (node (lf 1482905) (lf 94566322405420) (lf 1482905) (lf 1482905)) (node (lf 942181) (lf 9002749773083725561864) (lf 942181) (lf 942181)) (node (lf 3195205) (lf 7674647265562168016932) (lf 3195205) (lf 3195205))) (node (node (lf 120956615032972) (lf 837748703044780048) (lf 120956615032972) (lf 120956615032972)) (node (lf 1908935) (lf 100063880609846) (lf 1908935) (lf 1908935)) (node (lf 7181262891) (lf 7453151215494289850380) (lf 7181262891) (lf 7181262891)) (node (lf 3309929) (lf 8560172046994641551398) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 107214464679988) (lf 945870276460675120) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 83571206127640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834460741651) (lf 1098959680724262932) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332411) (lf 738671705970737172) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187857) (lf 107214464090164) (lf 990900775847247932) (lf 1187857)) (node (lf 133603213615283) (lf 11275305072) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134423) (lf 111057922941002) (lf 14430134423) (lf 14430134423)) (node (lf 3522847) (lf 7674737328758622568468) (lf 3522847) (lf 3522847))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 8560226109981379395658) (lf 10268893331)) (node (lf 12550815914) (lf 954858784957300782) (lf 12550815914) (lf 12550815914)) (node (lf 1597603) (lf 1044909887320358920) (lf 1597603) (lf 1597603)) (node (lf 3408207) (lf 8560172045895129923620) (lf 3408207) (lf 3408207))) (node (node (lf 86441664369572614215221262) (lf 774711505085366296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5302214667) (lf 113258020077646) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 747674507984289804) (lf 7584211047) (lf 7584211047)) (node (lf 3277173) (lf 93465736511530) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 9002812842170206535722) (lf 90117)) (node (lf 2214797329) (lf 954855490180513816) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 116555749523540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927759) (lf 765688906493804556) (lf 7449927759) (lf 7449927759))) (node (node (lf 1188963496369373188) (lf 119859855032410) (lf 990907372917112880) (lf 1188963496369373188)) (node (lf 102815948431499) (lf 837764099965665324) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026183699) (lf 936838888822538276) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727732019293) (lf 7453223277486374420500) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 26939175837705) (lf 98964100112436) (lf 990902974870536252) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 783720900679024684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745049) (lf 114356457824336) (lf 1745049) (lf 1745049)) (node (lf 3309861) (lf 8117477200926966628372) (lf 3309861) (lf 3309861))) (node (node (lf 14429642899) (lf 684626315713904656) (lf 8560280153176907939914) (lf 14429642899)) (node (lf 68723570860077) (lf 981880384332185646) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 7453286321284087955464) (lf 7047258181) (lf 7047258181)) (node (lf 3244369) (lf 9002902910864219226148) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 107214463729699) (lf 9002893906963499352106) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 774702707113295896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315480589) (lf 630578720997998600) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 1098955282677366796) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 810742495423397932) (lf 1098976173398392882) (lf 2885902347)) (node (lf 33538124898317) (lf 95668786823214) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 114354578513968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 909407) (lf 7453250299084138692628) (lf 909407) (lf 909407))) (node (node (lf 114358941221000) (lf 963877535123947578) (lf 1099005860212703292) (lf 114358941221000)) (node (lf 16443154611) (lf 819749696624312364) (lf 16443154611) (lf 16443154611)) (node (lf 120960977617050) (lf 6567671468958578475016) (lf 120960977617050) (lf 120960977617050)) (node (lf 3506479) (lf 9003056024455457079316) (lf 3506479) (lf 3506479))) (node (node (lf 10268893321) (lf 6862963493724590800912) (lf 9003002015344788996178) (lf 10268893321)) (node (lf 1728707) (lf 837768494790950964) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 7674728314962298044424) (lf 7986815079) (lf 7986815079)) (node (lf 3539287) (lf 9003001990056021557284) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630814725) (lf 107212048400400) (lf 107756703416368) (lf 4630814725)) (node (lf 100617059377319) (lf 6863008534118911098904) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 738667311078342668) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 7305793435686459179020) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887652990688889487364) (lf 94566053601324) (lf 8560199075189475590194) (lf 9887652990688889487364)) (node (lf 11611226252) (lf 981884785599922230) (lf 11611226252) (lf 11611226252)) (node (lf 12544308438262509879316) (lf 115455096930364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3178761) (lf 1098959680723877908) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 116561319559252) (lf 8117504248913009967172) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 954857687324721196) (lf 12282388631) (lf 12282388631)) (node (lf 14832845012) (lf 7674512142180183867400) (lf 14832845012) (lf 14832845012)) (node (lf 3359035) (lf 909817289648767012) (lf 3359035) (lf 3359035))) (node (node (lf 1794203) (lf 7600869285471334072336) (lf 1794203) (lf 1794203)) (node (lf 15503909063) (lf 98964100350004) (lf 15503909063) (lf 15503909063)) (node (lf 1621361844068098150) (lf 990866692060708872) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3539297) (lf 801732000385220646) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 107212585041944) (lf 1098986069003108400) (lf 9597689991)) (node (lf 11342749833) (lf 954846691940007960) (lf 11342749833) (lf 11342749833)) (node (lf 53331750412305) (lf 765693306889125908) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 8117504218126684389388) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 107214061666350) (lf 1098976173398786098) (lf 5301985295)) (node (lf 1369121227842879504) (lf 116559507849300) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16443416725) (lf 909835982755938374) (lf 16443416725) (lf 16443416725)) (node (lf 3277077) (lf 1044916484390223892) (lf 3277077) (lf 3277077))) (node (node (lf 14295441557) (lf 13087244384) (lf 9002920943954426413126) (lf 14295441557)) (node (lf 33539064487979) (lf 810743598491795502) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 765686707470549000) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 882795691481989156) (lf 3211591) (lf 3211591))) (node (node (lf 270359) (lf 954842294161932304) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 102262903668794) (lf 1908933) (lf 1908933)) (node (lf 8389501035) (lf 666609717912698892) (lf 8389501035) (lf 8389501035)) (node (lf 3244397) (lf 7674755353052736733222) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 936842186350624810) (lf 90119)) (node (lf 319523) (lf 92369178263576) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 116556554960980) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913457) (lf 765688909715030028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11342520455) (lf 11275206723) (lf 120953527566384) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 981879288041783340) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 1098968476817285156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329235005) (lf 8560027921910960783380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44533509398537) (lf 878304194132918326) (lf 945870276460675132) (lf 44533509398537)) (node (lf 33538661834789) (lf 6862999537914772619308) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978131) (lf 115455969452114) (lf 67626206978131) (lf 67626206978131)) (node (lf 3227943) (lf 8117504222524730900500) (lf 3227943) (lf 3227943))) (node (node (lf 7896026202252887867526) (lf 783718703803252752) (lf 9003056054142271029322) (lf 7896026202252887867526)) (node (lf 1423205656064065580) (lf 95665565597742) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 7315693605) (lf 8560090965708674318344) (lf 7315693605) (lf 7315693605)) (node (lf 3227987) (lf 909817291930681380) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597587) (lf 13087211555) (lf 945849387484594218) (lf 1597587)) (node (lf 99517145063557) (lf 783709904489005080) (lf 99517145063557) (lf 99517145063557)) (node (lf 7315628113) (lf 765686709819359240) (lf 7315628113) (lf 7315628113)) (node (lf 16443662547) (lf 7674647252368028483596) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 837764099630121004) (lf 7748515314347014651954) (lf 10403029131)) (node (lf 26941055082509) (lf 837768498012176436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7248535600) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 8560054943508725055508) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 107214866939962) (lf 7748524331441874059332) (lf 3422724115)) (node (lf 12148056213) (lf 7822257251347178405932) (lf 12148056213) (lf 12148056213)) (node (lf 53332555817045) (lf 7453115184498247565320) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326257) (lf 747687705345048612) (lf 3326257) (lf 3326257))) (node (node (lf 1253525) (lf 774698307187736592) (lf 9003056064037875679324) (lf 1253525)) (node (lf 14295801989) (lf 927840487606960180) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 882780301003620360) (lf 7986798663) (lf 7986798663)) (node (lf 3473755) (lf 765703199339659302) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 878296495538143256) (lf 115454224334896) (lf 13221568645)) (node (lf 127005875364007) (lf 819738703118647320) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300559) (lf 76972189777932) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434528969722038816768052) (lf 8117450174931155845132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940485) (lf 878300895061114926) (lf 8117504239017405317170) (lf 9731940485)) (node (lf 61026184060971) (lf 100066833432630) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416787) (lf 134148203995196) (lf 16443416787) (lf 16443416787)) (node (lf 3293449) (lf 7453286327881157722132) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 981902379597906006) (lf 8117513256112264724548) (lf 46732801155093)) (node (lf 1499317) (lf 963864886579478572) (lf 1499317) (lf 1499317)) (node (lf 778319) (lf 738665108900970504) (lf 778319) (lf 778319)) (node (lf 3244349) (lf 1044925280483147812) (lf 3244349) (lf 3244349))) (node (node (lf 14698111115) (lf 810727105280507920) (lf 14698111115) (lf 14698111115)) (node (lf 14027382981) (lf 98964368982068) (lf 14027382981) (lf 14027382981)) (node (lf 128108541542568) (lf 6051198665889813790732) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260771) (lf 909818389160493094) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 107212585238552) (lf 1044943972181000240) (lf 11208351879)) (node (lf 1044928033423917192) (lf 981868288093667352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965201) (lf 891794096455729172) (lf 7583965201) (lf 7583965201)) (node (lf 206716307161204) (lf 8560235083095773691916) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13892722831) (lf 837768497676632116) (lf 945863679390810172) (lf 13892722831)) (node (lf 1466419) (lf 119858042634330) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1044943972181205062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 7822230218758660702340) (lf 8322416675) (lf 9002956972751445442630) (lf 7822230218758660702340)) (node (lf 67623924949019) (lf 819750796135940142) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876131) (lf 765686710691774472) (lf 1876131) (lf 1876131)) (node (lf 3162443) (lf 1044925280483246116) (lf 3162443) (lf 3162443))) (node (node (lf 221199) (lf 981863891926204432) (lf 221199) (lf 221199)) (node (lf 1712265) (lf 954876378217087054) (lf 1712265) (lf 1712265)) (node (lf 8389533805) (lf 738667308729532428) (lf 8389533805) (lf 8389533805)) (node (lf 3375473) (lf 1098969576329019430) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 1098971775351881770) (lf 286739)) (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 6241787979) (lf 117656066457686) (lf 6241787979) (lf 6241787979)) (node (lf 62129454063665) (lf 882782497342357516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268844169) (lf 11275272259) (lf 134148204101680) (lf 10268844169)) (node (lf 1417261) (lf 94569275293740) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 945847187588923430) (lf 133605361361107) (lf 133605361361107)) (node (lf 14020088513050675216444) (lf 6567788569145960087572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 82209907429036952849055752) (lf 981891933365026870) (lf 1098992666072973372) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 810742497369554988) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961290) (lf 1098999263142862940) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162411) (lf 8117513229723985657876) (lf 3162411) (lf 3162411))) (node (node (lf 10330320810210796666888) (lf 927833891879370768) (lf 9002956978249003581520) (lf 10330320810210796666888)) (node (lf 1597507) (lf 7822239241346715402292) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 891787497708158984) (lf 16443580645) (lf 16443580645)) (node (lf 3375445) (lf 8560226089090658467876) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 878301992559493136) (lf 97860561813552) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 6862999526919656341528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241689613) (lf 891787499385962504) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 882782497342455820) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 981891932693938220) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 59926672416781) (lf 981883686088294452) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158341) (lf 882803389875388466) (lf 64327135158341) (lf 64327135158341)) (node (lf 3260675) (lf 882786895388868628) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 9002902928456405270596) (lf 10403094675)) (node (lf 1098977826827436180) (lf 927836087681400876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605909) (lf 8559919828922833928200) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309875) (lf 7674611236765148987428) (lf 3309875) (lf 3309875))) (node (node (lf 6107127827) (lf 6641611572038928285712) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504854511682) (lf 954862085371232308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 8560199052099731406856) (lf 15638257831) (lf 15638257831)) (node (lf 3342685) (lf 91263492030502) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11074183301) (lf 819738699561877528) (lf 134148203708464) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 837753101091291160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114363102478478) (lf 936825694683004940) (lf 114363102478478) (lf 114363102478478)) (node (lf 134706416615604) (lf 7674737324360576057356) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 774698310208405636) (lf 927848737299611694) (lf 8560235103986494619698) (lf 774698310208405636)) (node (lf 96218677297294) (lf 102265856589882) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330785941) (lf 936856481008582724) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293453) (lf 8560090972305744085012) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840614172431630340) (lf 117660831416406) (lf 8560280149878373056580) (lf 83418980840614172431630340)) (node (lf 1499289) (lf 94566053838892) (lf 1499289) (lf 1499289)) (node (lf 12986944728738600452128) (lf 7453223270889304653832) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 7231925407792333471780) (lf 3350935) (lf 3350935))) (node (node (lf 14832328845) (lf 819734304535265296) (lf 14832328845) (lf 14832328845)) (node (lf 1712327) (lf 100063075106870) (lf 1712327) (lf 1712327)) (node (lf 7315742795) (lf 666609714691473420) (lf 7315742795) (lf 7315742795)) (node (lf 3211625) (lf 1098969576328626214) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 95668787241006) (lf 990902974870536240) (lf 13356032135)) (node (lf 58827026554891) (lf 83570937561112) (lf 58827026554891) (lf 58827026554891)) (node (lf 14027440272) (lf 990873288258060308) (lf 14027440272) (lf 14027440272)) (node (lf 8389615723) (lf 1044912086612508684) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892706439) (lf 963877534721294388) (lf 1098986069003108412) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 11275272288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 990902975072010314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3440927) (lf 8560172037099036901396) (lf 3440927) (lf 3440927))) (node (node (lf 5838675991) (lf 756688309945827344) (lf 1098987168515063878) (lf 5838675991)) (node (lf 94905178124557991190806554) (lf 837765194645454894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 882780298319101960) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 7674728330355460833316) (lf 3391821) (lf 3391821))) (node (node (lf 778263) (lf 79172891181072) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 113257214640206) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 8560027917512914272268) (lf 8389500973) (lf 8389500973)) (node (lf 3506545) (lf 936842186350526506) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 7748515309948968140842) (lf 1204357)) (node (lf 10773132750418740527108) (lf 7895981166252251250712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315480645) (lf 119855089713242) (lf 7315480645) (lf 7315480645)) (node (lf 13577312604388730732592) (lf 945832893065068556) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1138699) (lf 13087604860) (lf 936846584397135922) (lf 1138699)) (node (lf 59926672416811) (lf 927837192024866862) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410953375891) (lf 93465736896554) (lf 120410953375891) (lf 120410953375891)) (node (lf 1007727) (lf 6567806583544469602324) (lf 1007727) (lf 1007727))) (node (node (lf 79724123619464) (lf 107214598504502) (lf 1044956066809086012) (lf 79724123619464)) (node (lf 64325524299797) (lf 6863008545114027376684) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309867) (lf 8560280123490093989908) (lf 3309867) (lf 3309867))) (node (node (lf 1261025489527668744) (lf 92368641425424) (lf 1044949470007853136) (lf 1261025489527668744)) (node (lf 680003) (lf 819754096281436212) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1044909887320457224) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 945846088949710884) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 981891930814890000) (lf 990889780730806320) (lf 2483134469)) (node (lf 30239724199943) (lf 810731502253277208) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124497688330010636) (lf 1044909887320743944) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 68727329415221) (lf 990868890009960460) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7453250302387237781643) (lf 107213927219244) (lf 8117459203021131530290) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 98967321804852) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 97863783407666) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326211) (lf 945837291111579668) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 113262784806990) (lf 8560199085085080240196) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 8043735273822407524396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389402717) (lf 666607514862911496) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 801730896981262372) (lf 3424567) (lf 3424567))) (node (node (lf 10404369013426299748362) (lf 783705508053106704) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217821735768159698950) (lf 981883682330198068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 936823496532164616) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440993) (lf 1044926379994775590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 954870333587488792) (lf 945863679390810160) (lf 1105927)) (node (lf 128104447402149) (lf 927825093638864920) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223439) (lf 76973062479884) (lf 6510223439) (lf 6510223439)) (node (lf 134705476960436) (lf 8560199054298754662412) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 3154255887) (lf 107214061436974) (lf 990889781804892210) (lf 3154255887)) (node (lf 26941189365777) (lf 113260972867662) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443482325) (lf 1044942872669577284) (lf 16443482325) (lf 16443482325)) (node (lf 3522833) (lf 891794094777925652) (lf 3522833) (lf 3522833))) (node (node (lf 12147925139) (lf 119859854671962) (lf 9003056050843736145988) (lf 12147925139)) (node (lf 12148088985) (lf 94566322470956) (lf 12148088985) (lf 12148088985)) (node (lf 876647) (lf 747672308961034248) (lf 876647) (lf 876647)) (node (lf 3260741) (lf 8117369123332002562084) (lf 3260741) (lf 3260741))) (node (node (lf 14765211796) (lf 7822347307946563190800) (lf 14765211796) (lf 14765211796)) (node (lf 1630345) (lf 954865383100809274) (lf 1630345) (lf 1630345)) (node (lf 109412288176133265261412394) (lf 7674512144379207122956) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342697) (lf 882796793678037030) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271621) (lf 107214598897718) (lf 990906273405468720) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 83571206193176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026200147) (lf 90166329212964) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255266907) (lf 6567779561946705330196) (lf 8255266907) (lf 8255266907))) (node (node (lf 26939175854093) (lf 98966986162228) (lf 1044943972181000252) (lf 26939175854093)) (node (lf 102816619585683) (lf 11275305080) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211594469526) (lf 1098989367538212938) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178789) (lf 7748524305053594992660) (lf 3178789) (lf 3178789))) (node (node (lf 10268893319) (lf 6862873421732043227152) (lf 936859780415881290) (lf 10268893319)) (node (lf 12550815898) (lf 954858786031042606) (lf 12550815898) (lf 12550815898)) (node (lf 8929278100447367282850) (lf 74774038839304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 882795694166409252) (lf 3457359) (lf 3457359))) (node (node (lf 1269911) (lf 783718704340123672) (lf 1269911) (lf 1269911)) (node (lf 7181393995) (lf 113258020143182) (lf 7181393995) (lf 7181393995)) (node (lf 7584211023) (lf 7231871351402665394188) (lf 7584211023) (lf 7584211023)) (node (lf 3309941) (lf 1098971775351783466) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 882798990016872490) (lf 155653)) (node (lf 6509830169) (lf 981877087944785944) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 116556286394452) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119))) (node (node (lf 92918464454791) (lf 13087604832) (lf 115455969345584) (lf 92918464454791)) (node (lf 129205167038635) (lf 927836092513239084) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 990882084351082532) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727732019261) (lf 7674584206371291693076) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 44531361882121) (lf 107214464286772) (lf 1044946171204288572) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 783720901215895596) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14363033752) (lf 1098992666073096272) (lf 14363033752) (lf 14363033752)) (node (lf 3326245) (lf 8560199058696801173524) (lf 3326245) (lf 3326245))) (node (node (lf 12282159239) (lf 684626316250775568) (lf 990902975944425546) (lf 12282159239)) (node (lf 68723570810925) (lf 95665028595758) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258149) (lf 7674647250169005228040) (lf 7047258149) (lf 7047258149)) (node (lf 3293521) (lf 7674755351953225105444) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597575) (lf 107214597963811) (lf 8117504234619358806058) (lf 1597575)) (node (lf 99517413531813) (lf 6641611576436974796824) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241787973) (lf 666607518017028104) (lf 6241787973) (lf 6241787973)) (node (lf 7852679219) (lf 801717703512834060) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 878300894926897196) (lf 7305793456577180106802) (lf 5033385995)) (node (lf 59927477723179) (lf 95668786888750) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 115455096930352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093861976347205419070) (lf 7674611227969055965204) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 1204243) (lf 981891933633462330) (lf 134148204101692) (lf 1204243)) (node (lf 99517816152213) (lf 819749697698054188) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960977551514) (lf 630578718649188360) (lf 120960977551514) (lf 120960977551514)) (node (lf 3178801) (lf 1098959680724369428) (lf 3178801) (lf 3178801))) (node (node (lf 1253527) (lf 7600833256674315042832) (lf 9003056058540317540434) (lf 1253527)) (node (lf 1613893) (lf 927840485727911988) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 7748515291257270468616) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 1044925280752042020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 107213659242520) (lf 108856349261872) (lf 9463472261)) (node (lf 96218610196615) (lf 7822239225953552613400) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 765688908842614796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300533) (lf 7453367388276404027404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731940491) (lf 107213927415852) (lf 909824988512075826) (lf 9731940491)) (node (lf 11611177100) (lf 100066833203254) (lf 11611177100) (lf 11611177100)) (node (lf 12544308438262509764628) (lf 120952655151164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3211529) (lf 801722101559345172) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 116561319690324) (lf 8560226106682844512324) (lf 1220629)) (node (lf 12282290327) (lf 963864884700430380) (lf 12282290327) (lf 12282290327)) (node (lf 794719) (lf 7748299118475156291592) (lf 794719) (lf 794719)) (node (lf 3391803) (lf 936838887815643172) (lf 3391803) (lf 3391803))) (node (node (lf 12550627475) (lf 7822230214356251344912) (lf 12550627475) (lf 12550627475)) (node (lf 14430036103) (lf 98964368785460) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098148) (lf 9003001974662858768392) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162467) (lf 9002812839971183280166) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 89620399128600) (lf 936857579513495600) (lf 10134560903)) (node (lf 15637749925) (lf 954846692208443416) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 81370236190740) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 8560226075896518934540) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 819754091852234787) (lf 891820483057057852) (lf 9731956875)) (node (lf 1369155862660497452) (lf 117659019378774) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 134705007206597) (lf 936857580520210502) (lf 134705007206597) (lf 134705007206597)) (node (lf 3293461) (lf 81371108704276) (lf 3293461) (lf 3293461))) (node (node (lf 12147925125) (lf 8053981219) (lf 8560226107782356140102) (lf 12147925125)) (node (lf 33539064487963) (lf 810743598760230958) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 7231889363602151653384) (lf 1925349) (lf 1925349)) (node (lf 3260743) (lf 891802890870947876) (lf 3260743) (lf 3260743))) (node (node (lf 270351) (lf 963849491537641488) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 102262903799866) (lf 1613961) (lf 1613961)) (node (lf 7315742765) (lf 9002677717688710758412) (lf 7315742765) (lf 7315742765)) (node (lf 3260781) (lf 936839989206581286) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 990885382684377130) (lf 155655)) (node (lf 352291) (lf 92369178296344) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 981902372954128470) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 9002776796880513089548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122371432581) (lf 13087604848) (lf 1098999263142838320) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 94569275064364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 882796792805621798) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68726792364093) (lf 738671709997269012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 82209907356971112272592904) (lf 927848737836482614) (lf 990906273405468732) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 7600869300864496861228) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072694859) (lf 1098993765584724050) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260711) (lf 8560226080294565445652) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 810740301567524880) (lf 1098989367538319434) (lf 1253401)) (node (lf 516155) (lf 95665834033198) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 801715507710803976) (lf 7852564549) (lf 7852564549)) (node (lf 3277139) (lf 9002920925262728740900) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 990885383758381098) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 783709905562746904) (lf 125906229502117) (lf 125906229502117)) (node (lf 6241787917) (lf 74773166424072) (lf 6241787917) (lf 6241787917)) (node (lf 16443662515) (lf 8560090967907697573900) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 878304193461829676) (lf 8117450195821876772914) (lf 11476770955)) (node (lf 59926672416805) (lf 927840490559750196) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 134148203995184) (lf 51132995625029) (lf 51132995625029)) (node (lf 3219847) (lf 765693307761541140) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 102265521143866) (lf 8117459212916736180292) (lf 5570207763)) (node (lf 16443154597) (lf 837764095133827116) (lf 16443154597) (lf 16443154597)) (node (lf 6510321755) (lf 7674476113383164837896) (lf 6510321755) (lf 6510321755)) (node (lf 3162419) (lf 9002758795676143108132) (lf 3162419) (lf 3162419))) (node (node (lf 1253513) (lf 774698308261478416) (lf 1098999263142969436) (lf 1253513)) (node (lf 1026937276495052932) (lf 8043735278220454035508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 765703200144965670) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 878297595049787416) (lf 120952453562416) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 819738703387082776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 882782499154460684) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676543674628493180980) (lf 8560172032700990390284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 95117487743109) (lf 819750800632234030) (lf 8560226096787239862322) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 954865386858905658) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916693) (lf 891820484734795844) (lf 14295916693) (lf 14295916693)) (node (lf 3326217) (lf 7674647256766074994708) (lf 3326217) (lf 3326217))) (node (node (lf 10182836929063844724740) (lf 117660831187030) (lf 8560235113882099269700) (lf 10182836929063844724740)) (node (lf 12282405033) (lf 981879284283686956) (lf 12282405033) (lf 12282405033)) (node (lf 1585320401457348688) (lf 6567779555349635563528) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277117) (lf 90167201628196) (lf 3277117) (lf 3277117))) (node (node (lf 14698373275) (lf 810727105817378832) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 954863183003811894) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227)) (node (lf 3309923) (lf 936839987327369254) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 107212585271320) (lf 108858899480624) (lf 13355835527)) (node (lf 1400875) (lf 981868289704280088) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 909808494965243924) (lf 62128917192721) (lf 62128917192721)) (node (lf 206716307161192) (lf 9002956940865608237068) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11745222795) (lf 878304193998700596) (lf 990899676335603772) (lf 11745222795)) (node (lf 32439284441139) (lf 119858042699866) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 108858899685446) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 10939760752) (lf 990900776921169990) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 819750797209681966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 9002776794681489833992) (lf 1925351) (lf 1925351)) (node (lf 3195211) (lf 90167201726500) (lf 3195211) (lf 3195211))) (node (node (lf 516123) (lf 79172354179088) (lf 516123) (lf 516123)) (node (lf 15638077577) (lf 8043744299713359953998) (lf 15638077577) (lf 15638077577)) (node (lf 68727060930605) (lf 7231862344203410636812) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408241) (lf 93462515286058) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 7305793452179133595690) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 6862963498122637312024) (lf 1400995) (lf 1400995)) (node (lf 7315529803) (lf 117655798153302) (lf 7315529803) (lf 7315529803)) (node (lf 13577312605488510992464) (lf 891789696731316236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11342585993) (lf 13087604856) (lf 882803388063383602) (lf 11342585993)) (node (lf 26941055131685) (lf 810743601713020974) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410819158163) (lf 1044926379995160614) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020088513050138345532) (lf 747678906030800916) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 79724190736521) (lf 107214598307894) (lf 1044950569250865212) (lf 79724190736521)) (node (lf 64324987412501) (lf 810742498443296812) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 127550597431391) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 8560235087493820203028) (lf 3195179) (lf 3195179))) (node (node (lf 1261025489527685140) (lf 92368641196048) (lf 8560280156475442823248) (lf 1261025489527685140)) (node (lf 565315) (lf 8043600170231632674868) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 909801896486076424) (lf 15638241477) (lf 15638241477)) (node (lf 3391829) (lf 936838889694953508) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 882803388063301680) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 7600869289869380583448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315431437) (lf 936823495659749384) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867123) (lf 891789696731414540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 94564442800163) (lf 7453376416366379712562) (lf 11476885643)) (node (lf 33538124849165) (lf 98967321575476) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 936846585403932722) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 891794094777827348) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 7674755369545411149892) (lf 12013707411)) (node (lf 1499191) (lf 927836088755142700) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 630578721870413832) (lf 8389369947) (lf 8389369947)) (node (lf 3326259) (lf 8117333094534983532580) (lf 3326259) (lf 3326259))) (node (node (lf 3959644171) (lf 7822203192758487072784) (lf 3959644171) (lf 3959644171)) (node (lf 12027664488512300269574) (lf 963869283820683316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 909801898767892488) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 882796790993518630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 878301993096364056) (lf 891820483057057840) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 837753101628162072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114363102445710) (lf 945832893937762316) (lf 114363102445710) (lf 114363102445710)) (node (lf 134706416484532) (lf 9002902897670079692812) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1171471) (lf 954870335063883822) (lf 945853785531105330) (lf 1171471)) (node (lf 11745444006) (lf 102265856655418) (lf 11745444006) (lf 11745444006)) (node (lf 117112149942421) (lf 945863680263340100) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375377) (lf 801722104780570644) (lf 3375377) (lf 3375377))) (node (node (lf 10182981059645083369476) (lf 119859854442586) (lf 990899677409542212) (lf 10182981059645083369476)) (node (lf 12282306713) (lf 94566322274348) (lf 12282306713) (lf 12282306713)) (node (lf 1585320401457250336) (lf 7674584199774221926408) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 7305712384087305895972) (lf 3547567) (lf 3547567))) (node (node (lf 14832279693) (lf 819734305340571664) (lf 14832279693) (lf 14832279693)) (node (lf 15638077639) (lf 100063612108854) (lf 15638077639) (lf 15638077639)) (node (lf 7315742763) (lf 7231790286609372577804) (lf 7315742763) (lf 7315742763)) (node (lf 3228009) (lf 7453367402570055188518) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7305658333200028598407) (lf 98967321215011) (lf 111057922768944) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 83571205996568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1044916484390510612) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 9003056020057410568204) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 981891933230809140) (lf 909835981346619452) (lf 13892968591)) (node (lf 102816619602099) (lf 11275305056) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 1044946171204288575) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3473695) (lf 882786898073387028) (lf 3473695) (lf 3473695))) (node (node (lf 3691175955) (lf 6346364587667236257808) (lf 7748569370736682729546) (lf 3691175955)) (node (lf 102816351084699) (lf 837765195719196718) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 936823494652854280) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 7748515306650433257508) (lf 3457357) (lf 3457357))) (node (node (lf 516111) (lf 79173159616528) (lf 516111) (lf 516111)) (node (lf 6107553867) (lf 113257751511118) (lf 6107553867) (lf 6107553867)) (node (lf 110016824881924623630630956) (lf 738667311950757900) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539313) (lf 990885382684278826) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 8117450191423830261802) (lf 1597573)) (node (lf 10773348927599370608674) (lf 774702705234247704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5033730061) (lf 8053981280) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 990868890009862156) (lf 1990771) (lf 1990771))) (node (node (lf 1812045835) (lf 783720904101576748) (lf 990889780730888242) (lf 1812045835)) (node (lf 33538124898341) (lf 954858789789138990) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 1098971775352168490) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007711) (lf 765693304540315668) (lf 1007711) (lf 1007711))) (node (node (lf 936828446616682632) (lf 107214598537270) (lf 120953527566396) (lf 936828446616682632)) (node (lf 64324987297813) (lf 7822239236948668891180) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 6051162634893771505672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 990873289130475540) (lf 3326251) (lf 3326251))) (node (node (lf 84122774184073) (lf 6420241635954756255760) (lf 9003056057440805912656) (lf 84122774184073)) (node (lf 1614019) (lf 819754096549871668) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 74774038937608) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 9002956954059747770404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 107212048171024) (lf 1044932977064558640) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 810731503327019032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285802479628) (lf 74774039224328) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727597867109) (lf 1044912086343712780) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 107213927350316) (lf 891810590002561074) (lf 1155085)) (node (lf 95119232770189) (lf 837769597523804214) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 107758515421244) (lf 64327672045589) (lf 64327672045589)) (node (lf 3350935) (lf 990873288056373268) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 113262784872526) (lf 909834884116725828) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 954857685445673004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 6567707497755597504520) (lf 8389369941) (lf 8389369941)) (node (lf 3473719) (lf 90163980402724) (lf 3473719) (lf 3473719))) (node (node (lf 1269907) (lf 783705508321542160) (lf 1269907) (lf 1269907)) (node (lf 14430101703) (lf 981883682867068980) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 9002947931467330224136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473761) (lf 91266713255974) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 963859940656201752) (lf 990899676335603760) (lf 2617319431)) (node (lf 11342766217) (lf 927825094444171288) (lf 11342766217) (lf 11342766217)) (node (lf 7583965263) (lf 1098955282677751820) (lf 7583965263) (lf 7583965263)) (node (lf 8121147507) (lf 909804097791148044) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 107214061568046) (lf 9003001997752602951730) (lf 5301739535)) (node (lf 62125695688749) (lf 116559507619924) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832803989) (lf 107759387836479) (lf 14832803989) (lf 14832803989)) (node (lf 3178773) (lf 909808493555843092) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 10939662432) (lf 1098986069003436100) (lf 14295408787)) (node (lf 1384601) (lf 6715425586424339398702) (lf 1384601) (lf 1384601)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 3293509) (lf 8560090981101837107236) (lf 3293509) (lf 3293509))) (node (node (lf 14765211788) (lf 927820694518611984) (lf 14765211788) (lf 14765211788)) (node (lf 1712325) (lf 981886979791339578) (lf 1712325) (lf 1712325)) (node (lf 15772246187) (lf 7748299120674179547148) (lf 15772246187) (lf 15772246187)) (node (lf 3391851) (lf 7674737338654227218470) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9739988966106397196292) (lf 107214867333178) (lf 1044949469739221040) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 783720904437121068) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033483997203) (lf 882795693293994020) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255135803) (lf 738671706776043540) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 107214464221236) (lf 108858899480636) (lf 26939175854089)) (node (lf 133603213631667) (lf 6641611587432091074604) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761493) (lf 945870277333106768) (lf 1761493) (lf 1761493)) (node (lf 3195173) (lf 891794097328144404) (lf 3195173) (lf 3195173))) (node (node (lf 12282175639) (lf 7822104113566684741648) (lf 9002947967751213940810) (lf 12282175639)) (node (lf 12550750362) (lf 954858786567913518) (lf 12550750362) (lf 12550750362)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (node (lf 3490127) (lf 9002893903664964468772) (lf 3490127) (lf 3490127))) (node (node (lf 1269903) (lf 810740302104395800) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 963886874932985940) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 7674593209172499939340) (lf 7584210991) (lf 7584210991)) (node (lf 3342709) (lf 801734196187250730) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 891806189405831210) (lf 286725)) (node (lf 6509830161) (lf 92369178066968) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 116556554829908) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 7674611223571009454092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731907719) (lf 11275206691) (lf 1098993765584617520) (lf 9731907719)) (node (lf 102816082649227) (lf 954857690277511212) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 1044925280483532836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329366109) (lf 7748371182666264117268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44533509398541) (lf 98966986260532) (lf 111057922768956) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 783720901484331052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 990907373118521426) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 909808495837659156) (lf 3162407) (lf 3162407))) (node (node (lf 14429642887) (lf 684626316519211024) (lf 9003002010946742485066) (lf 14429642887)) (node (lf 11658900734477227950124) (lf 95665565466670) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7852630117) (lf 7748434226463977652232) (lf 7852630117) (lf 7852630117)) (node (lf 3162451) (lf 8117477209723059650596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 117660831105059) (lf 936842188229836842) (lf 1204363)) (node (lf 95119098552453) (lf 6715398552731947221016) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529797) (lf 738665112055087112) (lf 7315529797) (lf 7315529797)) (node (lf 7986896979) (lf 7231925394598193938444) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 819749701120606252) (lf 7453367409167124955186) (lf 5033517067)) (node (lf 59926403964941) (lf 95668786921518) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 120952655151152) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3162371) (lf 7748398204264028389396) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 107214866743354) (lf 7453376426261984362564) (lf 1543675923)) (node (lf 134702322573477) (lf 819749698234925100) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410617757850) (lf 7231754255613330292744) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 747687702123823140) (lf 3211569) (lf 3211569))) (node (node (lf 10268876937) (lf 7822194185559232315408) (lf 1098993765584830546) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 927840486801653812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 8117450172732132589576) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 9003056033251550101540) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 774702701744513048) (lf 111055640952880) (lf 10000343173)) (node (lf 100616656707719) (lf 819738701508034584) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 76972189679628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 7674728317161321299980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95117487743115) (lf 94568939749420) (lf 9002920932959310135346) (lf 95117487743115)) (node (lf 1433647) (lf 100066833334326) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 127550328922172) (lf 14832804051) (lf 14832804051)) (node (lf 3227913) (lf 7231925398996240449556) (lf 3227913) (lf 3227913))) (node (node (lf 46730922074131) (lf 116561319755860) (lf 936856481880997956) (lf 46730922074131)) (node (lf 100617327796375) (lf 963864885774172204) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 666607518889443336) (lf 778331) (lf 778331)) (node (lf 3440955) (lf 945846087204601892) (lf 3440955) (lf 3440955))) (node (node (lf 14698111123) (lf 8043591143241168617488) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 98964100481076) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257833) (lf 1044909887589253128) (lf 15638257833) (lf 15638257833)) (node (lf 3195235) (lf 882796790993616934) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 107212585173016) (lf 945864778902454320) (lf 11208302727)) (node (lf 128104447385737) (lf 963853889584152600) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 81370236289044) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 936825695555420172) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 819754092724666420) (lf 909834881834975292) (lf 9731956871)) (node (lf 11216124826914795126800) (lf 117659019477078) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 945864779774967878) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326229) (lf 1098959680723976212) (lf 3326229) (lf 3326229))) (node (node (lf 14295408773) (lf 10939727984) (lf 936857581392625734) (lf 14295408773)) (node (lf 67624059232307) (lf 7822239238048180518958) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 7674611221371986198536) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 909817289648865316) (lf 3293511) (lf 3293511))) (node (node (lf 778273) (lf 963849492611383312) (lf 778273) (lf 778273)) (node (lf 15637979273) (lf 102262903865402) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930661) (lf 6272631652368769122316) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309933) (lf 945847188461338662) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 1044928579018129450) (lf 155659)) (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 117655261151318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 801717702841729036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 92918464454789) (lf 11275272227) (lf 127550597431344) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 94569275195436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 891803992060379174) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020088513050675347548) (lf 9002749779680795328532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 82209907429036952849072140) (lf 954870335600754742) (lf 1044949469739221052) (lf 82209907429036952849072140)) (node (lf 64325524299827) (lf 7822230229749414133804) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033349713947) (lf 1044956066809110620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 936830093601931284) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 819747500822282256) (lf 8117513262709334491216) (lf 13745439023113)) (node (lf 516151) (lf 95665834098734) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 9002812823478508863496) (lf 7852564517) (lf 7852564517)) (node (lf 3293523) (lf 7748569349845961801764) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 107213659176976) (lf 1044928579286925354) (lf 1089541)) (node (lf 6641602578041397330052) (lf 783709906099617816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315529741) (lf 74773166522376) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 801717706734059532) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 954870334929666092) (lf 8560172053591711318066) (lf 13624254603)) (node (lf 33538393350157) (lf 954862088324022324) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327672045651) (lf 97860763222066) (lf 64327672045651) (lf 64327672045651)) (node (lf 3227907) (lf 801722100888240148) (lf 3227907) (lf 3227907))) (node (node (lf 5570453523) (lf 107214866972730) (lf 8560181070686570725444) (lf 5570453523)) (node (lf 16443154581) (lf 837764096744439852) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057755) (lf 7748263089678137262088) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227955) (lf 765702099828031524) (lf 3227955) (lf 3227955))) (node (node (lf 1269787) (lf 774698308798349328) (lf 1099005860212736104) (lf 1269787)) (node (lf 1630279) (lf 954862083492184116) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 891787500258377736) (lf 6912794663) (lf 6912794663)) (node (lf 3178845) (lf 765703203366191142) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074117765) (lf 878300893584719896) (lf 127550328635440) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 7822257240352062128152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114363102478534) (lf 891789698409218060) (lf 114363102478534) (lf 114363102478534)) (node (lf 112434676557187076642734132) (lf 882782500026875916) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11611021453) (lf 878301994572759086) (lf 936846586276347954) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 963872586113663034) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 909834881834975295) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 7748434233061047418900) (lf 3195149) (lf 3195149))) (node (node (lf 10182981044251920580612) (lf 117660831318102) (lf 945863681135755332) (lf 10182981044251920580612)) (node (lf 12282405017) (lf 981879284820557868) (lf 12282405017) (lf 12282405017)) (node (lf 12986944728738600452128) (lf 738665109706276872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309885) (lf 1098968476816900132) (lf 3309885) (lf 3309885))) (node (node (lf 10403094669) (lf 810727106085814288) (lf 10403094669) (lf 10403094669)) (node (lf 15637995717) (lf 954863184077553718) (lf 15637995717) (lf 15637995717)) (node (lf 7449976939) (lf 666609713886167052) (lf 7449976939) (lf 7449976939)) (node (lf 3342691) (lf 1044926379994873894) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 94569275613228) (lf 1098987168514752560) (lf 11208417415)) (node (lf 32438747504683) (lf 981868289972715544) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 936830092729516052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 206716307144808) (lf 8560280119092047478796) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 13892706443) (lf 927848737702264884) (lf 1044942872669356092) (lf 13892706443)) (node (lf 32439284424723) (lf 119858042732634) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426781003847) (lf 1098987168514957382) (lf 65426781003847) (lf 65426781003847)) (node (lf 3244315) (lf 7748515297854340235284) (lf 3244315) (lf 3244315))) (node (node (lf 1677910035) (lf 13087244400) (lf 9003002008747719229510) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 819750797746552878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 801715503818473480) (lf 1990887) (lf 1990887)) (node (lf 3293515) (lf 1098968476816998436) (lf 3293515) (lf 3293515))) (node (node (lf 188431) (lf 79172891050000) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 963883576398102606) (lf 1908873) (lf 1908873)) (node (lf 7584194605) (lf 7674584201973245181964) (lf 7584194605) (lf 7584194605)) (node (lf 3457393) (lf 882798990016774186) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7453367404769078444074) (lf 1106053)) (node (lf 1466531) (lf 7600833261072361553944) (lf 1466531) (lf 1466531)) (node (lf 5436432397) (lf 117656066654294) (lf 5436432397) (lf 5436432397)) (node (lf 13577312605488510795824) (lf 909804095509233676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11342651529) (lf 11275304995) (lf 891810587452342322) (lf 11342651529)) (node (lf 33538393350187) (lf 819750800967778350) (lf 33538393350187) (lf 33538393350187)) (node (lf 133604958691475) (lf 882798991828877354) (lf 133604958691475) (lf 133604958691475)) (node (lf 14020088509751603462204) (lf 747678909252026388) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 114908697059469) (lf 100066497790006) (lf 115455969345596) (lf 114908697059469)) (node (lf 33538661720085) (lf 810742498980167724) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 1099005860212703327) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244331) (lf 945837292856688660) (lf 3244331) (lf 3244331))) (node (node (lf 1261021641035644936) (lf 92368641327120) (lf 990906274479308880) (lf 1261021641035644936)) (node (lf 581699) (lf 819754094670823476) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 936823494652952584) (lf 15638241445) (lf 15638241445)) (node (lf 3424597) (lf 9002947946860493013028) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 954870333050617872) (lf 891810587452260400) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7315628045) (lf 945830694914506760) (lf 7315628045) (lf 7315628045)) (node (lf 66528306159701) (lf 909804095509331980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624369291) (lf 94568939520044) (lf 7674737345251296985138) (lf 13624369291)) (node (lf 59927477723173) (lf 98967321706548) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 990889780932476978) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293443) (lf 909808493555744788) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 113256140750883) (lf 7748542345840383574084) (lf 14161191059)) (node (lf 30239992635415) (lf 927836089292013612) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 9002641686692668473352) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 8560054952304818077732) (lf 3359031) (lf 3359031))) (node (node (lf 6107127819) (lf 783705506442493968) (lf 6107127819) (lf 6107127819)) (node (lf 12027736546106338197510) (lf 963869284357554228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127558852591782) (lf 9002920909869565952008) (lf 127558852591782) (lf 127558852591782)) (node (lf 3375457) (lf 891803990382477350) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 878304192119652376) (lf 909834881834975280) (lf 13221798021)) (node (lf 11342766245) (lf 837753101896597528) (lf 11342766245) (lf 11342766245)) (node (lf 113813011087502) (lf 990868890211549196) (lf 113813011087502) (lf 113813011087502)) (node (lf 1103514964915290292) (lf 7674755338759085572108) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1140973579) (lf 963877534318641198) (lf 9002956961756329164850) (lf 1140973579)) (node (lf 11745443982) (lf 102265856688186) (lf 11745443982) (lf 11745443982)) (node (lf 134704470319253) (lf 990899676537126980) (lf 134704470319253) (lf 134704470319253)) (node (lf 3440913) (lf 9002812830075578630164) (lf 3440913) (lf 3440913))) (node (node (lf 10182981059645284720644) (lf 119859854573658) (lf 9003002007648207601732) (lf 10182981059645284720644)) (node (lf 1482921) (lf 94566053969964) (lf 1482921) (lf 1482921)) (node (lf 843877) (lf 738665112927502344) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 7453286336677250744356) (lf 3178821) (lf 3178821))) (node (node (lf 10335977612) (lf 837748701971038224) (lf 10335977612) (lf 10335977612)) (node (lf 14027382921) (lf 100063880544310) (lf 14027382921) (lf 14027382921)) (node (lf 8255266891) (lf 7305577262904345001996) (lf 8255266891) (lf 8255266891)) (node (lf 3260777) (lf 7674728331454972461094) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1122313) (lf 98967321337908) (lf 1098989367538040880) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 83570937692184) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618231379) (lf 81371108990996) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 1098955282677858316) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 98962489499700) (lf 945864778902454332) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 11275272304) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134471) (lf 1044946171204460618) (lf 14430134471) (lf 14430134471)) (node (lf 3490079) (lf 9002893894868871446548) (lf 3490079) (lf 3490079))) (node (node (lf 5838921751) (lf 6641512492847125954576) (lf 8117504252211544850506) (lf 5838921751)) (node (lf 102816283967642) (lf 837765196256067630) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990851) (lf 990866690986606600) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 8117450188125295378468) (lf 3359055) (lf 3359055))) (node (node (lf 778255) (lf 79173159682064) (lf 778255) (lf 778255)) (node (lf 7181295691) (lf 113258019946574) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 9002749775282748817420) (lf 7584211051) (lf 7584211051)) (node (lf 3178869) (lf 1044928579018031146) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8560172049193664806954) (lf 1138823)) (node (lf 10773348923200854310916) (lf 774702706307989528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315628107) (lf 8322416736) (lf 7315628107) (lf 7315628107)) (node (lf 7986913395) (lf 1044912086343614476) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885787659) (lf 810742494416699427) (lf 1044932977064640562) (lf 2885787659)) (node (lf 24741897609229) (lf 981880387553411118) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 107756703440944) (lf 133605361344659) (lf 133605361344659)) (node (lf 974959) (lf 7231889370199221420052) (lf 974959) (lf 974959))) (node (node (lf 114358941237388) (lf 927848738104918074) (lf 1098999263142838332) (lf 114358941237388)) (node (lf 12148170917) (lf 7896026213243641315372) (lf 12148170917) (lf 12148170917)) (node (lf 120960977617098) (lf 6272523563778688778248) (lf 120960977617098) (lf 120960977617098)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023))) (node (node (lf 10268893333) (lf 6641602564839673528336) (lf 1098992666073202768) (lf 10268893333)) (node (lf 1630403) (lf 837768493180338228) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1098953083654209544) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 8560280132286187012132) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483200005) (lf 107212048302096) (lf 97863783039024) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 810731503863889944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285802430476) (lf 1098953083654496264) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727597867093) (lf 76973062193164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957195) (lf 94566053412899) (lf 9002902918560800620594) (lf 1140957195)) (node (lf 11611226276) (lf 927841590071377974) (lf 11611226276) (lf 11611226276)) (node (lf 64327135043605) (lf 111057050353724) (lf 64327135043605) (lf 64327135043605)) (node (lf 3482023) (lf 1044916484390125588) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 113262784905294) (lf 9002920942854914785348) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 954857686519414828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12839492374438441861204) (lf 666607515668217864) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3506487) (lf 882795691481890852) (lf 3506487) (lf 3506487))) (node (node (lf 1269899) (lf 6715425569931664982032) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 981883683135504436) (lf 15503843527) (lf 15503843527)) (node (lf 1621357445551800420) (lf 8117513223126915891208) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490145) (lf 1098969576328527910) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 963877532842246168) (lf 1044942872669356080) (lf 4764803079)) (node (lf 15637749927) (lf 954846690329395224) (lf 15637749927) (lf 15637749927)) (node (lf 5436465169) (lf 738671709124853780) (lf 5436465169) (lf 5436465169)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723147) (lf 107214061633582) (lf 1044932977333436466) (lf 5301723147)) (node (lf 62125695688721) (lf 116559507750996) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416773) (lf 107759388057668) (lf 16443416773) (lf 16443416773)) (node (lf 3195157) (lf 936830091722719252) (lf 3195157) (lf 3195157))) (node (node (lf 10268876933) (lf 13087146080) (lf 8560199086184591867974) (lf 10268876933)) (node (lf 100067639099544) (lf 7822230230848925761582) (lf 100067639099544) (lf 100067639099544)) (node (lf 942187) (lf 747672312182259720) (lf 942187) (lf 942187)) (node (lf 3342661) (lf 801730900873592868) (lf 3342661) (lf 3342661))) (node (node (lf 14765162636) (lf 927820695592353808) (lf 14765162636) (lf 14765162636)) (node (lf 15638077637) (lf 981886981401952314) (lf 15638077637) (lf 15638077637)) (node (lf 15772237994) (lf 8117234002149041668108) (lf 15772237994) (lf 15772237994)) (node (lf 3178861) (lf 891803992932794406) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9739988966106397196292) (lf 113262785265742) (lf 114356457701424) (lf 9739988966106397196292)) (node (lf 96218878664843) (lf 810742502201393196) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227623530515) (lf 891802892548751396) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727732084845) (lf 7231862348601457147924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44531361898505) (lf 98964099989539) (lf 1098987168514752572) (lf 44531361898505)) (node (lf 6863008549520194945170) (lf 6715398563727063498796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150809) (lf 990906273606893648) (lf 14430150809) (lf 14430150809)) (node (lf 3227941) (lf 9002902902068126203924) (lf 3227941) (lf 3227941))) (node (node (lf 14429659287) (lf 8043465042451602014224) (lf 8560235117180634153034) (lf 14429659287)) (node (lf 33539064504365) (lf 963865985822670894) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 801715504489578504) (lf 7315726437) (lf 7315726437)) (node (lf 3539279) (lf 7674737337554715590692) (lf 3539279) (lf 3539279))) (node (node (lf 1237135) (lf 837761899868667928) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 981901273442500692) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 747674511205515276) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 7231925411090868355114) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fa944d1b3052e382a700ce011c220a9471051d1855e4742943c5830b814a0e106809f04f5396672c92831c96106c73852839cb24a0c20c8e4ea50b160c1d35283883e396672e8e5908623912940c421083a455293fc20d014e09ea3aec7b50eb949f62ce8057046949ee2cd8652a4f304b401f831d096e47d48f881528dcb1ed43725277809e08ba11bc04f046d36fe26d86548e3f1d7c373c7530dcd1c5e02b82328db336fc6e284b31b4d1b062da86c082eb11b410385450bfa0e4406d83610f6e1ef440b87f10de21c7c36c87ef24ea0b3c08781110c2e186413685a700ba027c01885d504f61c6c38b87b50ffe1adc3858015048205d40fc81af06f949d62fe839105be036c16647ed901e20443f6527381d2047a938c5fd24df17b430b45538a8a11b42a9476181921d84035802ca4cf08441989266a43b161c01a921ca4db1cb436e526b814e09e2396c8090e5949a6108832b24cf014c11a526581d60472931d2630b1e162c8ae52639ef6161c7be5261a4c2451c2c6919ea4c3161c2c49148867b0e3c19e525f8d8a1d6292ec5970465496e1cf806d01ea0f2292cc3410d81495e2cb9255857a494e0278232a4a302bc204524f838606fc204524d830200b4925c1bd0401492640b871ea48f03a40904233842208ca128c21304a14916057840a8d83084c3605243a0fe106c8385241a482451c91e9134a483490420e841b1ccd49068bd84351cad36c66d18dbb083636c291fc39f024201b407583c8a47b108c20d8e46a47703d42295239815e103291bc4930a4548d691a91470866399a91ac431086e391a919ce63232e10d48a147bf8f821efa918c04d026600b2917c67d03720dba916c62f02820c0a915c0e9023548a618a84bf02560552913c585044148962d780610771488e10f92218102487e37e86c590161b1290ec20924370c6415b8222a4330634041521784121bec3ab87d104420e9c32185c0a42b1aa43ab52138ac21f7c40487c4a4231a1c25e864ca413082401d82b90445481e0e782008fc71ffc3f15205863247fe344864c8d6b1ad43fc864ca3fb12dc0968154a3eb163c18e8222a3e705548f8c7010dc71fa437151ef833219b48f2c6ed0f82201a8e7c38f02e2198c19f866d236f1cdc40b88009f77165c11846b187421ac23eac5b304be0d1403782528d63177405c840a8d5b183c2bf82b10d120b9c39387290d5a1ac43f087d50bea1dbe2ad85be8e23001c0028710826704cc098820081ff08441958257045d002607f80fd00121dbc1ee907e9e6b1cb440487f68e0f4824383476f806e4182004c0fd01b603fc06e80f901aa47d4004920723e51d8e1528f348ec3073c06482010262084c01681cf236d1c2610b8329239d002601980090e1247fc1ee8eb88e1300dc01987091d651c4631282f08e13084401b802f24220a4c15e8fef240a1c5435687090ec648348fe8fb520aa073c064839f00e60804098802c801300cc8f280091d7e0f7c75c40098012479235ec6bd0e2100262ce839d042200dc0178761075a1dbc0048fbb20fa3ee412d816904693eee1ce83df1f76073c064815d040201bc01640098012001c00085af047e0edc8f6c70f0ecf1ed43b3476fa3e21dba8f2c037006647949088eb2a3cb00dc003800105260af482f91ed1fde479490287150d5a1c2411f85af23dd484601b802f01a60754057920fa406415a8fac0ff23ea00d40188def006a00c401b83dd1bd91dae404876a8ec316748ee839d02d20eb2354c6a90ec1483600380010b4e08fa8fcc007000a0c3c8fc520b8ec2482640487d08eeb1fc43ba51e9873a47a2903c03507ba3d12389c8090e251db68fb876ca40b001c00185d504f1480e20f905c82ff05fc10052018baa174c80b51f581fa00c401991f51b9e47fe2ce839d005e13841d6478d8d6a1e328fec009000247ee2d283b68fa71ab43e951e5806e47941088033005e001c002800320c2417c7598fb50baa096c13c82350e2e0c2419883250d62418c81a872f23f30d8c31282f28e631ad439851f78d5a1d8a8fac0370062384a8f9c037006a3cfa8f8c3df079e41928f7d05907aa41523b7c76f20bd47b6821904907be413a8f5c80b0e1147a62cc84e907591dbe83583cb20f91ae635c876ea3cf1c244058714a3cb165c2ce905ea3c7202438351e18e5e477e3ff8716a3bb084411b51db8b4e1702089c11323b31ef40c1c7f10db106060c18187005905ee0c28181005905e60bd81790059475e2f980c108791b06039825283eb07d40f5867706e21a543a1881710191afe2fe84670a8e036c10385530f6e1ef436086bf0f4a1b643f78517021e108c30b408f864204d41814085810a023c016465b84fe0b5a32ac65b0ace19528ead1d31c020ae47fc51d3855a0aac14a8e0a9e5f37a47a682a71e5d474615982992021473e09a862d060547360fd81dca39706fc0e1840ca3930e7c1d08456a38f10d487351c583fa077210fc209043d0bf6109856f05fa09528e1ce251bd60c4c72051c183820dea8dfcf3d062640ca8ded1bd0c22183482751bda0a2184c89051bba37640fc30990dea3771844306903ca37301ac8dbc06f040146d612b82c49b9701441d64d1d9a3a46d401880351b9546d668e8d390076346a68ec033007200fc68e51b385760ac41528e00a3630a9415882b71e5d) (ReplayFast.packedGroup 6 0xb7c0ba415f82be056401653238aaa4bac0cc5321a4f2154a36bc6eb0dad4c7e382875ea63b19f41fa8516a637038c2235319819a031c016531784fa0b5a98ac0eb02414c4e0dc8516a623019c128530f8a7617cc986d2790a9d4c2e2d98250a613070c29253078bf61112982c6750a2d4c0e1ed812083eb19dc34a81f5101a49241665301877a114297fc0e905ad4b460248234a5871efc39152c1884e384a95ac04924791fce3df87f28dab1ddc36a42cf8c0a0b3a94ec6e70ded4a263c6875aa50b19d428a5281a5f649e634a926b8ff21ee238ec71d0ded48f62cb8234a46b1f243db4bbd83862ef2919c06300ca0802914c6b70de9044e23681130aa51fd60fc87cc8db7043c30b86db0fe9489e00f80988c9716343255223809208ba90bc4b31d6548463f78616a40b05043178304a3f7096495a4761809a1d828fac58d242d1afe29686be90431984961481f806a488a40ec21325a1206e15792889033161c90848178b1e481240ad235246520462a392c0901f108c940480b806e4a121d6c3a10759202615b929c900b082493c47ff8bb249aa3f8c39723f51f0601f91f48f6b082491347ad882a48f23aac0412451086e104821a859b0e441664277841a09da13dc20d04f509e6106827888070e6420143b3872e0eca1dcc39707710cfe1c7833e8483082c120423f841608fa11ec20b04790b3e1c882ce86770e3c19d436d871a0db2110c20904410876104821c84eb083413a42238412088a179c20f05e512261cd8488876b0e5c1da43b7872e0eda1ddc397077512161cd8484891b0e6c24644878736121a28bc5470a2d11162a584448a27151c28946f18eaa1bc23a0c7550e811b6e3aa86da83f31f040fc477d8f821df23a9c7c10f591bb63e086ec802b1d4c00a47518ea61d42395c7530e551c163a987048d9b1d4c36647358ea61cd235bc7b50d6d1e163da87848da71ed4369478f8f6a1e3a3f7c7f10fdd1dee3f8877a8e431fc43904797900a1e5a3cec8050f39176e40885da8ff3204440747a790221e9a3cac8110f291dce40887728e8b20443a247c9902e1f2235dc8170d751e9640b87a48f33205c3cc4777902e1dda3a1c8170e851cde40b87368fd31fa43fc474d8fd21d320ddc7ff03751ec63ff87b08f071ffc3c1474b8ffe1d2a394c7ff0e511b463ff86d08e4f202c39346f990121be2353c8090d4d1e1e40487868d4b207435247dd90421a923e7c8190d491f3640f86a48f97206c35247c9902a1a922edc7dd0bb515863e585608f8f1f242b047c58f8e158237cc7c50ac11bde3e785608deb1f342b041f98dee07e2379c6f503f11bc637c81f88ddf1bcc0fc46bb8de207e20ddc6ef0375005635d80148d6f1adc00a46b38d660052357c6af00291aae35580148d4f1a9c00a521b8412161c90d52fd80aa139c97b4373871a0dca1b7c38d06dd0dc61c683708a2b151c28a44f18a9213c227ac54909e913ce2a484f2888f152c223448b8736122a97dc5450aa115362a2854c8a9f15142a752cb84b24b2a964c25b25914aa612c92a8a53f084c94f4dcb873a372a953c39d254d4ab610a92aca54b0e8c95252598b6a496211bc211046d49de10892768aa7081c2a9527f8bb249fa927c3a1249d49461d09250a4730e8491c52098b164822917c38d245d3eee1088fbaa48b0e849225225872e489207fc05301fd08d61088234845f08441174231842208c2144c21505110a3610a828c8517085414552f98742372a97bc39d0759103e1d0840e88130e84204408f842e023a250c3a30941094e1098252849f084c127425584260952147c215051d0bfe10b82fe8607085c18144a9874612a2251c3a309450936109824ca59f03b432d4307842e0c1a180c21706010c1610b83048523085414843c9873e0f22205c3a1081510361d0840c894f0e8c25351cb8742472a955c39f259d4a3e10a928e8af315e495552678b36499a93ec21124f948b610b922c8fab084c3ea51e980aa47a297ac5930ca54bce7a784bf1e7d4bc609582f124da0552977c12100d60942976c19525d71eec375c8050dd54ba602083a6a5cf0554972c71f074d4b8e2c985cb25c315bc32952df8e7e1e863e087a08e77201439d52dd8382075a96dc24d049e005c2b182348c97192c96cc3a725af1d743fd52d582564ada969c6e50ff54b4603592cd04a14b3e03985b507914b3607880ed00590e9e1ca83a6894b0e8c25252cb8422012494f856304654b2610885b324ba005c12952c7896e452a962c4bf096e4532961c549258211dc3d287a7102e20443db879b0aa2078c27852c1837219f423b85148aab15142aa52bf8f76200e4028802a57b033c0ef52bb8b66172a72fc41b086a397a38bc59d0e2d4ae63968756a3473c7c8ab84b523454ade1ca804102a61c7c1d344a58c5e129295ac21100ce4aa401680e5037e0802959c1bf0192075a958cee7223212d487952afa0c63b0c25a9086894b050425252ad874217742bd52ab8ae2009412952a98092019c04c471d8ea61c72953c05707594a9609b84a6a54700740128098a543008404c529f80ce094a178c20f05e14a7615882bb1bd14a6e1d1813709494a661d184a4a52f169402f85c1252b020c949c7d90d971ed4365529183820772947c5dd01720a3a946c6410d254a2e067811e9c0338049448e030536)) (q (ReplayFast.packedGroup 6 0x4ebe330817309e54d7e10380dd26be15529d6c66102e608140ca86e90dd61bb43cc87bb100e13cc2aa866d075e11642dc83f0a757073429153a981ca039c01653a58a5e153a9d1c52d07ea116c8bb4bbd840e118c5de539d8cce05dc19f457981d215e416b537d82e6198427849018bd62bd23a2c73b0e8d15e69be80cf06b224041ab8af301d24df405682d906ae4e749d1834b120208e4562939b0e721d149d281c1019615e29d3c06f26f14e96546826d051e2b442b686770706094c1b881af23714e8e480835715e94e764808357140d4e1e38286f697b30bac319833292030d2c1ac890101d24df405682d906ae283450480cb019e27e429d85eb0af207040e989ff07064472561c591074d24069be80cf158624045ec820501d24df405682d906ae032c1a58579273a070c0e081d3248e2f7c14784590aca4954548853b261e422c1548fa0958724045ec85eb0be62d5a55fc7bb0f7a200c3f7866d0d3e1852480cbd9040a03a49be80ad05b208e41ab80cb019e0d2c360939d248e11642aa87bb0f6e1cec3d2939b0af206bc0e181c1251e115c5618abd157e14bc98e45798af246e4100825312024e1a9cfc55527361d063a087c2a73b15e410a8067253e00b42b681bd051e24041004bd981d20b6411c834b17b12fee17b837a97b30d5c07482d9273e491c03b86c126e62f649ce845b08ce2fe25eccbd918422fec9d0c17108ba4c8a9cfc357273d4e7610285550f761cec9ce539f88b208142aa87bb0e762bec9ced39b159548c6056821524614e6e0b893998cc60cfa9cbd39705720acc7a553979c3e0ab46f94901842a0a1c480837aa72b19849c688070f7e1e842aa81e309e14e4e0c484faa72319d4986538f840a06629c6c6610cd54e2e0b88173163d4e260b89322a70f15b41475385837a075a9c1ce59101e44e421a9184827704fc09d8200a70317bc2f58b5aa6ff0acc7d0537da4560fac9395323840a4c8a9bdc6750a661a4a9bcc1c104014dde0e0837ca67f0bf499f53758bda19d42978694a6e703d422a534382ee4d0a9b8c67d26254dbe9b789ef08ce27ca9b7c46908d630729b6c62d0cad4bae3e492eaa3b34764087536b82ee199c0fc873f8e7e0cf29b4c0f104920b6299ad335021d4d969b281c705fd4d9e02e8240a6cb48b4291536387a6115a9b0c2df0c2d4d7e222935d8ef61ef2917c2ed245d4d6e29c820526a54d668298e410206367a9abc13505fd4d561708a90a6a74bec9a8d26b0d251f763a087dc83eb09bc0fa534f85b20914124835ea69b4b3416c534987460e84290534781ea0b629a1c66706791dfe378877ea65b05dc33387f4a643071c100528b8a4a07f42294bdf8cee19d45ef52118bda0b84236855326421ef434d9210978f01742d3922897871f4c3e24b638dca1c6a58bc0f505ad2ae604a8120947f077c8e281dd023a011c04381be920b011c919802c920748cc04c42efa4d64bea07dc1fd024102365e1808d08ce2f1a046d32d01f60bbc0468bc7162e0b7455c8b6301d24d0c9234901827200b2046c0fb019e0bbc94581fd03ae241448080e701ca048c0468a3f028a4714294807717860814481854ea487490c82c53458aca15cc32b532b8f3a1eea36ac6d508894c7e0e0826d06f92f2e3d387b8977b03740874ba9a63e0e9a5cdc0dd0db5273683f82b71e8903ee4e68bc717962f0c99582ef265a0b7c55c8b6306a20d745cd8a3f071e05c407d80bd0a7617ac2a987b70f721ef43bb877303061fbc5d440fb85be2d8c5e5854505de2ef42a987bb0f6e1ee43de86eb0eee1dcc0c187ef01f617ac5d4c43f087a0e941f9923b175217ec06e84470c2a04341d785b900ee0fc207dc0fb02061aec0c981af028a075a996cbc717960bbc2f5907e976f014c11a41598f321edc2aa408d811a00b40de815903ad0bbe5e1934717860bbc9a28bcb0a762f1c48289010a9e1eec39d9349162e0b7455c8b6306a203a416c8b9b265a0974122866702362edc062934b819649329a4cbc305de033c5e5853b0a9e1eec3758ab906ba0d4451f8b9b02e24d2408d81fd03ae05140ca534980ee06629a2cbc3268a4d1e1028a3f06ba2ae29a2cbc7268a2f0a0dfc1bd037e00b29a2c2ef179614ec2f5854f0f7a1fbc30b85fb08e22ea29a1c25d05b14d060e181dca67f0d1c181533583061bca3bcc7a70ef14bae3f58616a4e306f40ae81da97471554481d2eb033523fe2fe80db0f6e1ef492481830fde49d499a810e85df2f0c2a29271139a4cac4828901120623fc5e382e105be2ae458b8b6306a20d745e59317259e2e6c51f8ba3071e05c433b84730a7617ac07a855326420b643dd87b70f721ef411c82450e761fe43f7833f06761a3c34f86670cca0d941778615176e1aec2c085c1249a036406b87d1005e1a9a99ec41d20c14cee1fa93398c0a111299bc60505994cd61538616a65f014c8ee5271939a4cac9388bc7178611cc9978bcaa6671704998c7d30df94cbe07a82d90a7617ac2a987bb0f7a1cec3f786170d3e2ae4996c23904860d745cd8a3f02e20cfa995c207178549c65b18bc7139a2f0c5e59271017a4ca62f59326a4e32f2c5de85530f7a4ca43f79271162d2ef6294852f177a0772994c7b7249249d413682c2a64f036c2fe86da8dab1b54087532583061ef42a7531784fa0df40fe931682eb) (q (ReplayFast.packedGroup 6 0x4b6e10892daa79300d4a5152b5899a4f22405c39510151ffe10687fe8f8308243e0426784ce4ad29dfc4d7277d555e2d285a71fb955563078a8eaa4f12dca9355538a321032a4dc3990142526c3535551808e06a40b5554f8b0655360218220891f1504247554b8cc60cf2aa4c27d29694d7605680a905ad111e2a7935d088d123e24795478386148aaa2c06d0401550e0738200aa8312e425f8f1aaa7f04aca8d553d8b4e08faa9dd53b06220c74868553b9e220c4c7665539aa720c4c1888efeaa733b2418e90beaa6f54dc870831d1da554de18983111e45217e075820090bb217442f857aaa6b54d4218841b220554d6876841f21cd54ce16f80db08da47642a9553181ba11942fd8446aa5f18b4328552d816e146c206552b815a0a3aa94c20708c64e92a93c03f063a5332a92c3970d521be41fb948caa4718941784159840a05649be552186460c0aa8fc62d28f954763168652aa3700fc8f98220aa33166c1968230aa2f4e343cc8800aa2b166c19682570469544e22e8ad8aa23166c1968656aa1f5234a86c7670e05540e18d9502aa1716646e555098682023aa83c04127c554162c2944926620882a81c68b2999540612b927ca7834f0411054ff84ba4a7aa7ec23f29f7478c36154f9841a0a5c16487fea9ef02b414654f58d9a1da2a24c585289153ce02884df25ed53c65e185be8227081c08953ff841a15fc9ff54ef825e18a437b54ed81f211caa75c643181553a61649476a9cf0d0412654e580ba207aa71c03b0b0a0aac10f52a78b3a4a9aa70c12f05e5537e22194cea9bb169c02e823e8eff0e6c259880a89071a9c24186f889031dfc22243b189020ec435354db86564cbaa6cc1350609535e3f98616a9ab1424a3454d38c5a04d41948304a8f71644a3d54d190061f2aa67c0610b5e0edaa66c62325a647f2a65c20525f6532695f866ca98f05cca62c20529874bb497d46b58d6a1d6a52dc62d0609053e09692e5029d03862338a5a81bf037c07086a6a983166c11b54bf80aa13840b552d3a5a6193299bc0e3266d50be029942ea97b11b42a986198fe618625cdc75f0d9a2e6ca1154bb859208faa5cc137094552de18e82208fcb16fc3f2808097371d643e9875f0d9a1d5c35485a528a6523402f85bf010217ec1708203173552d60e6837c8e2316343fb87fb0e5a1d7438883a6a96714ec33594b1a57e4bea2a8c5450a7218fc2a894afa57e19aa936d26d05e550ee09d943a85fb0d0417e8302a95b018411f54ab8b6652126a6cd4d06260c5469c4d4d9a7a0c746a654a982aa122c3c386dc8f1f1e3c39954a7a7f21212a52c31b23f9528e2c2821ea9430a342b68250a93f177420654518afe5144a4ed331043d526e03c80c2a933069410054978c1e3adaa4ac1c30a85524e2a194918386149aa47c5e10b7d52362d2805f076d511e2d29446a9170c6ca44d1ff0ff6521e37291fca90b0d0412954838b4e4d9aa40c5a50b8151fe8f586aaa8fb0d04181547b8086088aa35c12f06160bcca358222a8f30ca49b65477847e0b9c394870aa8eb1464952467f8cfe51ce3e49471900219b2a37c02701a551b62c7862504420bc4a35c72d0df551a6097862909154fde9fb87cca8cf003c17947e585be08fa39ac7e90fc91bde17987350ded51963968748a8c715942b98650a8c304ac020815324da0bc235ec6bd0ebd517e3ad83a6a8bb1a9c36e545ba3c608faa2cc01f01a547fe25b862323fd515e16482e4a8ab0ae410f54538b4a017c2df808108ca0edaa23c05f288d51462d2944f8c1a16faa26c5a52891512e04092930b7d512630985bea88f110c1db53d986c64f62a22c7d10b7d510e2d285bea883110c4ef543f8c564a62a1ec0431752087a92fc037074e497c04054178086505aa1dc4cb253150e63b386f4a86f1ad43b254358bb21c7493f54338a024a62a18c031284150be2cd833123b94fbe14593ef051150b63659422a8571dec3cf542982e64e34a13d1e50329509628c84a0a5ab12fc96a542380be020aa10c1030101507e2b98652a83b18ac09b84d72531506e00b802102d550662f186f8a82f2ea4110541586020bfc2b7941380420952a08c0ad0521503e15f80d2a81b15b42cf924508820edaa05c4410fe11b5601b8427086a106c2d2805f0df61c0c37e86a90d961f4c3f88083010216fc10180dd0c1e181c36a54098bba02e414854078c1e16faa02c03506261ed2a01cbc30b81500699885bea7ff175437c53fd84ae49a29fdc48927f31e343b253338b0a4ccc3da46bf837219f435f521fa43e087a9fbc54b01c607e29fad1f70d554fce35b8702a7e316d40398254a7df15b400f8254a7db165497e53eb88921ac29f4c5a507654f9e28c9238a7cb169437c53e3897e0e9a9efc59927bd4f863158650a7bf13946e553dd828218bc18353db8fc617d29ecc003000a09ec8f082f2a7af18b4180528386c6175494153d58c564f4e2c98656a7a302b414453cf8b4a4f3602f83b8a79700fc0a991f104414f2627b929aa78f18a40978488a78b04dc0b553c38b32137c02553c18fd21c02025c04b25ed4b7e3338177273a4b7c27953bf8c564a929dec0492777166c11a53b980ce09329b0c5fd26c14ede1c686770f914ed610a821305a94ece33b86948cb700b4966865a8d7f0b7c35f533981c64ce29d8c78d0ac1) (ReplayFast.packedGroup 6 0x2a4100567b85da4d0a1e4c3f10a020f22b3cc0b5040159de1029652aceb14ec97d559581d60254aca56538c82594ab39c1710cc6081432095c902164792b38c207037559be0b986612c8959b631f9662acd70a6c79851d1a3a23802b23c5412c8d59a61a0953aab8b05c433195c4accf198cb0e54c98aaa1984a645665905e0b844464f559eaa2bdab28c54b263a19f4b28566382e2198ca135465a8ca0e22aedd2530466012409146efabb61bbab30c1ff0241597e9e4950d279d59761e984faacb7083ca7754c3840a052c29c94c2acb308142a8565785ea0deab2ad2bf0cdd594eb1992faaca31e9c3e7564f806a48849e4564d877a4e4ab25c501143d0be617c837aac9318fc33556478926551ab22c14b0c86509a462c217074618bc2bd48499092212c2bd48bb918223142bd48b7916e22ec2bd530387a64c0ab21c17302b24e3425b95a2ac8319f40dc85149d0739fc741841b1d19589e330866cab9f589cae7563f8386129ab1ec0f70401587632185372c3958ee29d854cac73024c09156378c86190457156358c821534b19c7bb0f72200c3fc866b0d324a32b18c0b1051958be1028537097e4bb23bcd31d0ef24ceab13c2ad2c4d58b6102817125d958ae31f8641146d58a6323808cac4f409c14a8f94ac4b190431f8aaeac4713f4955523fa47e0fc2177c64105dd582e320960aac430c549a1561f825a546ab0ed4af0a99586e29d820526a61a64a5952efa6224bba177c53b040a0bba5a2c4fd1689586627e923ea3a716742cd915c8533474c14c56179786510ab0ac6990d1d509ea13866a8d2f0e142f986410a761a5ab09d38916114c96992810ca5db4bb42a7561183120d22177c2ef0d2d57ce04995f2ac1f27e416e89faac0f05dc278553982e2568a4d2c46d08c226929aac205040626527aacf5526a954dea9b95392c0e3e9aa9dd53b1f2e3a1418a8f58ac1b017c9e78d59a9ea02026a6cd4d1ab1582e34896098d3219aab03c315063a3d72580d60705c20b7c5805607936e0b744d555b5ab6a52b2a68c67529a158160b89389271e184c37688072b211f761c786670fba4e72b01c53925f545d61fa9174ac0311841029584abff05c4aa546ab8d8a1aaa9cfc205273d54e6a9b8e8a9beb54e46fa55fd8b4a4ccaafdd5eb288557e602f95f7ab36510aafac13303155616ac28554abe703acaca51e7859252b48f387feabe316bc1dd55ef806a4f2402f9220abdb1b2c04051e58332479433555eb8fa257a68f194acabcf087c172c6ff0e520b92af2c09f0ab609e2af1c2c91fc9516ea2d86faabc34f6c37f54ad8b5e52b2aefc4611519353610c8d4d1a920c446c7419b807e087a0cbc19b03c6065aaeec2a9055a0aac71f55db8e76552aad8c98b2b622a3a92dd2ab24b60b4a7aac99905c22bda740c9971327264c23089949bcf2b6c22d8af08533379c14c4df59f063a0418a8f54954702bc069498b95460b8416e898a9bdb37b47bd84291be957667ca82b31bdd575e1319222abab3e1c7c58f7b08323e82ae9c07304a156ce03795b285333ce414c8df4ab4b03b4ad255d18b4e5374383c7070b7d379e159829b1bcd35666a68d5893bf277c22d89ecab9f3e5414d8f32ab9b1904a578554ab9719049c654eb8c8253aa0ddc6630aa1052632080dd0a96080c335880710021bb43be81f9276e1f240ca8199088a04a40528675029201e40dd86ae9547265c16d8aa2ab93081433181710aaa1eecae2c6eb0e76200cae255c7a33a183c8cf55c5aa96065418a866aab83183c8a355bfab8256faa7ed4fd0101570e77995411e45570630986111e4156fe787860f1e19484e90985f4ab7b190433547f58cc605c43fa55bb80ce01941a455b9840a1552adbc6750f9156d63878767244956ce1a28252ab63262416f8a7cab5f56c430895aeab633e943098f949aa7106c6a955af8c1e3e4aad6c05f24bd56ae1ee8120ab53042c92f4d5180663542ad3c5eb1631569605682d2ab474bb42aa5355a6aa26baad0c5a70b7d567e09a8302ab3b07fc08d559ba5260202accc2df1609565e57e82df133d56562388120ab272c3c5a1864116812c460ac8b10ab23198c3364f879f0e3ddc20f8f709f0f106c2188f86ab1f118c59a558d87d23da2ac5d2bf0aa9562654785eb1525561e3319472ab0b1ef43f78614ab0738dc20d8e329bdb109c2178decaaef55dc8785581815a034aabfd45d02a955f6323864316b555ee0fe811aaaf345748c6841d1ced55de71f841d220d55d601b805d29ba55cea7d8080aae30464ab7c04501a555b654785f315f14c8e0b99322aad7189409582f2aad355a415882af1be955a66f582b31ed9559e18f837aaacb014c195822eaac704aca915561900219aa3f2c05d0eae1d7c3ac91e30d9a1f4c3f2555f85be16faaaec5670ac60d04a428021060d402e80582b1052e409a805d1110536402a3b0c2130ec147d61ca91f4a9df0e6ca7754cd896e5332a35c62928d550d61cc94348cb74ed432d536b8a924daa5d1c20517454d3e078934ea64f0b7c99348ff85c223faa81c4b12a05513e2bf944ea3ff0c6c8ff546d862651b2a45c5872915501e2bf94068dab162436a53918a5e4e429afc46326bd4cfe037933eaa67081ca99545580765152aadc58325d1556601c94a4a5070a94941533b81c64cea98ec1b92639)))) (q (q (ReplayFast.packedGroup 6 0x33dabb2c5470a8a2ffabb1c4d325495d862699474a51312cc1d392892ead5d766888c5b19f24f9c68557578a8e15243118484ae9f075463491ff19795d3631185470a92123409681d518d15d2e057802c98f331e4ba58ce098f30f8c1f28c3f1a2e5d3463c974f1a1a0f34bab8cef0ed21d94bae805f0d9a1e34bac84ab25ee014462e975f820a5d02baec57d0b3a322cb9f8d18ae9f5d3c2b28d19085e10ac20a8c5d1a264f9c67d574fae9e3174028970ca7d3152c2a493e8aeb74a24bacc5470a9204b424357578a920f941e68c3f279e33babaac6a9279d5d4e02f83b4ae9b5d3cba68c5caea31c149e4574f885e3462ba6c1d51a2610ac68c478388de1e0c37f574b884e3462ba4c713014609ec0d886a6ae8f18a417857458042091c17f57438b22087aba0c03101015cf637d973cae7f1da435487052e7b1f449e485ef28855cee02b859d23b94cae2aa932b09e55ce634485870be95cde968856326211c76106871c8ddf04a4093812b0ddd5cd6a0484528d0711b42a2872324921c843df87eb0d4a154c3418616a93f02e4a4f546f803651bab99d1b904a95cc6b98831d06263b1ab98ce7f062a3d4ab97d72f129225c43218908ae5f58a44a3864111e15cb678e8ef508323c1ab14c63f2c515c9e358972708155cae2578f749f3312cc7cc5729a416510ab93c0ed05ad0b9615582e529c55c9691c85dd06f95c8e0ae816725995c860ad816525994d4629c86470cee4d442a642cf81c60b3ab8fc5fb08ca185ab5fd6bf02a95c76029822eae370ef49b95719840e11b42aa449f893e149ab8bc58d0eaa18949694ae1ac6e2b82b8ad3b5005a4b3403382d895c30234570864715f514ce3238533223d088601f822123e347c40a65713a0b241ec25d8eb8ae1317f43e45707a34a456ab7fd71320ba423425f8ebcad3b07f406781d72d3a05949d453f387b2115299cd1bd2091055e99b93390efa1c8a0a8c157000a054210dd3f3043557de02f860f0afe57da0f5c1eb08892fee05c940917f600b2b7bc4bf1751549e2c79526a3ff161c8ff533f8072522a410c139267d0a7e295882085330a6414f567f8b225bfaae9c3272cfd4c6e302931aaa4b00d43da54558b165152a4dc5b52ba54ca6018949a89070e6c24151fb809247ea240c54b090149062d2952487630e5c1d846f7841e1bda8eac46b265139769208e5d084e10bc20a8e449e5f10942099056853f3cbcb8491d5053e3882b78c11905895b9e4a7895708ee2512aefcfa52dce39ca72ece5d082e10a489e4e5d9c9e104472e53a1951a2a1454089f927422a3aa89d5df151d392625b8e48a34b469425a8f22a5b35c1c6f54e879d0e5bdc7474e87896612fc74352af8082010c742464f8b1a010425f92d90c9d485eb789217255d379e6f384672a255c4eb898ec309723acab89c4bd0976418aa6bd4d70a991c762ec871d0ffd5c4626792a6ae1f4e4c282570d89924bdab85c58500be4882b84cf2f05424752aefd5df15094bb610292ecae0f3d8c20e8f66ae0b12e42568dc0975351ec2c8804317513e9e2c68fa6a56f04b425a92b6a9df082c2d394eeae07163c84957019b6210442138db4adff16242c18fa4adfb16142c5859122b13e167ca841b1f095bee84984bf1d815be631186251b0d3516b7c8d411a8a12cc6a456f9adf212fc25a8dc0adf336b425b8da4adef12d47ce56f59e8256b479f56f1ade24abab79ceb71d7a106475956f1896e12fc82d56ef8c461932b76cf751cfe12dc7be56eb9af6352c1508d60add341fc1508ff2adcf0a7c81756e580ba4882b71c58b244300d49108220adc3017c02e8fde8c97010425f864aadbf017c02e8fb6ad5318bcb5456dd807e3502b6dc58b04415b4e2c49262a9df0d8ca774fdd80be01747ee55d9abb20ab473382ab2bb146c68d896d2adb310542139056adaf3fbc1508f3e9fe33d041508ff0a36346c47fc829d1e995b567f682a720a146ce15191b31ff15b4e7f6905105423cf2115c211045600b2b68c13b09455b3e2c594e4ad9b3c4c2598ef0a42f485c75d47f38fe6186ab65d4d70a9d04760ff811cad935b24212841321cd5b26881841121d909f613e82be9f3f16bc7cf56c789b24a9ab62c6632b99562eac5938ca707552c0f4836e9cb318fc29c9352901f39649c1880f086e10cc89e55ed806257b20a4c66102e60522b61c06104814ece2f593b2ad830ef427d5615ac2a56f2b5fc6e70fb55af605682beaca314c4b2856bb868a09aab5cc45f17e55ade3098611235d5ad618b8f10ad672004ade56b1840e155224ec3d32725125e24b849d0a095abe3fc868ead5b052c32384c2ad572d8416f8bc0ad53050425356a78c56132c32b55f180c257c2b52d1b72b790f1e1e38074a43f487c04156a3878201d2b50c613239d538631294e0ad3f077426e81d6ad3b056c0eb5477a66208727cfc06128ed3c6e78d8f9f06224362141c225058902ee14180baad3708148f256998bd646b291bd23724715a5e888860f221d5a5620e8ef4a72317ac9c856938bd64c32b48cfa91ebf3a3418a8f5e9b7336e4309860f1b7536e66dc86111b8d5a3e3168302ad1b03ac228568b86263b52b44c5a5280d5a1e02f881ead0b00d4910821a97a319843318bd0ad07033c08d4f019e023c3c20d8eecad03085410882c0acff18b493d567d8156) (ReplayFast.packedGroup 6 0x30662a385451831473e2a291cf0a8e1164025862b0a92047460651cf88b2012c31591cf0a4607f422a83cd17e5473e02584db0096473c6df83590a09473e025862b08b204761de811d08a910162bd84050a4946de217842919bd330e0e6823b094a0dea3c2c7851a2131e60e6837a98cf342c25a8cde94d718cc2cc859307e2140403b91e514d530464ca846b15e12fbe2c98650979b012c2cc8bcd19f2104466f4bcd882a109c668446f80aa4bda083c1c70059012e22c81070a96151c2a2804b17e211bc227411d83fe13ea025c107009631e422c8bcd023a330c227411d979a041c22c844f023a012c63c83d9079a336c25c97671a1d2f36633811c84770734293411d820e116408e823a94cf56448db95fe823b152c2a3854509fa2fa408e8bfe847715242a28bfd1822140c533854b17de012c11d49e58e0a5b6a08ec44f08a613dc0fe8526820f04740258bcd1a1e041c2128cda820f2f344f2804b020e473c62c84fd25f1473e08e804b179a10b46874bcd979a109421583e319bd331e2c784af0d160c64b774bcd87c6047466349e5823a27945e683e317e72fcc663d77319ad2fce2129774979b012c0838d0f084a10b466d92f918b127965e685450a92012c2818a67182208ee2a4854508b208ec03b931513ca11ac6074bcd8a9615242a28bee876703ac22a411d88b231e4083804b023a14645f983e307662f3466a43b388b231e4025811d0a32330c0838bf307de0f8c2a385490c46331c1d987690eca1b343c69757091a12cc002800d18625dec0404cc7999a31ec61943b38a9615241d983b50aae000402f928918612fce661854b0a9233ac6848bf307ca336c2c684b325125d5c0008cc697e734246618ceb0a9615241f88c3b17e6017cbab8cc7a7f20ed2661c3cd07b60f6461d8cdb1a1231ee01b8c2f8b1a4a2208ecc2f023a1e02602c0b7081908ee35081e703e647ba08ecc79023a146411d84b3179b109c685423b823a109c28c8d0b023a31e421484272eae1e443738c5b03aa332463b80412949047611d84ab0a32047463c81070096146411d8bf30742101c5e64bf3a5fa0f8c68484b718e92f361de804b18f2152c2a3854919b6335466683ef0c4612dc6188c6900be0ed43b487650d9a1e34246812f1966085c27d8181009a5d7c626411d98f6012c083854b0a8a1164205924517e6006423583ad13ba336c1f783d9023a13ea11dc51909fa08ea376c5eb19bd08ee2a5854517d2012c0838c7903ce07cc22c8c050a020ef452f939326e62f345bc91cf2b2208ec40388010dda1cdc0ca81992a960c546618dcb254e0f8c6438c590b1e04149104cc38a923354666975727f2489263dc781080a319c2a5854509fa2fa2633cc790a9615145fa863f17ed1e0627e854280971e04306804b18ce0ef42a5854517e5319e2a48545181d30be2a385490a8a30323c1c4f7098e1464aa98573094118dea038ca080971e04213804b2ef21e0402581070c6e16f6215842f0b7a4bda31bc04b0f02041c63c84ab085610bc3c185bd80a2315a025cc790f02109c08385bd199a1364217804a8b7b1e04306841518f2109c2c08107072e16949f487650d5247dc3f487d10b7a10bc31b8c2f09b2012a617ccd52e9e313231bc581098e012c6688c4d0a324f9cb5497650b9a32cc31b820f0f89012e97e804b1b964a9c6208c23189e310cbb8976e8f074bdc1e684d9099233a468393e927f25d5a3c0c781020e31e43c18d1118ce30bc3c491f727d25dda633c4ab097a4bdc02a8c76985f041c63c97571a16132497b80510f0b10b462d47838f02041c26c92a71b96012c644977d18b6041461e478199be10a466f8c790b021e0425992892eae00dc3c48c3d23ee4fa41ed8cec8f031e042088cf88f0310941f98d0b1a225d7428c85732ec65da463b455b8a96151c05385d9080511be2a585470a92151460683bd17e1041eba6859d0afa31e466397810f021e0c63d857d0b3a041cbc08781185e11bca92921d063a0754633446faf02183420a810700a215f42a585450df61c0c37f86fd0d521e1c3c287e30fa64fa423785c50b7e03e42ad8cc3079a338a661c5650afa02bc9f380d3052617d4b9c863f2eae330a617c42b194d1e0eba68c79198e15f42ce97810f020f9461647818c1a152c2a283e50f06309c085878108dd1e0e30682ad0f065e0c10e8319185d5e0e37d86a927d20f3461947838a961514085878327915e062ce854b0a8a3224655861307ca30f408587832a4a0c64664577f826a05aabbec54907ca0f3461e8ced006a5832083c59d020d5dde1e68cec820f041c2178c432eee31fe18c8c4a820f322462d810719551e063c086a927d20f3463f577787ca308c01a96db0df61aa49f483cd189d331eba68595198e31642ca842f1a29331eba6859d0b2a321c68a856518f210ac20a8d0f19ee4f9c0ea8d0918ea331c3449526aedb487465e574d98f25db4bbb8cdf085e31342b2841519a24f9c66a974d0f0e1fdcba741078a96151430994e3020e1e0abbdc10b19415de62158cd6aeef5db466b97758856337abb8d50d27d15db6bb69770aee7109c6885771884e1094688576f863a5492bb6c42918f215f4bb6976f2512010421381d518ed5dbe2948565084e1044bae576d884e316abb5c4bf063a0542bb4c4bf098e5d92bb3c5190822)) (q (ReplayFast.packedGroup 6 0x5eaac7c9ad2b1e2d427b8cf711ef610447c54f71884e10547b856fda68e5bf2a0fc565283d5de656d846315e15bf635882d4acff5bf4b3f8f7b0afe3de2bbbcbc108d2272aae0d7770c265702bbbd1450c22456260ecbc117a730745e98c1f0f362f82bbad3470d615a5e8de9696aee72a9416f8998aed30dec1445767857a0a32bb2c29301a5002e14d82c90baa54f40058278aec7110435853bd865a098c9de575f885e37eaa79d4f31ce653ccbaf8e649ebb109c7ae575fa9e6109c7264f5d882a44ea745ce8b061a3d723c7c78f05e55d769ae80d2ae9f03ac072840aae9b189417956bdad7a0b12ba5c2bd29ed519e1b1946704f5505e2c89416ae8f03a416c542b8cc205cc23285fb01ba1114a1584f0a5cb11ac9b051b3a5ca054240dce01103646ca404c809055255a2404c8091e9a0ad4710573fa0820c44761547fa8fe3df2b9ec5192d51529e23883b2a91f0a0416a474587020bb49178745268511e602f85a5073600c42bf820d013e17543e286f523ee1adc23c93cea8eb529c9e7541987d242a27abcf57086a10bc85483e91eae10d481a90af086a10bc7ab90a907a60fac85292211b014fb62cd8232a61f52348f694dca44300c491050cda93e2c5c20450c18166112c20450b780d60b5a7abd0b7072e3d5c2178423086e0f748658ecd21824bf427391e927da15f42b3859d21a24334a3a8f590b4a432410482b90c460f946c293c92e7a1bf437c87d3291d42de1ee842f079a42da7abc3dd1ead428e16492889eb7161c31194192ddd3d5e7ab842f086e13648654f57885e108c21b8f570036009c97b85651eb611d41ee974a9eaf5d1c851842f084610dc7ab8f5ba1464a9c01c842f261e0f741e68f59219242dc10482b927920e6c096805f2bde1bec05f86a69eaf4a9c94c84f71eae3d6c8fd83e321853d6e1ee90ca9eaf15fc94c84ed1eae47ecba68f5a9eaf15fc7ab973f21695d3685d973fae7e4f3aa16d42d0e055d1e85192a70ae6159c97b80192e8d5d2e86590c12aa64322ba3c42f08464c3c1ee8f5921820ae49e4840b079a1bec22090b72c571aa4a4653bf88825232987c3dd07c64332851c42f07ca428a8fdc519094d428e1ee8d849dcf0c4c18c831d1d892b865708311062e428a570cee706163b5a536c30915c1295612182d89497447c25f90ec90d3076c9ef81d68f57169ca014695859253721b7c519277d0d1e2b984a683c329ec435886906de261407482d905ae078433b867514aa29b414381cd040201bc2bc80e906f60d1409c835f031609749a5922a83c303a416b826d0af2023416c8a7b14e61eac51083850d2a204c406873b0e8647ec22c930f0472078c0f0837114aa47049bc82eb068e0cec52551fb81d22ae450547ab81d215e416c886b019e5a0c12e835f068a08040de91fb05891a562bc808d14f60e142f9853b0d290dbe53d836f0f564c5c52a86772c5602341c08a0b06a2292c1b6c2ed06d958ae1ab8a0a8f5729ec5398a770ef714ec2a9436f94420b8453b436d8f761edc39d874306de0db40f4826d067608e416a41e587ea19f40dc931d0a2e1eac0f2877b088953ee2cc92f6a953017c2d7808129f64d9a9c8c55929514c7e1c781710de1296623393908f2b0384538845d14b1038622d80e08bcf18f42f3868e898b4bec26287950f712f2e29683f50a2f153c5e58516a407106c9015211a6c648ea531c3151e9d297e1de968c949f0174522c58324bd1a0e3418a62946f0e1490846838d060d5c50147f388da1fcc2a946838d0628645328a370caa58ac1c28a610bda4492341ca650d0625f40678a0306ae0d4451b8a450f36293c0e091c103ae04d40b5822705891a0e5328683262e293c501835106ae291451b879b87021e6a341ca5f14c2299451483910bfa0b7c501835706a228dc32a962b148a414c33183810d06293c98f9274adb70a24b3cc0b12cf1186616f85fd2e3211b430c48ffae3211b447f5625ac4a2aeaaa5d54b1cee39442138e68ad935b24a9a9110ad6710b42158e4eabeb04bcba3554baa9610a421a919eaa9745742179148a9e753cc2148435233553ce8ac842f22895296afa82009ce3109c738547f84325cc485983111ded516e2c485830b1a46ba7d3c5831f4d4fe621484351f294f062f785f318154e069c08b570be630829c1c56d0aca172a945c1bf03ad4a26a3f823e9ce30e9440a8429084a39c2910c1032bed47be2338b32a3cb02b4ab851cf8b1e4f04b7751b788ce153a86bc12d096e2fd6311848a97e72fcc76b84b31d9d2fce25f84b521ad2f362c293c926625202535d45b043d1e6e17686630cee5acc39b874327051e163d3879a8397052c1028194820f072c08345bd808a5d2a025cbf30a9615142de854717e22f345fb85410a5229ac02586330d421a743288bf50ae618aca4892450f0a1a3c4098c19900619aa3c2c42f0f092fce2de854b0a8e15145f88bcd0a8229ac02592f7003219442b9862b081652425e6cbf314d6012ca79804b17e647a40ef4a6b979a012c2cc85650b7a4914535804b0b3246da535cc5b0f0b109c62645bd809616f426f84db17e516f60258a6b239e11642de8dbf0ca22f3428c8359023b047428245bd97e629ac22c928b0096166497c85bd0f0929ae60c91cf00961a842a381e703e615242a28459181a0ef427e8a6b0ca1) (q (ReplayFast.packedGroup 6 0x8141ce83a12a6a06be2f588f112ae06bc34281fd17964724454484991e215dc2b485750ae2212445982050cea4bec3dc87f90d1e17ac45e47638956136c0b487630a763b82489c39f074650a4b31885792964e4c489476391e218cc01485750ec60a4c1c18025051a076c0e0892510ae19d429782051d524bec1528881ad5e1ee23b1c76311e218cc1848ee703be0e841d1853b1e263c0c7448ed1057a18a44408ea88ec70c24ae987630a763a261ce8ef117523a22773c5770ad215d41ce85710742212445982050cea14bc97d8ef11dce3c0a3b1c8f1005215d41498383004a0a340ed81c1124a14bc3b14ee78f721fe420d868e97bf00944264843908600ac49f4ae1889e216248fc6291101245634788ef8cee19d449248e98722009446d48b18bf617f449c892111b522a649f85eb1275226e20e91088e731fe439c488da18e38c420e90b2910b0e4401288ca91071644aa64881825e21fe1b182f323c249fa1bbc1c106ed21f60968220891b15242a3848c8ee300543b8840290f708242c585d3270e088a43cc46910e3081c9924845806a16bc535483984b6094a41ad7550ead20ce2fe85fb127a248446f47f58b5e5b0a3bcc91d2726254a1b6c52d0ef100ae1cf83a1005507d614882c2821b0e0c0fa402b88e25a32012c10d0af215a400e802b06a208d401281e1819e0b12012c02b06a203a401280290aea15c416c92ff051e52148e0402b8af215dc01580290aea15c418181e123820a3c97f41e181d25a0ca7f82d8821b0434419883503c20db447e892111de11942948909011a198c3fa88a505c217b4239907e8feb248447785fb0a964c5c47688f9276e1edc2a9436d866a0784294892107420e8c41c931729220db444d835d0fe90db6490836d0f3621141ae887c86db25a44b0892b17be154c1c0836c908b1e6c42b8929123e249c23295c890732484014839d003a0e8423980d31cb920de7738ae0906b20d40f0852902e2080c1c78335124200942b8839f07420e8c1ab825329225df416c84fb01aa22142a284630a9e1edc3bb86bb111a21fc4408883112a4c1c2878158906b0d641ab884490670434419834b06ae21ea419c833106a0d441a98844906b21541ae887a906707842bb8569106a20dc41c865310661904438835111520e1482982e1123121c6101852910e20e14b298884907322541a8891a906f23a41a88878906b07842948921262e20d41a88879262e248429481e1106a0d4443e9317124214a40f0883506a222542bb856900564c5c18289210a52078441a8653003a0d4411a818d254620cc1c086411ede4d640ea8ae0906b2474474890b070224542319635123520ce48e8351113520be1cf83a302e205cc3a2c915272625320f0c1e11079118641993931071078649088350a9614a41d083a30e8a20cc1c788410cc620fc2fd84610a9a1edc3e49491106d0436086883f124220d44178351107a21042a58833071e17ec33188b10f921edc230854d2b720784281882c91630e841d1851f106f20ec33a884283c320dc0f0883c8e8b0d4441741e18a5623c441d410d924223c4a9483512e5e0e741d183570aee15a432984eb06ba00ac18191c10fea1d1445893fd058a02f40e7847303c2051401284fd021a0354a5241e183c223e2086c9210742043448693a3122507861ce83a1124e0e04b64410d92420e741cf820708c615543dd87bd1006060c087810d00ee0fc42dc95912a7207829fec2bd27fa471416c48b1857e4ff416a47458ad200a42ba801d073e0e8c8ee828f05ae07fc27d874523620b844af88fd123225a4b3988668e8b22cc45288ad11521d14458552991e224841cf83a32cca4c5c43f888d1136220c43e8885112a152c06e85fb2a5219d41c681b9040e1edc3df87cd0d7619840b684fb1101599647883a10746223444d888310e259942f69075210a142484547f592de24bc49f895b12e221b448e85fb071a06e42a580dd0cfa080c3fa572f85ea23c4490839d074211ccb97885b232e450c8bbc41b22ed118e231846d12755e466988d2f0a1234aab97c46908be24e29a4c4b5234140b60c187bd2e3124861cf83a126e9243e0fd81da8ec7243c3b18fa0921f0a7415b902c91e3070c9a4485b8a7a14c44ad42f585ea0e741d0880e85eb0bd40fe8943038625041cf83a110b611449d1893090b70bd40fe885b073e0e84457c45708e5216e4a182f5038625040e080290aea033c4a288af051e17bc296911d205a0a5c84542f592864d244a089490a5e5cbc478979110b6081497d87b90ff21edc3d282f512424d244a089490a5e07741cf83a1121e033c41b8945263a1afc49888d526eb03d422b490f85ea24849a48941129222bc1c1937512890bd69a48941129214bcb9788f12f22216c102894725f61eec39d91c105d60bd4aff890eaf2305840ed572f8aee0c242b4865912924d244a08535128a17acb9791acaf1f06f40ad81daaf1b119c2f596caaf171b049a34e8f9dca3db418e91249cf739ec18c8ae09cf75e2c747830f1cf55e2e186831b1ec10726bc18af08177072405d5789965a1e6c59157879e2212d48c95785ae9e3972b98c53b0a6e2b8aa3fd73128fd5e0e4ca82df15415e060b8938eac7b59f4b1e49fb93f60b7c4b9577d83fe0b62a1ec5912879264e2358992aef706fc100811f018a) (ReplayFast.packedGroup 6 0x140c31381ed003a21ac43184612b7a201c3df880107220e7c1d085450872218433a852f0f921534302845915c10076003801d03da189c2bb85690ca612ac1ce839f074618d432081eb040a10e407084eb028a244ca14852f25f645bc8ab87bb0dd6200c0cb866f106a202a070c2050c820b1c1498393073e0e8c29484dd2ca64bec1c087bb100657149c681f502de03849c98825123205d448541f5805215d406792dd03e907ae0f6801d0c4e18d41c8843912be17f40f581e703e22554a6895bc83d700740f686270c6a190400385770ad2194c3a284390a5207c40f589548e8b0e741d184eb028a07c441794268c6b25a44b0843912b220ac1498393040a14bc97d8635070224ac0e081752d3e033c4204635887229644ac46278026140c0f68641004a213427e88db11ae081433094b283db140c003884f0c4e02344118885095623e410284fd11e610e447a852f25f61eec3df86eb0f3a200c0f6462787420e8c33b867511da08ec47a41ed8a8a0e4c3308173271a531c9be96270f9a4e3c31e863503d911862bb85690aea15c41cf83a30cc2198c42e939310a9007600386270e8a10e447a8025119600a42ba828d08c215a400e91dd073a0e8429a85f31eda43c4883901111fa104414a85fd29ae23e23a2c6270ad2007400391dd08c210e42bb86530e8a19044ac93810a6a3a3c26e911c8e8b00a42ba8025051a404c7b7829520a5189e21c800708c2140c2bb85690ca615d42b883a10746229442588bb1166190488c91090a1258cc45b8513840a59d2230c0290aea00941468461114a0e0c9bb88ec88c300a42ba8025051a0e141c09377115906ce0748a54800f140c00381b312aa10e62a088f08367001c4af800712c207c44b181b30a5207aa0f8c39f07461984331874483d719d42a385eb116223a43e487cd0fd607ac49c89210056236c972883c83d71df43a9845d07ea07ac98241b3800e05a44af88b112c62584474839d074623c427584fd12aa18cc4a681b30cea198460c87ca836715242a3894a83330e7c1d1890d272624ca0b7c39f07461182070c393104e248c4a781750d25001e45480e1073a0e8c003816909d614a42a088610cea05bc42c845b0a9a1edc3bb933b17bd05be43585450aee15a42ba8571124221341c884fd005621744168661040e4bec3db87c90bfa219a003c8a901c20e741d1800702d213ac294854112b205bc27e895082df08140b7866712360d3444a416fa5f619d43db854502de24f449088df07221f24419896882df4bec3db877708b64cec009c02511bd001e10280e1073a0e8c00386eb0f764bec29488bc800f081445480e1061212ac1c9839d073e0e841d18439272605a427585290a824bec3dd87b710061e94003865d0cbe1984413894b002619bc31e816f271e065401981990dba1b8c35486f90eb60fec1d393cd224d06660aa91fd03664a12009c39f07464e4c3308699040a4bec3dc87f90cd21a3c2f5894e800f081497d87bb10061e741cf83a327260e741d0866d0332001c009820b041e20a44138173298e4ebc9c781550dba1b8c354875b291a202c1fa90a706823f520ccc20525f61eec401866b0c7a18d433687b70f4a1e741c981990d3616840b7938f032a00cc0f6937d12964a14289812907f64a740aa41ed8066168409691fd0dba1aa43c386f9091217fca4693ae82df0e4c0f4817302de252c942930509120fec9d84199840a4bec3dd88030cda19ac3db87a50f3a1efc2a281ed119e189c0cc81f102e61d8a467c20525f61edc2a28195298e07c43b1d5b7129507b69be894b0cea4a140f687cc8c4f00cc31a87bb0f3a1efc1c9839d074204b48fe86dd0dc61aa43c3875b17ea12244058675275e1f3402f948d199e0ffc3534439840a0e741cf83a302d213ac29492fb0f76200c21c9781033205b40b984fb122110e6102854506120e4c1ce83a30e76233c313843902e2198caff959127360654335820f025616042d3805d028a00cc8fe84eb0dba14a48f1872d0df24beca9e89150f6e18049db4439919e189c3ce8205061212ac1c9839d074620940b484eb0a524bec3dc87730ec604b401981550dba1b8c37286a90f0e1d6c3fd8489275e4e34b1385a52ab618f4a468f5b2482116c21c46278c4e18d43354763a98e1d8a467c73b0f3a0814184937d119e06540b88762919f0814255839d0746051401984eb0a524bec3db88ef0252055436e872d0a82233c0dc8763122b198caff974d0cd523be3d28529250a1504467c4fd129522a64368971040a233c29492fb0f761bac3ce8803061213f44a9937d11520d2c48e48a98ef20814bc095911152065401985812999210e1c886bb01b6038c42148cf81c20e741d188bd82d213aa3bcc39f074605cc0b8877881c318cc070886d12e2081426d88f112b622f429692fa917b1eec40188a9873e0e8c335938d1093198c3bc476389fa2442349c39f0746233c9c988d6835f18149fb40e18ec618cc26d853b028a0e7c1d081af10921a4c2a692fb08b2081c102882d2d1a0382349c8f10f721fe40ed81c1122a17b44778693070624a2231c1c103b506be4788145257a118c430882d0cea081c234935325f61ee43fc868f035e076a231c145257a0e7c1d088a908b2076c0fe845108ce118c41f48a9828a076c10292fb0f721fe447881c1122a))))) (q (q (q (ReplayFast.packedGroup 6 0x11a48ec854e86ff18a49ec946a85df0bbc2b8886f0ce22224177c571042e08541a8835d06ae0de41bf867905de15c44b68671118d0bbe10882150d2646c433885e910ca259c4ae88fb055a0bba349c8a111821e6c45546718a22084410a86708cf314441088215122e229c338c2dd236118d6320905286ff0dfc45088eb0706241a1bfc37f07020e14455437f918e0dfc4964627ab721eec401938d02e60c540144619a0720d8c7f94511a76a144230bc6770a6a0fd498945ed8f0a20422f4c211042a59ac7b64577852a0aac70145698a06195a288c5110ae22272288c577119a21cc2b4851111a2085c108821506ae23241768f511ffa0a54819457786a221ca2bac5ed0d2115a628888d10ad223241c088e08ae3084410a82be8ad30d5c439451f862a3d42288c217042a0de2287c3590ca9143633181710dd61cec40181952bfe19ac0a28bd884c316cc130929e88f3017c2d794e888ef0a6ca744439a0f2420475c88051e89053e020814e874707f40ed43a187423cbc839841120b90e86838907b083241621cfd1bf20a50e76b7c8d8f0c5237021c9d1930c5243421b6ce1720ae10d483a42f58b1a0e9a0fac05f14890446333811083d719cc33887c48057198cb2440258cc65962009c2b728d5001e17a80250026001c1cf83a1074607ac494823b12ae151c298895f03ea5b9c9c98919072611642a687c306da143c1fa893b0056115c280883f01aa219c103931e86db004c17a81eb12be0e8c1d08025125208ec00381f52dce255c1c984590a6215343dd880306da0e742a19138872714c41ce839f0742113c49d845b07ea44d42a692bf06d907d60f5895f07460e8401289290476255c1cf81f5089e24ec22d917483eb07ac1d181f5129e257c17a83a1004a24a411d89570a62004c003839d08b215343dd880306da150c8a5436d873e0e8c9c989190cc6140443381712c5e19aa0fac1eb12be0bd4009836d03ea11649ca41f587460e841ce81f5226e450420a914e83eb004c17a81eb06da001c2bb85690ca207d21b6c63f12dd07d61d083a3230210448c941eb86da07ac1c983a3074208ec0fa439387460e8411d82f5000e15dc2b4865110b60e741d1908d210612cc82e41eda116480c83941eb85ea009400980070aee15a41d083a303d6198433184390476216c32881ed0a860e4a21cc39f0746248c9c9890a83d7004c17a80070aee15a41d083a30ca20db411d885b0a860e4c4b184670a9a1eec40181eb0c1e19b20f5c39d074607aa1c9c63f2d310db62bb8569000e194400982f5004a249c497853b0c7e17ac1b691ac85eb001c17a4025800e009417ac36d05e90e36440963a86db14342a1429faaf2397c89f84231ca100961b680250a7a004c31f85770ad2001c328839d074207d48c39157083646b20fac0070a8507c61019662804b258c009800712920db44ad81f1127e00ac01241f18a560a7c4a981f103ea1eda1b6c3a1074652420fac7a5263907c697d82050a0221b20d7c54b035d0796a9a910721e2106488e41998d56020a0b7ce4708723982088c4772c0d00960098007073e0e8c0128199124204444a2895f12ae237441f829f0a8a06e406d8469040e253cb5893930f86246498f850110cd0446012819912420e3400980070222151c33e816f03e2250c46d88b1107a1a943e7853101b60b7c23581830fde1e9c30b93131022108c4a6810f0a02080c431416f837219f42a38921071a004c003839f074214b4233854d0f861efc0b787cd0bfa115c46a883101aa0a7c103869311ae4c7c280884c82df198433186930d7e05ba088c38d0026001c1ce839f07420e8c4a0895511b207d441d85370a8a119c2a680db05be18642fe82072a661edc3de96cb24921f240c18423086a0b3433c8111224e11e489b4025800e0e742208473004a0db42fd845d03ca25044aa88d9107614dc16f820726be54ccb6580bd0f590db64af895711ba116c1b641f5873e0e8c330866310ad07960fa852d08b607920fac38d0026001c0f89651128506661c68013000e24c449c893b126a151414f84670a5619f40cc854d0cc61efc3e685fd004a234a009c007128e258429b896908ce15343dc87f903ea24ac00993b312e107d600383a1074608ec2a18392802725c400985770ad215d42b883810706023401288bb03ea033c19582c480272104009896108d2001c4a38537040e153c3de87ef004a237c97289688027210400989688a1b0e841d18527292a147a009c50d05be004a286c961106611a400389470a6e081c2a787bd0306143446f8921127a4d7c2118bbc8a1b52f42f48469040e153c3de8183073a0e7c1d0953301b610d4211811126be449ca46920b2901118678884b31dd910e62598e688727001c2bb85690ca225a40038947073a0e8c4b8853d0bd607ae8d09155096646b2014c2052b4500762c094370fe1001e00e8963000e15dc2b48653003a25c428180290a5221b427e89530a9207b401288e307221de410292fb0f761edc3ce884326fa10e44ad85112e1225ba014c90910da13f44a98025073a0e8c27581450872256c3bc80290dd207ac0ca402991c625bc2fe854703da0e440148575073a0e843cc87c926fa19f4286850b125e461c881929126ee0c64bb38f871f4107b61cf83a30cc221220f5c20512c5038610388fe803b) (ReplayFast.packedGroup 6 0x9540108303238122ce2bb82ad052a0aa41048293116657748088d9d2242231ca7b80ad006a161488385cd0ada15942b98289073256c407c811712b63f442d3805d2dca020418486c30d9a194c37c87db224a18e42e0495bab664de216dd5d10b7e0b6cacd48b3abba04644c54577855a0aa44ad83510aee09ac9f88d9d2222448445990fc8aef15dc149895b05de011404a825d0116320c46380ad07b60a2401691c1037e113c09c963c9907011414a82a90526573c8078fad1546169c8048c91289115de4ad835105560aa414985771c7238f44638e37190609ac69293f1116638d2641c25d1bf2169c641944892b70ab415482932bba33fc4c580f92cc203ecb3e820101ce334ca508d9d222244847e880350b0a169c02e959b12b533fe15682a905260f6c4c5811508aa334c4639107222243f422191bd15b533f62218ada99e3017404086c30d52537c87e83cf19cb10448784cd3855a0a54154901099830d049f84cb580ba169ca254c918fa21aa4a6f900707a210448024c838fa21aa4a6f8e3507a210447194c6f808a5602629d67d01a530d609a802c977b1a1c3469052909b2ef44264c19abc641fa5fdc60526bd0ad6aec82b497eb37c49bf8f4897bf041c29142b59e8a386415a904897b304e40c54bcb8d1a1a2c8cf4bbd863a5cfa570cff120d9298e7a48ff50542422a52cc58f007e52da52ac14306fa0c0251fc55f0b9a122c283840e92e34eaca04496f872e0e6c833496d8b9a1f12355d5cf0d5525a618e8ede92bf0c5c18c8ec2833b06744af81cf2465259e9218963adb241d4208906092c32ad455796711551147e41b851f1cf90a1e14382d692bf0bbcb3e815e92bb1124955495b8b7246f42df495989da13dc9e790fc92af07f422a924e92ab16049f14953828218bca3e4951857a53024a7c4d32971253631188e0929716048ed42619eda252c18890a1068209824a5c041074e1d5c3968261066a0d04afa90a092930dd41004947a24a3a3c25f9416928701249f6494188ba47ba130c26122420974a7f859f035a0f948788041128225144a183eb22212516184835e92873db4a829050928309740d694ff0ac6019c12692d10af24aa249ec06704c6012417783451282127c49e8ee5034e0264074892e927b250413391210682428419a93bd224a0c54ab187330eba24f24a0c34121420cd49de912506120cac77295630e661d7449e83ef224124fe2c692e8927b16041f2950721e11f962d387e492770c54ab1471f897e1d5438f82f49273009c0b54935926a24e478c84b91ddd24e625684af1ded24d6b668f1e92670c74b7b49318a461022497c1bf040124b627092a6925704a40aa49298b5e1be2493c6fd124b1f4ca2149238ace172a490c035266524761cc820b014e428a48dc2bd29ee159411b4919857a49da48bc62327fd245619693ba9213163448449138c1e11da486ca1f2b922c921ffc33512190ec6354820b299e0ffc1d841b7836e1ba2488c25f295524360c6835e8cb3136c32c490b89ba5542484c31525a920e62d9883886ff0d8c1bf490786420d041af4905808246ca47fcae7275a283247ec3152e2d23ee3de818311a523e60b481da91eb05cc01448f3802e5162478cf5f063a5a2a477c4b5096e43c49ef912491db011448148ad8b2e22b2475c6250b0e1a242ea864d0fee1c4c396946691d3099438b48e38b3a536a470c12d096a122246fc5932a3908ee916823a91bb14ec29a8bb891b717f42e248d9886e418246bc5eb25c9235681c908106263d12469c207021d23462a0840c919f3b0c75783131cf12336038954491970734b2b48c98a7646da463c0b90bba0a32460c0f52421147e28f8f6e917b03cc01648bb840e396245bc0d101920602459c585006a22c602f810b2b365132456c26524d1135e26b93d49153070c45448aba48a159497c9251249e22a62a081db09aa551a453d439076d2296096848a9143491411d489d8cea14bc3e487b725f517b618f82572aba08d210dc2090435171629d978c8b87015409b84d502d5155e2e285570b8504462f68110912b0e149464007800e2fea444c0072ef52216003934c8b7b001c2de4405800e1012083c007020d21ce003928a90df001cb8a486d800e5c8a435c007269506fe00381be90cf001cb4e4865800e5c82115c0070455218e0038a3e8cb7001c32d4861800e4ea20afc00702bd2176003923090b7001c4824859800e4c6240ec00710391d86003876090af001c926417b800e05ea0bcc00702f106060038180810b001c042402d800e00b22bdc0070af521561c0922e909f558c95c955a909b298c79d484b88e24992424c423086a3f5237bc12b0c4a1bda421c4591ce121060219742907f16447d3449f84b25cda0e3c1c7093d20f60258c6e9077012c6694835809630d2419c04b1a0120c60258cfe905f012c648482d809632d2415c04b190520a60258c52904f012c6814825809633c2411c04b19f920460258d04900b012c6724511800e0b1c28892cc8fbb0814b2147ad840a52ca3d3c2df23a91e1602191f48efb0e94b8047798a921f723b1c5fb2c011d4e315943a8e8b0834a1a46e9871e4daa36dc0f32d451afe58b925a8d575ba47a246a59eae389a229c0eb08a51a4e23580c10bde1b6a33cc1ad013119c6adc850d0f7517a60258cc08ae3)) (q (ReplayFast.packedGroup 6 0x49dc2b1834b049d114e12b8066855b0ab41f5829300ce48ac1778257009e03a492985630aca4d7497f828f274e0aaa1f3c4db0a090ab60338293055a0f9c24f834b25950f9e033829307ce095c38b43e780ce0ab41f8825729350ab6074811f01d2019c1778293009e491c12c92cb2bb615949ae886f25fe05eca9581c504010aae12981bf055305ec1004295804221ba130c1d30401019e03382a908a60a4c14a95a504c2014406980e92b550986229829500ce098416396fd0556353c7b18f271ece2564208958d1ed50aae22982952dfa019c13082c705623dec6ab8f2b1f16256454f8fa4852b0a54155845301d2019cad542ab852a09841558f6d1ec60a6c79882ad08e21ac41f342ad80ce114c92382948557098415880671aae0aa414b8f3908a60a5407480f9017a048464182ab07d23decb3f8fa5006e0f4c7c0960d00be2e6c276925f12aa1d4a14ac29507ba0a5415484530526110c1f482ac88870134bae42adacfe0a54033826108860b84156885d0562355c7d283d31f02169402f94430fa21aa41db88a1888211ca42ed67f1a9e3db47b18f6b07a63d942d2805f28861f4420d86a91ece5d8c1db4443855659fc14982a9052a019c1308453055a0b44ac0802f08860ac46ab8f7b1f4a0f4c7c0960d00be13b492f84bf0ea712d47d487531f35110e6a78f6d1ec63dacafb8f6527d60f9e20d8f66855b114c58b84728557098474682b11cf90a56154845305260a54028975c852b0a4c154806704c2114c155829705623e5479c8f7b2b02005c14a84111f16177494791cb12220dea14acd571ef600dc7ca810b1f4a56bcb3f88b108220a547c5971b0d610aae1308f6d1ed2109c7b14067855a0ac414b82a9008a0984149806702323402033c45300ce5d1c154845300ce56941f34067855a0ac4154804504c2114c177829300ce228407483db26e62174056802d1f2a3e0409d82ab1f16110c45483ef2b5d22a62bc8ba7070a2fe2450c2a9008a0a4cac0885d855a0ac414b82611e710ab613082ad0552046445442ad88a60ab4ba3826111520aa21f3c0452ec90ab6154804505de09847b6829b1e6202b4033802d08a60b447b4829302760f6c9b98cff055702b42ee928f1142103a154c2612ad10a5611c899713ce090c96f89d284c3114c15580e904c20ab415482952022217487883df07ce048242ec3e9222203a49f984110d62441a155c261055a0aa414a9011055638fc229829310ba0fa4888894708225bf4883485d87d20b44888885d128f2a6c878485d88221094883911d1906177491c928f2396251c2a0837b0b2654ba130c45304c25d1c15682a904c23f442299121052a40441558e3f058e0a4c54d90f110ba36744acc2db05c255d242ec2ad05520a4c1558e3f052a404422982c704c23f448f282a9055a44842c2829520220aac71f82932222184cae88c6f1b3909864ac82ad05520a54808845305a20aac71f826110ba56ac878485d84c23674168912119063b944a3885d06120c44850834111df18b4434c301060604e49bc485d81f25c2c98190fc84c30b448908585015a0bbc022806710de049442e813b1dca445c13090f1037e21a40ed8e8f11de546a130c4b504c1256615682a905260aac71f829520222a6c878845305a22a846ce912128de320c772894712b20c2456d4959806a1ed4a0b86fb096a1aa488b89590ea5251e4a38ee49907481c037885c95b70c44a8f90a095432a8414982ad05520a5480882ab23ca38fa550c2a9055a44848888613052a404422982d1055638fc149958128de005c028804521e236740858411132e441c12185dd0d62472ca4c971b031608024b4c4bf063a505a4adc969222515de9b98de688a7114c2bb829312b60a5c1588f39118e3e2c1f48f9508220f8c7bd4a9f88220fa47ca4a9b80a256024adc453052615dc7b6829b1e62231c7b384151ed20f7c20d8f6291530a4c7b6829b18de3cc2229c5772ad20a4c66984531a060a5c1588f391aae3e94a7b80ad051215b4641811708e233f407c82970aee0ac479c9569052653dc2b2856d118e3e2c056828912b63cac45482dd2aea2a6c5538aa11ef60fd429d805125ee2a7c2a08fa091530ac4ab48adb05b60fd47bd8aeb00a222a497b4d0399a615dcab482931ed63db4307829b1e6253dc05682890ada55b467ec26b06a232460e0973299070a4ca7b85730ada02b4144898b04d60d5c1a88c8288a7334c2bb9569052633f407d8c91052e0ac479c8f95118e53dc056828908a615b41bd8d0304d6379a681c3412e6533fe20a8f6699fb15dcad78293131609ac1a893f119220a5c1588f391aae3e547c088c702163e2c2279440992315dc1498f6d1ed20a6c79884151921334e1f58577052656bc67f809507b60ecc669829705623ce47ca8f81118e33f47c54cd387b615dcad782931eda3da414d8f31118e334c56d4cff8aee55a4022829319fe0a5c1588d01ab023ce267fc5772ad20a4c7b6829b2b023cc2678c0332a05334e7b384431ec932464638f6685b701742d380370b060b6a459c31d239d15de2bb83e90aee22cc12f8269055a0aa41498cd3118e441c8888d9d1fa200d40858cf0916715dcaee82ad052a0aa41499011270653da2bbc2ad052a0aa4149857711660d5c1a895dd07d609ac80894f7015a15b42b982891907) (q (ReplayFast.packedGroup 6 0x264cbbc51db9c2600e475951d9807a37a28ead3690cb547468ad84bd22a5472682c903921021c7c75c51c7ac2214128d9c01b254146c68d8831706163b4a8d8d09f06223b8a531c06714c52b860338ae0a3470174ad448eb861e23aa0a7c4b5029d21ce1778872a343019cb4251878bde569a8c0c06728ad340e1688d028e3f010438f492b807224aa442d3b5110923f625f88fca2eb019c8d8515780ce49ba171c06705c50ba603382e885cf019c173432580a60c92550c2bd15410a6e15e829a850f18b4a9040ed81da0a1a46fc32311bd2b0e0218ac2a2a3019c4204ee78a32133c2b2840d004e159c25340918122022c773514b85de15ea89fc54926591dc61cc87708d27082c94442e185c21a4a0d7c391035d44e610697488ddf0e3c37741c5838a0dea89bc0672bcd11e603384788e3b0e6438e511987024d42431c2ef10c5440e26593e0a1eb48eca4d50b783a623b2851c58106c61bda841c019244d41ce79f90610572384a602c04528b20262462c5dd180a001a142d3dd050a2312204c62d0811419e218907a82bf0bbc0af81d68e6b1cd42fa4325864a53642b3823499fb12c467e915094a3294471092c11c312946528905914e710d483f4a51885e10a48304a47947629cc5288a4714e9404e7938fe4a0230bbc430447780ba169c23b486790ce5a0a5b9cb8916d62e1c5b0879b16e5402e35882be85f3502417c92aca0134fc41354ff18a763fc26dacdb51a56106c69a4db5886a10746da5007816a0a42669d1a319a64b1c49a4ffd830213dc03a4ff1a4f258ea7f1c8810a9d3e7e1648f9e909b051442644098c56050a05bc0b708113f568dc82509f5b0314065802c96232c4c0468b1114213e9e9c581949f3714ec5114f8b82b605940164f87a22238e421a90e89edf12fc25b90ea9ecf109c2178e329ebf57841114f5ba7720f6c2db4f51ac22526c9c9487b8c4a0e6443d4c05820e3012292c5250a4e131c94c47078b4e1c1ca414f39882a396a79bc2a105723822797c5851e5d3cc6398974c9e5f00d4afc46518ac615bc3284f2b884e10548734f279fae106c7f14e5f80ce397a78fcf4520920adc83f4f19854a3812789c05f00ba3f22773c2ef005938067009582854f37cc1538f36921324248924e018846471a484d0f11dca2424850481b9036019cb6a8e009cbf397c8304e8980ce5baa739c075037d39c60338e1f0576423a736ceb1063a414a404c06710123cf470882b920a1397e03396d6948f1e6c5234e598b0615fc8304e3790c2046a71ac0411cf138962c597029c1f383c7ab903e8fab07fc3ea82d89c172b4433b8af49c07165c9294085822a04cc0424df98b1a1644b698fa88f1f3c948d691a7231a438c09594d50c521e3a435c0c510d51d4e00f87529be3504c1814de589924a9a682c1170401340eb18856d2e6534062c28220855715b494f4295803e0a52129c0cb055508c61178231002e094a67fc13310b533f625d893499a724d425f91a29907126c2a14295802e0a52637c2072d892fe62b9828e87870f0c2db48bb840e22ec34c8550974f0234520939b17392e6e35f83f095b71694b0b4aa1809e560254fc4cb2a21279e25a84bf1cd9262e09d929892b337546f284b31bb92556b4a8f06928f37546f1841b1bb124f6233846913bd22a62b2952a90bb12fc25e91548ea7009c0c541978296065a24fc3131c550b6e23389c885635a849cf429bae9615949294297816203da145d2d302a9096601b85832bf1019e033829305621c5c12c927724463eec14d42598562019c149829704b20a2c92e801923a24e0c146428b84b20a5c033829305621c5c8e8829b009208cc2b2828b051a02d4ab34259852e0ac412c806705260b6c8e8925d00320c7c9c182d9051e0b760fe837a85b70a4c033825905620a5cba387170536012416c81fd06b2240a14bc2b104b2019c149804f24a60b6c4c582b100ce0a4c38b804f24ba494c2b2825905b65d2c14b83db02320ecc6f3900a85b7159417795a5110a0b5414782f723810ac6033829304ca098c1ab973b05360a4c03383572e76098c1328259009e08dc2b28297056253da159d57b03ad0ac6ba39580855f0fc427b850485370964157885d093e0b74159912105b643c214bc259052e1d4c49e88a905b6403c14d9120852f0a5c1588faf205e35ac16d902092870fa4091493d9b3a0a6c6b148a9a00a0a6c878485d9b3a0acc692484f8d62397216ece3d05b638ca157c2b1055e34d47398dff1c9e0b6e4ac82dd05b51d4e7d6829b1fa1127e6fc82b31fa1114e056976884b70e5c1cc90f484b3019c149825904b64b241a58fba855b4ae417a425984b2114c4c58453055a019c14991d1093e08bc118801900a6159496e828e893f0ab48e882d100ce0a4c229871704b203fc24f92dd06964a3c36088af07e1127e954834f2595094e2b18252855b0964033829308a6494c93b85630aca0c7cad8834b2382094ca9590b684b3019c149885d0ea60a4c156849f08a6096408d80e501ce52848e8425980ce0a4c965833504b2488c1848717128603fc18f893d056638f47208e331ba6389425f884e8ea7019c149875310bb165c12d83e92bb51d4e15782b1052e019c14982ad093e382c3a980872af646e23a9c25704a25284126856300320d2c8ee449f855a019c149845324a6) (ReplayFast.packedGroup 6 0x3df27bbcfa31f323dda6d2d7051b4a12bc6d64bad8a5a2eb29b5d4b52d520de2525ca4b1dc14d7e8c791990966450a9acc8dd17892ee629b853117714d4eb5494b524093e7625c84ad1f394d46b549549240947b68f687f4a69b1c047c6c74d07153c5620e8f8c92b700f46f7484392b6210a16dc2db2eed256e4ad8f9706363a12724c41d086a4622536d707258a3c542598ef293cf29b4b12808c92b325644f38e491ca14a5602e85a725294d2e2f9864ca67b010401b8d3ea677233410080b100594cb61f48a50a64b112c100488191024bea98fcc790a854c6682990510d0e41321e3c187078d4406874910108364442989cf452623505c82c53078afe4c1616495d0a5cb4b94a2143c781e60f1a974c53b1fc52f66059840c92932f644a452e782ba073c466802c9fe317cc33b8ff097f72ab454a8ab517f6263294ad2950b7d4b96ba887daa5c3056c3b052df809e48f296ad5e1043d4b4e2ca92f6a5a3106483a4961957625844c652cd878a01d2965d4171a954b26033906120860aec70952c19af6352c15c8d20a57f1104a7652b98b36494a955c5930b9543d687a92aaa2af46e49854575870a455c34d8574a54303a4b18413d827a0df2945c13906094a062f7956ca4df4eac9168c7885b711ac16d524d885243c2921c311212948ee84d83111dbd46ce1c1928092b70c64b5a484392b63da240ac815108646ca8f0c46b2d7146ceb599155085e392a743ce872dd9276e22e846b13b53d4e9ff90289cf739ec18c830b216539ee7be830f1ea5147e73d851ea16f46c47b54ded9bda4b02851c1fb03ad420e91d92aa80cb0fbc032486f8c1a3b0242cc31728f501a625d8f4880cb0f94032806906bd047e2b192e0810f1104a67406980d2047c022886f010e045406382ef24862162437c06500d2047c022809905de420c0bd91b310dd3d6e7589053062a40ca602d049062e3d12444d28b1cf121be031804526f256ec43783050ae6159c14892d1057d01a6177811f180a04540438119008a2222032c069023e019408a808705de04cc7d64069823e0194067806888b701049734069823e019408c806907b6019c03b83b306964e821d0c45b166901a60328579023e0454043811906964ee403482ef10b204e41d093bd057e47d44b343a1823e01940438579069601a408a82ef10b204ec09c829306120ccc318822d057a485c1d08e5905de4ee408c83db1eb615ec2e690a3216e4784213906324de40d28f0d03f1f7a3fe4a779084a16f410c21390508743423c926903c852b06041ed84fa80d3019408f8119010e01a4aed856512ce4afc922406985de047c08a804500d2009c09c88572f1e0f9c199406985de047c08c85bd12cd01961f580650696047c022809900c601a403b829508aa4784740406587d6047c022809900c6019403490b70402255c1d04cfd9d62410c829871f20653016602811e99a704cc0b5493587022b42394ccd3126a12f467e42e38e520b8a94ecb132c2628424a3c94712ab255421184351dd54a360338a7ea4e7019ca1e51fbaaa615cc8fd524b9d6a4a34837524382f6492a09cc13d0272080208fc3eb023d490655f95b898330c5c60c48d9a482384c46c905ca483490421884331c41490684584351c393066188903286db490c1b642ab9e7a50f4821411f87ca047c1558a51253a49cc95c9241109e15b42b2931125a20b149c1806729e62a3c53e860f18314a761ed908325420aac94e804925a202642b28063258f1154205529d94a246cc155811f102a242c94e82c52b614a76950811f102a29441ed8067055622bcb7e82c1253a29fa960cf7327f237ba8e8d05914e729cc70c49fb93f62822462d5c3118a474295fc3db0765047e1f283ef023e4ae460852bd88d2300a08fd2a105561ac495e811f2e9e159452894f325a2019c30982c1151d4af695086b10556420c205856514a253cc96880670c260b04ac752b981d6047a956c31b21214a8eb7f8519242d128e28c84a2a3b7476c020803d1b9d4a861f28e5ca53f12aca1e529d86be36fcb344c11982211a42338996a51b0c747a0528b86363d3a944c58529394a1682c8f45210224cc75c4e6d9cda3cf2934cab7131a0b7c54a520b9d720c7484048cfa416269a426c84d119d385e91788c6882f49a470b84171c41385e21784151c2d49a670c9071084641fa20bc41720e90aae1f282aaa147428c83e4849909237ea462d5c32a8212ec8d548afa6e6213a155d25b0556084402488af010e15e493482c3118a0fac72e5269809208cc2b283eb24835e1408f48af863e01241ed908323664aa492080990586018c8fa88af1cb947d6b7e9202a3c3264c8f091f48557496c033834b07de0fac1628e5d29e60aac2bc93b9118e2a3c53e860f0c26306660c9026855756c493496fd05565c9a93fd50d244949e663c949ea487490c99e8e20a487106c921526f91d63fba934d78b26e5496e1f58a50a49b424482788eb1fed490e2118e12a3b3010c8ec524190de56c2918d409245f4dcc358522789564a9a911c1c1200d484675c84bd2101482e59e846d167d480ea4f8c79281147d65638af1271228228f7c66302e25a6a8f2d0531d6212fc82149238ade248a851cff320ca420481c8eb92aae41241cb90a2a3c327ecbc19605131e2a5e16f8a969d035dcc57b49939d02)))) (q (q (ReplayFast.packedGroup 6 0x497c52285892241244e6ad8d9b1ac636742d38912a16f42dc87855b78b024572ad6cd711f660174aa055779b920c6c6a351b1a3623bd2aa0d0431ae2291482754b386ea52aa921cd7d148a42428d8c31b22b942de8778d911f8e11dc8024e89aa8229fa72fd2431ec52b8672f8e892b5a2b82799d6cf1fad3a2e7998f2905923d126a9cd531aad146e8d88e8b216d02de28d80b69c933924211913aa47752cc4054e019c0255da35ac58d0d690d3e9bc81db037a4a2c1a783069e6f35e484796e31e9525062c285810afe3ea21bfc5d506fd0a9eaef82a71e6e577a1d0c94107422d427acc8692c6204f25ead23b1eb22f547b455ab9f423c7418890daab534184849903f0e3e3b02480c90115e1569e4cb85eb1335568e8318fef206a23ac8304fb183fe050c0774fab9f623ef47df88eb1f553fd6826908d211640ec4758ff495332b4c54c82df1321566e8799095062a3b62a65c04f046949364d089af0cc649344ba4a8b95162a342978a929ecf10948304d6f9ece35ba926c9ab299626ba78ccf191c9d35be9268e3e9ac335846b88d7d11d635baaccd021013e393aac6d58d21dd565e1cb8adaa04b44348cc9197219623ac812558f9b1a10c46c4558da2b642bc80f88eb22b1560e218841b1e0536866d58da10846349a93fd27f110555e67a5941720bd55b61858eae8487090c9a3538baada26ba73dce7b271555d6b6f925eaadb019cacc8b56aad35e245a955639bde39a418e8dda98333ac460c8f3caaaf0c3c18d8e92a5974b2c6b95551809a314aaa6c2c72e6555264988520aa8b02345088b13273e2c229d4c23b0a852eb628f8bad27512cae7a2920b262513ae58e8b4116862c3c3cd8b2a834f069c03244a9895213aa9d4d3a9211946ce33b91b2aa832a0c5498a810f362a421e0c01700420f02a9cc395072e449a9acc927043d237646e9358aa6b36f47348103210154a6026816aaa4f3d1482483171d71548626f92a6aa3f140c32a4bbfa0863ac425d904c8fcb160c3f248dd91ba14b45df49f189be0fc24f4d51f13d214d44f8551f8a7614b44f554d782d64f14a6b4bafaa3e2ebc29e8bc4aa3f14dc29d8bb2852f0b4414b55178d9600340414c018a5a14ec60045318a6e14c429e8c1aa0e7019c8395507aa8623ca3f2c0370fc90dfe14e837ea74f0c849d355058d624dda475c2a511d5340e0fe8d02986b085c61a4ffd802e3ff244ec5471139229e1cb88a6800f085400344778c1e11da37bc3150ded44fe1c7913e86ff0c2c1bf410d80ce04327cfc0671f3d14960e68524a9ff17dc2fc86f8a9df471466981de96532c645948a22a9db171c1f885b504d54ea682e8ebd0e3e40ea4d2d3a904d50f061e0944088cb563c4d289ab08ca2ccaa74d3171d012c1e0338b0713620b7c5ac4b5b837e0772594cb5b165257245aa430382ce0574016413d860604f418044a983b606f40e184a8a9b7019cacb8b14a9af04c427d4acf91ea2b3aa6ad37705fd53463418b3d163a4e7c5a04bb9aeea231a5d6cbb9175a2ebaa63d4c708ce11a44d654c7935611ac5a8417da9b2567c0be93789e770c3c79d54bd964e2884b168b529ce747148e68e7303b952e625996ee8c33186482454b78a5a29baa59d62b0ead369695d82d48db3369436c54ab82720bfaa50d52720f152760138143092a1032126c6c126ea0932908d21120f513ce33081732a2e13caa42c32126c551d629c84c48cb7091432d545982ba1d82843cd751e8a4194b2f907c923f41048438ffb123e41daa2bc2692871512e00d8f99a8fa15bca42483f9f3220fc7be85811ef122f645e846708d227d2a20c0ef08a9305676c831d21e5226e82f943d1e95223644d888d18293d1e25a8f4684ff09fc169488d86320c2c446543b81de16f42285439835a019204ac095286f024c0325435806a01f2512ca3d12ee0b7c5125427954e2be416f899aa82b13449f049db93b6278422f8beaa8274d4cb08423b84760c029fed409089d02c6058806d80da03da9fcc95703b54fde824908106323d129f9d775281148ee91d831706163b329f6c35127c75ccc13549ef8d365b2a4e8c9ef13a227229eac4bf20b10b4e28882d293bb277476f9113062a426a338c2050ce140261a8900891f723ec2a64a97952e2b1a4ebc9ef13a327c44e8879b13ad4eee4bc898512f61e6c4c3491d8b4e24723f2c7e51015420e84183f0a7732c5ca4f93749a7300dc0208d389c6f55ec71b81d6a76b0324068802ca5b34b64a4d53b3868250529d8c30d18323cea9d6d25f1a9d4ea69f883f0a4b3095c92c53a78356014cbbf536383565dfa4eec9dd1d9a0c6c86849dd861a0c3c788493d927a277296cc34d27e14786121826aa3874d8c23946bd8d7a520a84cc1fd03ad38de0ae81671c6d37de28882d6982b37dc7be4bd5861a3a12126d49b049a01ac22b489ba5b2470c9c5841d11360c4c84c49df9dda50f474249dda3c2277422e89de917b27c42358c1e81df03bc45e4bd180d61152333cbd117aa199c60a5325aa5a4c929d1d4950356075a44dc89b1c814e860e88200a71f0c5c18c8ef69273006449c4f158c4651d26fbcf151bed4e2e7b19095062643ca9c3d37726ad4dfe874943d1ed13e760bd83489f3320fc2c7858522b504465548aab15622acc29881109eef3ddc7ce8f989f470084a424f99ae56) (q (ReplayFast.packedGroup 6 0x20245464b0b9bee0952570c25d034d293e31f96552c05285601d821e934b00d490f4913862a55aa471d3f117a20952446c06301ed20fe940958880e301c415942f7acba1412038c34b018a045c06582ef2bbe0c2422c8143012603e441f81c123824de417b9567030201c429980672502293c585483f8286024c2bc95df08b24f4436c831f0e2e20fcad492810e5520fe033872b95022a4c5488a8f14fa2a0c546838f0cc62cb4b1d46d9a2ea14ce5408a9113f219c45464527adf641820e6c081252652020a1c143039a250a0a1c1cd0246149c1ab81cd0286024c36c853300a647749e2811b0aca5d3ca4994ee8a6707340a1809306ae1b64915852708b20514abd811b04d620240ee82390a520f741a893ed0a662ca4a68883f297a15b42b7813d0c7e5d3c44646d9839a0bbc71b45339a06046a293c1cd2af60d5c0a18093058a46d416180530a664f14bbf81dd23ea149c2a14533ad0238da287ce23086a418a275c1dd02b6059411741cd8a660734b3080fb04be050c456835705de013407c80cf2a0e03140ea9247186a3eb4181885f08a60dec09b91750b924bdc6fc834909d61b647bb83a107b23f7440f41cd8a66097c0a188ad06ae0bbc026809301f2116408b83df039e080409980cf018a05ec0c0816b1f5a01c4255805b05b2143ca3f8df915c24ddc50a81cc8a67244c1ab82ef0286013406781cf018a0754b3092470242541c42f8861186a0c0c09b837b12625524395825711c60d24299806712cd14ce29983a114291cae1a8872b2b6e2692299d339162a2cfc5a6853316b1244e1ab82ef0286013404980f908b2045c0e782010266033c062817b030205ac7d680710956016c8dc82d904d651fcacf88e323ba4ddc2be8913142a019c6b095752b45353634491ce94ab13841f841cd9cf650f49d641438286250c1a88143039a0d5c06782650b7256541f18d4d00ce45d452a86b112c5353604983a110862ca40468b13162a28442f5924094ab3d1483f9049056e4a12171d4bb05920b8c38541cd87d2050e0e681430245143ea5581c128fe0df20a1c0cf01960d5c0e6814301f6491c0ed8351134a09ac109812110c2598407d850f1a06158c2b7849114a9305660a8f628e5703ec92393ec85d31f6c39582e88317158c2b38df080e301c40c54d1d8c1a32d2648cc9120f9293e5278f4c99233d146ba970b20c92c2e6bc906b00be3cda434c4d907e1124626792f683c3428cb6d90a326f102d61a180b5040107361e9835106ae050c135823901f207840e6957b1a3a48ac08d8d03053220fc248837d276520fe22c80932a891246248884c839b07841a88357028609ac6fa83dd022e073428f94ab10d215bc64841cd907e08e41098459012603e4aa28d4d00ce45d401091b916164fbca7b81cd09560d1c90b4df583c20d441ab814304d609141ee81170472084c6a6851f02723eb26a6c83f022e116404980f92a8a019c58584ab10d614120f0c14303c12c2eabc92cb2dea505cb859054949f35ecb85906c91e354dc30788f089233534a9b8df52bde57dcb48414386ae0acc0278257042240441a89747019e5cec8ee85630aca159cba58f5906f2293c07d9661024221842488142949f12ac07c84591e2628540338a4e942b024c5948a1516122c545858a1115fa2c4c0468513071e198c596c6770bfa151491a4a15870228545968b1b2b922cba527d5a32b863eac5278d60a47f17ac5184f13895603e41e989131e26356c0308d92a0230acc02782570422024c1a89747247e03ecb30812110c2033cb9d91dd0aca159c7ac9010a47f5d1c027821101f24a9c06791dd0aca159cba58f5906f248fc0ed81bf239606f40e1805b094e1ca4a9d80672b5a568cb798ff524860c6c5d7523f8126525468280c503021412248c491247d40461578142931713e44c54bbd8d162ef48494f85a1161a248464d23886a36725fcd4831fb52eb62c3857f21211aae6918f571b19057e25c8f0a8127057c1ae93830d56033c70181ab0a060fa40498121248e57ccb18917507420d645d6884314fd1aae3559638975b248c9e946ab87d2057e049815e8a1f03ec9f143c984ae49da117d0112741057e117835d02be048406780cb0a02140c07480eb0a1e0f2497b85652c62379c3558a91150e2a24546866106b2587453f43c981d603a40738503079215b4b188de70d560d641a98f848a1f03ac07380cf0a064a9c5fc95da845f06ac117415f823655ec07280e702bd08be1ee82b3022e033c065850106ba140c0d2949926f209840de81c32da20d64117835305fe143c5d680672a75380614f8e010636251aaefc0cf056557760fe9734a6735a5c99c559fa956567c2b9828d06f93e1653f8a8715022a34b338a909b6b3e147b94da19b6a3682aecd6370c7e2aeaae7d49f0499570e7fb9091207a417c8478ebf097e23aa78dd5ab0c1e3c6aaddceb1209612d48214f479e8e3cfaabed6292afa2c62a9dc72909d551fea7b84530ae621a2931d47f2a76109c478c8f121c63ea41888f249bf337e4931411182222aba039c21300e600b2adbc56325ed55068b38dbb1f2a5c2c8cd4bf98ac60f221bad45b0afe161c8ad40b5816a0dd45fc928aa3430c548914e7b9b22410c7b18e7b234135866b08d7aa16f516c85b915b0b0e456285bc57f2b6d244eaa090b71226) (ReplayFast.packedGroup 6 0x532c2b1927d24ce0bbc026890703aa073c064945923723f549e28bdf162e433449e8531126a0792298c4730a6240946008c068a6314c49af493588e60de449a853d26bd24d62399025155e300449a47d9a07a423c7fb88eb212109ee3e887d90e261b2c13d8003010538762c2806728ee51225fac06717ea387415c908a9f3b3e741a480cd2b3913ae159957b2b3a13aa009cdf31c5a38f40098e6a90c703a4431504180a22a8a0bcc2ef25ba4acc06881788a5b14b429a8af4a007453c8ae84b71de93f162c6864c9f0f14a43474d6f9ade3e1a7b0c6890e313b5e4c68ab5156e54cc54a4e31801a01e4110493f897e24fa6c7c25d00c933fe033881e911b5204a21948d279e50aca1143d1a0d63d848448fc52006434492190e10b4e0f446c7803520810f46871906b1ec2473401d8e31007e3b5c02190b30002437417790891f8a490c87085a70b0a400c868860d0b7e1f4435491e3241a0b1c1e890bf29be0edc8638441015e22344ab8cfea39b42247e2924321c2169c8358f612006410486850dd812a4372820d04100ce4a24a2450dda0d63d8407c90891f8a490c8708d8f00ba4374b27515180ce042c40f5003a08241ac7b090030df645441ee90b2a0074734863921f21c642247e2871323c652b485f93eb2006002c92051cda0d63d84871858b21123f1420d90b307be43842d3860f2802438c20d90b307be4734870524187aa438290fd0891f8a0b24801921f21c64904870860f21123f142d3906b1ec2162c20d90b3280247368358f6100ce4f248e65241a1123f141ef90b30592400c871841b243d4226820924321c24904871906b1ec2410492190e100ce422485f92851b1e4b0c8689451007e2b8476b52c3a58641ac7b0924321c241040339089217e4a148e65089a586422482083cb21a2042c1e88d8ea58741ac7b09041248643842c280672166210437e87d328864b0c85f5089a11242cc9658d8f07d6434421390e2a59741ac7b0904100ce490c8709089216657bc85f90e32587109c1e990d0a11342241f28d8ea11341ac7b090412486438403395ef21114a4e02f9740a48741041f78d8f248641ac7b080670b220fa41ec90d1217e042cb4352858b0a4b92493c585124e066a940c58500be2692921c3e32165490630790e2a43f47d486351cd87c2363a68ec1051a3943760339040a0d741ac8348d8f21c6473445690e10afe437485995012e7641047e2860f0b4e0174ae8940705921f6480186cb057a50c471850dda1c647347ab84311c62075486e51cda0d641a46c790e3239a013c91d90e10afe487c85995012e7641047e282bd0c1e4c14801523b84ca48f290fd1cd20d641a490f92358286033c93b521fa1c616248e690691b1e41ac90f82571f8a410430795d115420b24801521fa9961594820860f0862106c86e90c727ce48e45f9854115bd41ae83591cd9c623d5c87151778a32527a835d06b21c245dc1f490d0a2ef438c21390b320d60f8c870506ba08241a46c7832b1dae00cc871857f20d642cc1ee90d1116242261e690bea0d74104871860f20d2363c2dc804f0656084421384310836434486e90c7015e41ac1128071015e265c2398af115ee0424225958b04c20604572506b81a6050c4af506984c650e2808c25d287139b6131814292bf019caaa48899cda257c4444719a5060d8c38c874d07113eae71788fd1bc53e8e8478d7b247641b27bbd0891aee48ec8344f59a58649d25fdc0ef2601219e1778866955b18b4194817d2efd0fd65fd8ab307ea2ab27a8d6552b7130569c78c149e6f01744d24f138b164b5273dd34d044539ceb9695831de2107c7754df79d96106c7634ba393160802588c2ef1ce52a1601d80351a41229650882051146227c276866102e62c5423395b916224cacac59323299200a43db8581096e188c0198777088a1b748fe4445825a00cc2d286a90f0e53fc37c948d114a0ff406f844494fb36346bf86891b1d245e2b385631f4651f247ad22d27564d92395c39b122d101e27e908282b308142aa87bb0f3a4ebc40181590cc24c8ca6488f5271a1544ae6807b0b02510c09696be85530634032428b8c4a04ac14541cb82e2072a117c5eb2e3d039e203809302ca039c09982a902d5039e11781fd03fe039c68291c481cf29f40b282ef10c204dc07280e7186a03a40ff8407012604541af8f510692526c9858a550e55218e04980650241101e177832b045e05940b4815b080e3eb406281cf2a860604395c0930a09101e2bc834b2522473416296db10c611c414c872a845f2a1419581d5058a0594542815b045e05a4049832b03aa0bbc28284f903020c842bc834b080d1cae04995130a65101e98f8543292602e420382991bce1caa596c17129892a16049835f012605946fb84dd2efe05ac09980e91ea2141253ec09300ca048a3b1c4cd27890aa6177809300ca0aa41af41dda72613f4a094165808e05940b381dd088f19540a141dd809a011c02982c502360354abd959d10be048c22c922b005e051441f809301f207744048b2d0a5227e45478a7d150a2e8c10288f50ec617f4b068446855305740b388610236073c06282a89c6f138c32a4df789a64f126facfd72ebe3f6a6f8c5d504f50b8e2d7806105c535e68a39135083e450a681c43122ed2f462dd8648969b025498a4b2d858a))) (q (ReplayFast.packedGroup 6 0x32c1908160816702cc077840a82c304d40b594d92a0a03bc0b04375800a088a094c6fb0e021aa43f483bb0aba2062065c0cb0836108c0938e4d07ba23fa093c0cb08361c541f38375024e0754779831721dd049e065841b0e2a10548a2812907d6049a094c06720bd049e1ba858b0196106c38a8da9006a088c38d8415228a0f9c20f81d51de6417c8ad8da9006a1c0c372873f0e061b2c37d803519b63364104887f044221f4006812702521304a1a8793021203f435d487f89561aa41cc818d028e14141e984ed225e017c35383f907691cfe0aa812b215e0c8c6df471b8196106c38a841506ea1c6c779831d0e7e36a487782b7243a1a249a6473f87d6451238dc1d507cd1c561f38375019610549ef83dd233a1c540ea8f0c8e2b1c54380874d063a1c6c887868907151c6e15b910e8e2b1f04033907c8b5b00fc52c93cb2a2e1c0a291c5f32ddd0f9e06584150836107c1f343758196105420d841f06ea0f9e8ca83dd22a50dd6065842308360f9c7bc8e4d00fa0754779407d8196106c2118e4d082a451467b804f00fa36a413181d3035a240a03ecaa1203e029c10690ef009e336c66c83990066148c1ba95151fb2017482f94f905921c6c38a86cb0d6e47ac03e8127025204ac11f823d01fa04240fc85ad0e7d0dd601990ef1542407c152915b06ea1a2443f90af063e43bc8ad831b154253348a684c726a521fe18d812b10fd148e877852306360c348ad8f85215d148e019852300662a8443c8db28a4706345508145009e08449598db309b65444282862b07a6148a6d9d0ef203e0a948ad83750d1253348a684c726d636ccac690af028e21fe312887e9b670c7c9024cf78836108c7268415228a033c08c8da90066024c877804f0422074c68280c5030221e48ad83750d120c6ca66914d19eb131c2824879a5720d5ca6043e7819610541ee96c71f25053e184927c8197032c72d8f5d1c91032e065818d1eba44ec218918303aa3c140209105029e3e2415b8859062e1c0c372976b02a205348c584ab096a04941f3414f831a44ec0ea8f050b1221e48c584db0b36053c9f0917e90f344140ea8f050b1212fc18d890487cf45fc315943281973d7489d8431230644140658e7b03aa3c142c483e72316136c67a84b522fe33dc7c482b710b21bec354850522f20fac6d984ed09ee457c02f887899ef136c315951099eb45e48c183eb1b66136c2829183008233d426d949299eb13b48bc84f722be017c1d387570d5221e645083b487cf3d7489d8431230639ec88280cb03aa3c140208589017a33d467b84bf06361a24a6688fd22fe430c263862f1e7203544f18a65180e080c2a788790f6e063c22d81290d75032e7ae913b1cf645e4218918303aa3c140208589022e0314065826105de44140c083e723160c6c34494cd11fa45fc86184c70c5e3ce27c2c4db0b3654ba7aece7b07ba45e273dce7b1eba10ac26c91829cf73d7422c88ff0856460c9ef918b0b0e0754782910506361a249538f89007e0adc73d4f3993160982792c31d0b0e188c25b90d70f221e1c38287f726961f0247fc8ff085e3ce247fc8ff1cc9008e00f80229a93218c9774d038b06510a0bec4271a0505860b0817c852f14e46a4406b80d60a5a791c3992a71094e1d289668427084c1294f11808a50ea77fc04d25cd085610a933a8047008c7fe4b5b85de2d6a1c1c3831fe13bde8f694ce8507033c1414ec3817a21c26a4c20525f530062818b0e97a7109c2128411230915be2b785630cad2f3601a803f1a852ef6094945d12552a5e54b8f930b063dca54bc5850b2245122dad3470b6a4dca523d3e70a3215cc860813b094d27a64f48f111e4a291c2138ef693d30fac6a483d31dfe27a47928a471dee3b0c529c0370c1e57dc95f89a4948f0f8c52383e51a91291e7618a530216291a529cf231e4a294c307857f05d2510a529c3cd1dfd291e1ee8f1093d30fa479149d7808616140339358934b160cb94948c903f017c01a89a5043e207c5e682030df650a4baa49358b4e017401a94a30df6478c12086fd0fa61c0c3658585250e02040f88f36920f017c9fa93ce91ff108c8bc406f80d601bc1304523830213ea0b1c4dd24e2058c27184e109fa23cc0e7955103fe52940268145068a0d4447685228daf06845494523910a56c40d08af511fe2bea0d0d319177a3e120cac43125a104761958aa1023a06540d09550832b047493b82d30a4613f408e9277009a0d440e78195040214c63a980d28a47013449c8cd32836141407b83bd29ad0b4e12b82d4832b04740ff9550823b0134298822506ba07543b18531044a0d4471b82bd0a6208949c382bd06f20474255853106ba08a411282ef009a02f40a281cf01920b4c93892e728b222b41a885b70c62148c2bd85df07e624c40779441040211640b6819511ba3fd451280292d5627220cac90713d2275c5238b73126a080c06d810f0dae06524ebc029131f14eca5b493596e60b7c5e949079fea241c5b98bd305be275a483d2ed0a9a4eec3dc8773087a241c53c8a5314ee0e04b1a490785be48fa08ec53106ba089415e804d2a524f14a0d81cf0262095c16a963d05ee0472291c1d50a450b4e0ea804d28b249c41694531865607960d581e506bd0c9654b898e83cb0bbc0f282bd009a03240bd834926ee0c920f2c2bd0356) (q (ReplayFast.packedGroup 6 0x3ec422a401d803a10d40af429b89da5092043c0870d61057e195831f02be374419689e90f821a2414d830906fe37342ea836311fd0dfe195831f02be374400e83a506fe124c19689e90f821a24a4f83ad12b212e428c8dde875b141c4f48587061219343fb878728d2377428c84311bbd00761bf849302be0cb419589e90f821a2418f8309075a37546e884611b9a0f041e583e10d624a9c6eb8d1b08820f7c255805f003a37821e0c3ad0656057c6ea832d13d21f0418f8dd108c20f046e643ad892616d402b859d075a057c19581de8b6b0cac2da842f1dd916d619585b51de641a46a08eb324420f4c77445b5865610bc1f48eec8783124c083c5dd254e015c18f832b042202e4358949f240647d42da83c126e6041c12b80732b6652721bfc15f065a0cac4f4831f0c4a0dfa249c15f0656251c0af832b0926105421183dd1bb5124e195815f1bb210dc95384d91e05118691388ea86ff3d5c6e8415f865a0cac4f487c10d120a6c18f830902be124c394859d2e22372c20284ab06fe11847658ecf0ba6188c39a472982be0cb419589e90f820a6c18f83090e5215ec6fb87a90baa0d8c34488ff892a1d241c347a99d46106c74f472982be0cb419589e90f821a2414d831f019637dc39482bd154239b454947298c4a1a242c383090e523bac74f920106c612543a287df0fee2f44b9c47298612106c75185d5092a1f7ca4b9738892b1c4c39684948af7099492b44958c4a519a249c32d02be0cac4f487c105360c7c1848e730b3a4a9c255840506fe1184765841f1da11186344862511d61cd42e98ea2880b2a84736925486ff0dfc3078611080a23ac76683df1da5101675283df1d55057e196832b13d21f04344831f080a4a9c67b84930f5211842bd872926d65bfc0af86110929057e0af8eec892b2f941b1849488c3101423087e78a32150a230c31f19ee1ea42498405254e0cb419589e90f821a2414d83090fce17544758363242e118478484271ddd11864f4858708c2538430893db0e5d1f9e9538e9f084e3a923d4c32d065627a42498625041e0c7c67b8405254e0fcc3e086890536161c18487e70a5223fc475864d1d3e1fdc1ca872d0f0e291c75394e12bea51a49e3850726e2494491c87a90892173439d8ea10df216bc9ce48ff86560cb414d87c1080a0c7c67b84930fce27a447f84b314da291c7534a6d865a0cac4f488ff09660e54057829b0f82101418f8cf709261f9c312820f254e013c10885d514da4f9c28c8573218250942538181027e0802536c32d065627a43e086890536161c75d83d31df60fa453685a50c1e484a47fc32b065a0a6c3e08405063e33dc24987e7254e27a42c383091d3e17541b183d3148e3ba4777965b0b4a0fa453647e7a54e27a4344857b0e524dac3f38ef11d3e0d8c29b8be28fcf12e475483631662089456b457b91d6125675484311d3d124e20292a706560c7c763849308623b42249c32b065a0c7c20292a71d8e124c24a8eaf19ee3a6c2ea820d072a15ec5238ece8af70c7c195832d13d21f04344829b0b0e0c2410886232dde1cd43fb860f0df23b4c2cf82650b2e4e0c491857a892b27a45f984b9148e3b42249d2a71d8e109c766440589561f0414d832d065627a418f830919ee124c1bf849511d61014755861107d23a9224ac32b063e124c76983e91d9a0f8c24a4493863e33dc25587c1065a0cac4f4849306ff0dfc7574495884e3b1a249c31f19ee12ac196832b13d21f04344829b0612183c2028e9b0baa5ce439a87df0fce188c38991e30eba3b3c0058e932022132469e880b1d8d101625580af009e1a242c382110c4a23ac32687350fee173435487872472491428394691d4e146428e8493092a3aa401684310856016c74f8ea50b3a0f2c202940d1d411f0614d832d065627a418f83091d8a18943e088ff1dba2f347718bc31db2167497c84ab18f23ac430787350d0e136477047358b0e1cd43264cf7857a177493c952a97873b14312820f178631e62e685d524723a7463c82bd2a552f0e5e18cd9884e3b7a5e1c3950b0e3ac430783d31db616945e18d02979b0cac1f18ed91253109c1f48ede91ff0cac47f83dd082a3b7a47fc41b1db121fe131806490fb0e5c49447c1865621f43e08ed890fb0cac6e980570b3a108c76e83ad086e3b821d6c4d907591f0619584351ba50a6e195806705363ac238bc64d25ae202a14dc29310fa1c5c196832b13d20aec3e080671b9e3acc14d8e0324a63afc2b1887f287234ea43fc2c700ce161c2f795d108623a4475e82d12b66098243ec32d06560aec3e0806704c6373c0a18aa08f83019c19587939d620a9474c473f9b220a946b2471b9a8e36346e4871f1b55078684c81e08e2b2f3474280331aa90f9e13694b486ff23ac74c42a78fd2205a143c341050d004e0098df3254e1364737842b07ba3992009c0cb07ba39942158e6f002639ac0b0cee7099e4bdc00c801b23f5004e0b08de107ba39942158e6f01960a9c73a859909ca11d401f858b04320f3471e952f1c5a004c1bf836124623822153c1611bc200fc10c80cb063a3c94283949f054e1f04a43870282c30f74732842b1cde032c02a84e725fa3b9c735816107cd148e2c587910f0e1c143fb852304450f9e7168e3d06fe382490186b107770f349b9437f8b160dfa0b0c56b0ace) (ReplayFast.packedGroup 6 0x35a42158d6680fb0cb403e415f80720a2a03ec37f0809003e834801d063e0cb4184800f04ca01f413c8a7d07c60f446c08041097e1aac119839d0836057c2d48d8284f3003c1f18279063e40d413c83b9063e429419683d100fa4254007859704ca1a942bd8fff0baa019c2d597390c2250622d5c7df23c616ac95d8fc08b57017c2d794ba84f3007418f832d07a201f4007830904f2193c1ec8caf196212fc0198587074e1d5c35485b9212e017c1da93cd0c0615742d5864b0cfe08ca327c01d063e0cb41e884bf006601f42c383a70eae1e1c13c894d0d52003c13283090d1208cc2ae83b9279a42e421a8e29083610c485a90bb0b534e0c9f343b987b2003a13cc01d006601f400785b9063e0cb41e8830904f20c7c03e800f084e0fa484d42798b0e12fc48283a70ebe1b9c8fe86890c9e19849be879928e101f600785b9063e0cb41e89069003a0c248508d8d197232ec01983e307b242c485e858d097e0e9c02f87570d5216a41dc84ed00fa013c71782790866436a2d4c4bf0aba16ac2d4864b04661a04a39407d863e0c2400e832d07a2003c85090691b1a00cc1f190b104ca4974149807d21b609e625f80330b1a0e9c3af86e723fa241486a818d19e901f625f858d074e1d7c3a8868b0715003e18f832d20d20074184800f00fa437c6c696c721620f442c084bf10161d5c3af86e704f2435435484c7159e14140c6890484f300cc8fe407d801e5b1c18f832d04f2003c3569069003a0c2438b8d8b215e00cc03e84351c5901f61e886890b0e01f439a94cd21a51c5e18f832d04f2003c3569069003a0c2438b86ab1b0201041e886890b0e106c6c18735299a361a39ac4c7148d1c5e18f832d07a209e43448587001e1ab4834801d06560c2438b8071114240d4307873521561a94263860f1542291c90085f50fc21f4c1e9944321491cd64508689096e188c99f87351c4e17545508ffe91430a9415d8fff1542389a38bc7170d5a41a4196832b00e11c5e13c831f065a0f4400e84bf00660c242c383a70eb21f4c34487170aba501c356831f065a0f4400e84bf00660e9c3ab86a907a640dc450948c84f3003c356831f065a0f44834801d213e35fcb6382790b4a0f4c84b4279a12a12fc01990a10b0e0e9c3ac87d3280e40ca007c6ad063e003c850909d07ba10c484a400f863e0cb41e8800f0d161a2486d400f8d5a0c2418f801d20d20cb41e88b3106560f74007815fab1e3602007c3dd0b0200cc5b1885d21b642c4219841902be0e9c7d590c50abe157422d87570eb233dc007800d0e261f4c81f900100ce09e4aaf8a4496c70f745b184bd083e10c435290a719ee40d47ff80670c1e1754b9c87350fc215743e9940696c72d8c1ee90ac96c700cc2c084bf0e2e0e9c2ae87590fa6501c81d4b31a1b2437c6c585870066540c8698de5086242ba356c32d063e007483486ad07a22cc45b1909b085642725b1c32d063e007483486ad07a22cc45b18bc31bca161c5e690d91b1633c48694bcd865a0c7c00e90690d5a0f445988b63178637941e68587179a362486590bb006622c481d4bcd863e0cb41e8801d20d21ab459885870856361467890c8978742b421590a896c710c421390ca9663437c8508d8d219e436c2c080332a0643546f2842521611ab618f8b310d5a5b1c85846ad96620c7c19683d120d20074b6390af212a1ab41f84b31863e0cb41e8801d097e01041d2906906120fc449f875f0dce47f459884f70f0629b45b190df1b1a40fc3f28fc296c70f4425f83a500fa2d8c2138d8496c70e944b384270fca3c9a598d0d5084e43223c1c4c70946009c3c14acf89da13dc9e790bc8d5b16048548d81206a46ec019810b0d5a32d416392d91f812b36a32891294db095c87a46c184ae1b024a3c8b120a523fea9a81050216388a454cd8d1b3a35ac312828b0c9a3cd48fc47c1854a0d8c0538df08f5336646bf8d710d0e189403387348e8b439491090428e53446c8d5868923511ad6343828a8b6b189497845319ede4ac2249c5870b1a43c21a3d131202a3d8472141bd837a14741a391ca88c300e4095862506c649b40aa43ad825600e49418b6302a90d6ead190428133025404c434d9b3e364438f8d7e84671ad417a41cd80be07320afc581075900761959069003a351c1a68ef5006e057c79082331e1e0cb44f485811d8256fc08588b1196a3bf474b825706961b021a6c01d065608cc78790691a8e057c76095bf02165b1c195801d1dca0cb44f48f1d0d1627d47368af884670f7422c8461065600740af8f211dca0c7c76a832d13d23bd41198293044a0af47568363069a3c1c1bc835b159a140c27e8ad1159e27fa1adc4ab096612e478b8a471e390d36756836313d2160431287450b4a0f4c77e4233865641a400e8d471dea057c196807108c2013c4f48f2104660d341ad82571d823a5c3f284b31e2e314c27c853084671184196832b003a057c8348071009e351c79082330ac63b040338a9109263a5cad98c52892727a40338ef50fca18fc5494461865a0cac00e815f1e4241a46a38de31d82040c230807107a63bf402f92930d861aa4a05847288c3019c09195bf078326b41128996875b1a2c25c871686ff0af4454415f84ca0074195831f04220f641f18ef507d23c3c2088429084a3c1c6f18f1d009e4e0c922952d27ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c8cf834d231a0de4b63841122b90de61a6832d00ae467c0278003001e0c7c1958309235a10948e9915d080a4a9cb86903109560d8c3c7434d865a015c8cf80012126042c001800f063e33dc8188363015e0de41a6826507b226449c183b308150d361968057233e0004849810b2d6e27647368ad280af0dfc02b801d001e04ac196832b0612418c2c48431211a0d3422d84ab242e106c21a9077148e388a1a6c05706fe0cb41a6906286ff015c19696c707ba42342159080869b109c8404277883641da02bd06904ee09942cb805707d2219caed405780ae09dc13295a684ef015c0019069065a0cac13b96c707ba0d3407d81da869b0d348d5919d0d1a22f21a6c067071109de13b805700ce0074007812b065a0cac18490b7069a0dfc1c4c60f07810dfe8ad80cb0862109c8d5919d0e6a469422d434d865a09dc73680cf107d0b2e736895e84ef015c000801d065a0cac13d8277065a0f4caa5427bad8e077a13bc03304ee10d48ad9221226509de73a95f71ca9015e0018001001e0074196810b0206015c13d8e511cd216241f48e750c1e0a7c1e98e5504ee2694bb18e0c84f709ec02b800102160074007812b065a0c241f4914924c2106c8be845b095612ec25a91990fce464a13dc0570002042c00e800f02560cb41958309216e09ec8ce915b0836462c22d84ab118a291c8d2427b80020cb402b90b701f22a840858003003a003c0959069063e0c24165902320520f4c529827a8597183c85b80f91542013c085812b06120d8c13b827b07a6452420d917d015e034c112837915a509ee1f891330862106c8b791630e6a116c25a916a84ef17541b1860f01fa0424085806700660e5c02f94430fa209ec38986a92272063c3e08277291a0e44165848080af00040859069063e0cb402b859d07c60f74b8683cd233a0d348c9839322d215fc3079443080a0e6c2d28f530fa10d36085953480070d34001832d224a43cc2c4801d001e04ac1958309084e10d4218841b2226390488f91090e6a4ac422d434d865a000c89283cd069a15fc1f19122869b0cb400190ff00020cb4001801d00660f8c1ee9123128e444a13cc3e926e5000e0008003069a09e421a80bd1ade0dfc87783d30e890dfe001834d017a0fa46b7427984f20d36001834d2d8e0f7488e842d22210d361ee8587254e12ac00e80010066003c184834d2d8e1ad4886434d885e000e000801d00060d34828837f07c644821bfc0330b020f741e69111116243f21a6c00304f309e4878425b962e4912001c37f069a000c2ea82790b0e003c312801d000200cc095820f20d20cb4184825b0712533414584ab097a4a9c877839d21d90e26184832d003a41a400780010066000c2ea834d06fe096c13c85870c4a04ac1078687079a43bc87490ed0c1a0e2425b839da1d613dc3c190e714da0a347e34389803a0004019800f02560c249788155066a1b7c36087d32b423f1a12dc5870c4a04ac10783f1254e5b1c255828b02aa1a1c39486dd04b64f9487c437f87c60dfa12dc3970736096c87c816121ed0dfe2cb8265069a000c13c800107b243a4821810b0c22439423c92bb1f8d0d361f483dd0b0e000c2ea8279001e1894877800f041e410c30783d32b2e4392146c399014e2f1a13cc00f020f1c7c00e4003801e007438f8587003a0004019800f02560c24001828b02aa1a1c36e872d12260d84083827900fa5b1c71d4279ad8e4032083ce3300fa4012001c01d065a0cac25584bd096e4a9c5258e33200a43ac2028aa1057a15942b392a11e7100068348001063e0cb4195871b2d8e41a40008d9d065a3724007801d063e0cac1848dc3097a1a2c38d859d0006101469a815f0b0210b46e383df1b75000e8348d9d065a3724007801d063e0c246b588a906c616045668dc7052623a2000c00f20d2007418f832d061200046cf86250b0e000c95384ab020e366434388190fee1cb4489836104f201f46b18d710baa1ea4308860f1b2e0f7c6cd427982be3492083d6c700070cb48348001003a0c7c1a64001801e41a400e8309020e000c31285870d1208cc13c80011a4e0aec0af8719097a35946d391771b41000634485870c4a4a9cb8884ab11d619340af828b0fee347c69880010856107c3548d2d1a560f7c1e586b11a66502c6944233808212fc119427980061a240079069003a0c2438f8279051a359439f82f386c62b32146c32d080a0af40568aa10aca15e414642799bca041a001c107003a003c0959069065a0c2413c837f05e616749539711080a12ac6be8dc51ada019c34683890e921d3c38986e51be2000c0aa42f39b5a1624095830908b612ac25d8dc5084e106c6de8a471b6d09e669b82792e2210d46d642799a6e10dc6e24107803a003c0959069063e0cb41958309073a09e40838dc105e634dc01c83ad02aa35b436e878728d210d42838dad293e5b1c6db84211b890bce834832d003a003c18f830906fe0bcc6b6840519ee16746db841b1b590bce09582f30e661b9415285d527b205521bfc00f20d20cb41b0836300fa35b2083c32b065a41a413c800f003a0c242c3868902be041a13cc4ab254e3512083c6890b0e0cb4834831f073a003c00e830911d619343fb87fb0e5a1e1c3ae8913127e0d8413c8d271a5e347cb6383dd28d2041cbc84279a0d201f46b296c707ba) (ReplayFast.packedGroup 6 0x167c16582f31c8e3f748948fd7084605341db8397066e064406f848085e718442178e128597495c80c86111fdd0a2e13d87f706120074007800300ae01f4132859702be0044000858700660e4c312820f29fe0e6c1ec828a84f70c2400e800f0006015c03e82650b2e057c00880010b0e1a2401983930b721894095820f23fe193432484ab097e4a9c2e593832576167c2d8828b063e0fa4165827b0b9e18242fd8fdd114e44a2165c58706ce174437b427b8516161c312820f0596548c39885610ba60bcc13d431f87d220ea179c05f041e0b2ca9187330ece1adc1db93cd01361104330840b199e51ca165c38f2b0d0a2e1cb839904f709ec80a40118b0e0a941b185d512261cbc8ef8df10022172c2cf86f682bf015c001800f0612057c15285d5092a0e720afc309003a003c02b80030d1218940de823302bd06f61f1807c82bf06f40af427ba25a449c8bb912a837b01f42bd831f07b20fa472e88af2405057e184801d001e000c02b86890b0e09ec702933f0846057c80d901709560cac0de427b8002000c02b868900fa099470180cf04f60fa480c427b9fde042c4cd407d801e015c001801d000200cc184827b0b0e1a2403e828a83c3024c504407d86fe007402b8347061200040078625000609ec344823300660e4c179901d06fe0d1c00e8057096e0c24000800f0c4a000c13d868900fa08cc80d84ab0b0e078410782cb044a033c7f7860f132e042c80c83d3148e4054791920115b50b2e1bf8347003a015c25b8309001e1894001827b0d1201f4119901b09560784027832d075a07fc62982cb1fdd0eb60f081d304c2526427c850485e71a2415282f286ff09ec0f0832d15420af4736883e80fb0dfc03e43938d12161c25e828a86ff000c02b827b0d12003c312801d061208ca03ec3470006015c13d800f003a0c2403e905f12261cbc3a5868900ce0e1a03ec34703c2000c007836106c601f480f43478006015c13d86890b0e003c00e800100660c2495384ab051509ee0f0804f00ae000c00e80010066003c19683470b3a101413d8363205e1604b86837f2a0640aa13dc347254e12ac007805704f600721c4c6e502a90dfeb6383dd079a422c8cb88b122d90d1e1a38107801e041c02b4347865a42dc0f0800f00ae1894107801d065645641c489130e661cc41c9885d20060d1c1bf80af069a554c89885cd0b4a0e5c2b0437f803a0004019800f0256083c89e83990d6e017402f8fdb06fe44c21a3c32b065a400c02b801d10ba003c1c489130e661d9c000801103a60d1c89885a5291a1bdc2e6840127ce44f21a3c31f069a44f4053837b068d0e4e00e8057001e07841c4827b92261cb4000830904f50e26001800f06c20d8c1a3c07d204109ee019812b0dba05520f0c00f00ae1894001801d000200cc095820f065a0c2413d90b703c20e241a39159075a11840aa90210dba1aa41c99131072e017c2d2948d2afe1be422084010d6244f21c9c01d000200cc184800f0256055436f86c500ae16d419a83930d82451c7ed810500ba02021d6c1e106120074007800100ae09ec19690b7068e0cac80183b9226213dc1d643b9861242dc1c4834710ba400c1dc9159006604ac1078397120e13b41d643b9ab3202848bb913c875b12ac42e93a30a090e4e00e800300ae0004019800f0256083c18484610b6a055481083350dc64fac360913d1fb60e64050805d0d650d1e0958346871304ac7278347897e116a0f0c00300ae1a24196827b216e003c00e832b061207841a382bb02be1c6421188fd258a231480f917722750d1e3448625046639320f0c00300ae1a24196827b216e003c3128001003a0c240f083470466381478c82f2868f1a24019812b05764cfc0af871911fa12ac25e901b203a0d1c2119016868f18941078519069a0d1c1c484ed09461284013857308190e262d28397120e4f3c04d91f712da10321a6c4f70f05078600180570d120cb413d90b70002003c834801d06560c241a682bb02be2b341b081e1251e527c11283892545078613d834d0006015c344800f003a23f415d800120d20784424825706da0e263078103132e219c54741e184f60cb485b800300ae1a241a682bb07120c2400e800f159a0d8447e8625000200cc095820f00ba169ca9e82c703c222641c9809b01420a4482b85cd0c1e1be41cec7df2e710e4e02e8bc70d5e174c36890570206030a0f0c32b044a07821c4c30900063e34386434d8006015c196827b216e003c312801d0002083c1958309069a12f425f89591c9645dc72283990ba60e243e387e325925ce43078e12871316942d38e431bf60dfe27b83d314d90d363448033051509ee195827a80af0cb41a6832b03be5b1c1bb8057065a0d3419581df2d8e457400e800f02560c2485b845b095612d48d3829f037b06f40eb437787d2552a1a6c0570006000400e800f0256083c18f832d06120d341ee837f154240c41bb83630712089484983e922ba0e5422c8033235e42dc22d8ad5132212ac25a84bb07a604248d391ad22e6291c568918d2b16029c4834389865a015c1bf8aa120620d341ee804f003a0004019800f02560c2455180d3231a02a41c4825704ca424c7f591af00ba24721c4d15d1c06494c85b856708b612ac25a84bb234e3ce48d6437f869a0cb4834832b06f30fa4038434d865a)) (q (ReplayFast.packedGroup 6 0x536149917501d2231c0338117029a3d147a684151e85053603381af022a05346bd82b71ae106be2c58585211d05361499175254215b4033811501d2045c0d781bd029a017c02e906d1f7a40246a4414d822e019c8ba81af037a41fc01a80f90102053436141bd80ce045c15b9049056e00d4149806701d203940fe80f90c1a32d47979769208a33047d941af80ce423c15b904e829b1aa4149917501d2231c033811712ce053483a944702bf0f34836414d852603a44638067056e1054823409f813e241a084c5d90519041e18e85ac820b198c33541018c564ad206fd3fb2799030e27b943e811f18bca84407f80023eea02bc0671f2e467c6de919d22d2183c942404981de1142017ce21020a41fa00ec4e90ca9004600e9377003a408401790f10002012493b8e4f05460042024c02f020e42c4047915d000248148a78623001e42dc06f801d2042456414980111c9e418402785ed1fb6169c1648a950e3a5bf489e4011803a40848788001001e00bc02b80df020e42c4902808f15560da48ae914f0c463bd40969003041a456404f80392ab2004436e86e100b6478c3c386d10912030c07c80d9009236ac080807f0dd22aa2024c0490cf1041e06f801d204200bc878800106c62aaa047c001011d037e02b8ef5005e43c4000830d236242c4047c9150036296a03fc33506822fe202bc02f0002559400e82c3019e079200ec02f21e2003c8ac80011232393c02b913d017201fc6d5801d00a62edc2b391d320c2040c06f830f2162245c0478c351fb60cd402d85a7048257b438740df81ce263200ec07f005e000448c80df1b56007472740df9dea0004878831b061a46c48e9951d216101fe017943880af00bc00089191c9e50e46d58031001e4184964810300ae1b3c36287270102017402f8fdb2262526c16382e707a6570202bce4f020600c405080c2805f003c8ac825704c63f6c6d5805d0b4e015c019807f005e0b1ca7e402f805e408403f82631b56015c019800f22b2095c7ed85a700ba418403390f10002246c72780810d861b2436391e30dc61b449b380c3066a028489e8bb923ea527c114922d11ea453caac915d0177136ca97402f80fe098c6d580570066003c8ac82571fb60174017906080ff015c0a2800f22b2095c7ed82631b564184878800101f2040c727807f22ba46c485b80df1236408434a91e30d8602ea06fc0df1542408206fc26d05a902ee0818e4f1236408408591470066019c16486950e1e1c2c8f183d30dca1d9c8ef87d1226247f43ff888c80ff098c6d590610206393c08580fd0212015c12b8fdb00ba019c8788cdf19ba003c8ac800112a2408416486950e1e1c2c36591df0ffe01fc1b480a304e901fe0198083031e1bcc3ba843a80af3bd402b807d800238da02bc2631b56418477a8e6d023a393c081915d21e2000402b90b1061e273c345835106ba26fc4bb8b2d1391015e1318dab1cda0474727803120c2040c02b82c3001e42dc8ae805322b243c4000807d039a44c49d3813513ee1a2c8aa81d10a82233410a949f186a07fc1a180bb05fd01f602b8e6d023a0b0c13682631b5641847278103001e42dc8ae805322b2095c7ed85a700ba082c8788cdf19ba000433481ab0ec64e9c8a784dd0736188c8aa95470d1657b44f5870f0dea142c28494dd0c02176c3e74057a0c2019c1318dab00024cbca1791d31cda04747278103133e26bc32089b0805f55cc34a400f80ae003c000826524fa43c496f8e4f04ce36ac45691b1003b01fc8304011a29e400c1cd812d2afd003e0008267002235ec13292df001e22b46ce801d1b9255dc25f802f0566426416c9268805f003c000923b005e005c133883912220cd42da8d8c803b000413292df0022099c69a865509b610cc6e14011803a237c1ec80012476005c00d8265003a3e64b70800f25be49f400891251c7e124c82884bf0206497a008c00104ca4b7c93e83770002099c13292df2476003c00b801b003a3e64456858d097e0c6c03e8429002201fe08182b3131901f66ff8e2123460fa4733401d80ae000413292df001e01f42cb92bb003901f6717871f1ced00761ec96e10002099496f8fbb001e49f445682c32b52040c00e91f5053d00762c684bf24bd003e007800104ce22b46a3826525be378c93e923b002e3b04081801c80af099400092e2803b3bd44aa84290d623c3c22093eb1dfa007474b827926150076a6794f5252500461f4907e801f000413292df05863eea001c1030216399a000c107002201f400081bd02bd000600083e900f90006000805f0006015c06f8681020e004403e801d0066003c03f8191031e05341f1914702160a2c7ed94a9067216bc04086c30d52478c39694cf047e244c1b281ae851701f413dc59704ca4aea0a6c3e320c101fe008807d00ae000c00e80010066003c0958309029a1b7436f872d0d8a244c03f836304f641fc7fc81050af6388213dc01100fa0004081810b204e15ec73340df837a041c008906100fa099402b8003003a000400790690612037c2bd8e4f0206250c4cd415f87b244c206fd02106c62b3414982a31c063c62008c00f00ae1894001801d06121a240de8233001e000c00e805704f61fdc396891306ca24ec1c787fb0dca1aa4184807d04ca165c0af8011000200cc095820f05160f641f485cb2576) (q (ReplayFast.packedGroup 6 0x20a4108883b00a2152c2a385490a8a058426784910ad62fa45ff8bfd09362fea108c12904ce209c2748829042220ac2d4846f104516a602197570a460c642f44211825213a4414882704ce084441a803708de30bc411446f83aa20f42f4868911fa20b4263973d0b5508462748829042204a4133882708de20f42d4882303a648cc2f4868911fa20b40a085bd0b57106c41245a9aeae1e1c3fb857ba3fe17a2237c4e91052025408e4129904e20c40948431107504a6418857b104e099c27488290a961524028846f107a16a495392f71056165418e883307ca0f3441a88052ede017c09445a987c60f9441985470a9220d426483cd10463c54402446f906215ec413826707c6138441985a908de208a2d4c5492eae1e241f291f7106a0f349e788048af7209c13384ab095e12e425e8823107620f4237d2a7105611bc1f2883488df0f8c419803508de159c1e6929b100a14049f485c30ed20c244f244e989d2209c21a883b086e20c41f183e52d8e20cc41a882b079a0ae4bb888048a17152c2a495f089d313a41ee83e907a60fac66f8ccd19b630c49108ca085730ae49e444e98a160f4c2748267083a00f421a8cf919da122425584b90fce3442285c3e9086a3452274c267007a30bc21a8d0a89470fac61844a187d630e2244c2f508f348549f443b58e0a1eca150c4b9097e31ca133cd1904ce204415083d7187d0a86408826707963384150843518b90a864088267054233ec1e5847919c10a86133881108360f2c670426799de099c61f83eb1021099e1508c8b091231741da841b04ce33ea1dac54b0a92017c1da86a90fa2204467083df1a2e1694a038cac8913204421a8ce107be345c9108cac85430a8465643e18a961524ba942a190220f8467082a10b1612241e98cee8927019c10f43e1854200d42c583e10df6124c10f43e190220f7c68b854b0d5252341e58cee854330fc1508c5d07ca10d467042a190220a841f08ce08543011440881190542106c67d84311a26075439a8ccb13d2343442c84b50df61e1cbac42a185260a84ac08c9c8927019c656448980ce010c2a5854900be087ca8683b48903183c4eb4267902210c46898479187e046408e89e90e6a010468684b5025a5d643c8878d0dce1d6c0aa955b0612099c68b44798862344c2c48037102207544f487351a1a12d4bac878d28bd11de075886b24c90dfe1bf8df488c3461c58a85f3179110ee04980650791108602f9150882b032c8cd4405844a0afa200cf0d23363e4c2c5803f23e2088a1eacb7b153a0f541ae8a2887ab0eb44da8a9d16fa2de4236835706a22d7cae48b668793048c0a68120877300b424d8bde8493092496643ad875a0ee454e8095088d0ee61d683b887830f4cb8743b981d2024c04a844706be0b64074811b088e0d14124824b2cfa084a1dbcbb129d630221d6c57906ae2a721ced48d00be35621c9d525006a50b21bfc37f085210d47f2437f9bfe109c6fe40b783fa115405b41fb83f6068c4814377839e23347c5436985d618cc0a2825886cb019407382b2868f19a47f143439cf23ad475f8d3b035e207a19cd67905210cdea4d83b286674144196ce11065710d482140f7a83603dc669431f861a0c3c4f44085810a50da13fc01904fd0bce175863304b10ba6068885684ff009c13f42e78cb6221216ed26b0d210b2e049926885470cd4916429f800249f2146c62b153d0a2e0d58762851350249f982d104f304cc3b0425b8002095c48b823482fb05f48bd8419232d09660008332819b4dcc463844e80e701cc76c828b019a3b7c0398278819b3ac4772860f0afe01cc76c80cd1a7e042c1e68edb05d25132066c07307ca3b62039cee519b201cc1f58d3e818f1f44005c71323c6002a039c0cd1cfa3b942c480731d62031c77184350c1e374c218841b15423b8476e8e9d00024c1474a806f04ae0946a6585630aca096c12840cd819a019c75840cd818e3b8c77293c90daa0a8a039c073051a3b641448ee5019a34fcb788cd8819b0a24039828d1db239f47728589052603e42138edf019a3b8cb43829e819b0a3476c8289052601cc73e8ee5084e3b7c15f80f92bde3b6c20d93eb1db901ce1468ed901f23b940668ee31d62183c03982591a7d01ce03980931cda0192039c073019a3b8a14fc3d51db503361468ed9018f24a47724073851a3b6414480f91dca0bbc9de8d3f267a0a7c6e980cd018e0af47588e9d2bee11dc20d84271db63a5476e8edf00e625742249251022e0604990425984b20a8e2138edb07a63b7a14fcee5051a10d476c428b87c63b8a144ceb101f23b9417780951a7e0a2c1448e7d051a3b64218841b086a3b8476e8dd3015e013c0e98d0503020a7c03f8ee2853f00dc77285890c1e57dc65a8edb12ba3a52146c09507ba0a2a144c0f900ee0a24145cee51dbe048cb3080fb082a109c76e8ed910be22aa144cee50b160f4c76d805f19fd09e61ee8ed880ff099403f4275abd6340a120c0012a0108564f185eb13c107960f2804f03a2084443081ff03fa1024000927a83cb000408a923483a301f40008211009e218409a8115022e03940a1971d046a158c6a480931f3a0d7a0e6d07d0b4a41920dec001079105360a6829310f20a4c0a680011cda49da0a6c293022a45d4950814d2706050c46f829322ea03a407282dd0511) (ReplayFast.packedGroup 6 0x1e248fb809fa7d2027c1f0812907d220d204fc3eb07de20ca025c3e918e900f601e81df009615142a385490f023032025c1330a82027c0cd85290232056c2248519086a00f40ad83a5004618cc02586a30d3a151463b8ced18ce08446018c070c2a1fb4347409f876a00f60ad8119007a027a099c15b0232027e20e843519f100f61508023033600f4224836f04ce056c08c843519da342c65d81550f1247dc1f08132807b008c1b7819b04ce04640ad803d072a152c2a485450d620ae449b843507d60fa46768d0b1976326c68a8c3d025e027a15cc3d30335099e011832904ce1952150c15b023210d42198d1084cf138c011419b8232056c21a882682b70464011815b0336099c15083ed077a333466f83eb07d230c40948cdb0ed21c1415c8c7d051a428cb6043ed82b60ed62a385450a962fc41b1c1c303ad0a8613385490a8a304c3768c0e84cf0f740cdc15b1076008c9e1883509be166402592a707c60f344158833100a4fa43b487052a4a54bc5ea415b8046066c08c83d30046056c8f48ccc82b7008c0ad819ba3d220ea0adc19b02b6099c1f68c3084cf056c018805f07c21da436694211941066e0ad8cdb27d21aa43e885a50c6e337a0add1e9004504a69f483e1187504660118119188204a48f48c4c825320a41e98c4f0252308c01b83e10ed21b340ad818d2845056e011882918b610c462b83d3189e04a461183e10eca1e3408c8c4109c6099c62a850527261c2462481558c5204bc246412987d620a208cc1190956008c094878d2eb2132c62a41298e0205546238129189a1644033819a82ab0464255802309963154bac87910dce04b40948c4d0082310c6258155061a574c62441298232137c0114119905211bc0948c5702b6313c08c8c4d09760842094c82902520f746264129825212d462a826798b6106c3f38c50825320a408c8c4d0252308c0ad8c4f07da3164108c4792ab504a60948c4f02b70f4c41441298232313441483e10d521d5caad846e82330f74414402382520f7409484e904ce0844011811902b60a846268cdf19ae12f42578c6919aa047463e83630df65db21b1c6a906c6107c6684363826e013455183d30ec233342858c8c8543056c08c8023042204a4274826709720a846888c57023a32141b186fb0d520f842914363a43a33120adc0230422056c2698363023a0f5c2448431076a106467c43b5809a099c2a3854515460a4c664868b063214fc1da947a891308440ad84d300460d8c08e83d7009a099c688841b19e62a8c1498cc506322ea21b1c21102b60464133856b06c50f5e642843119110d8e24c8c7282b7084413385470a8a337c66b868702b61ebc29f415b8d5204a408c83e107a6333208cc1190af630c208cc2110252099c08c84b90941046608c802305de084413383631a2230e41eb8c73023a321420d8cf3015e073c662885b0d120c640ae815b17650f5e108812904ce01041eb8ce909120fb4687457b87d604a224cc43118ed0d8e094843102670fac61e41198422134a011c21102320d8c108812909d2099c03b8499189a337c66b8c69022e1a1c6508067004615ec0998cd48af7099c34385470a8a5d5c3c587b10a7d04ce26696831685008e1088363093204a42748c4d1942019c63481170266337c1338cd70d0e01dc2a484af05de33540e796831f5a46e40118b4a893301dc09484e904ce152424c857b097212cc1508c571a0e045c177813b194e073cb418fad00ce33148dc80230d122d2a2bdc0370252099c21883d319d20f8490a82f4893331dc09484e918b632ac03382671a2212e408b80770a8e15242bd8d0b099a073cb418ba31676126459c457b98f6099a2b5c57b0ad616a4094436386c601dc10881290b56337c0a18ca1092215143078af08b5704a4133857b0ad616a621885228ad715ac094457b87c2485449f456b87a633b2291c3d319d10d8e108811982520d8c2698119099d134e2748c5b0862315a267cc39086230f21b1c12909d2313408c8c308423099c1b18cdf042232f434482ef03aa31a42a585470a9215146508067099e03240688bf71836304c2a08181180e098425b80ef09363352267c54516a912461f48cda86c708440ea821102520fac0948267092230bc1b183d3099d0d8e1338491185e04a426983630e6a31c21b1c4bf127e0d8c2b5875689a7099c2488523097e134a2b5c6a907c230da291cc77083631b2269c12904ce12241f481271a29133e1338c6b19ce33b425f83630836338a248c03700823092108c4e9189a084462084e90082099c25f812907a6313c244846f87d231621b1c5470a8a131c28c8bfe842313a462d8211188611bc62a836308363142237c04309d2316c13384b32eae31fc291421189d2084462a84e91896099c25997570f0e1fdc3c6875b09d2316c2c386892dde0c241878c49115a04d462c880b1216308a108c4e906c60844628436389d2312c26985470a8a14648bb973d188a4dac624836317b90846274841b18b504a62748267105204a41088491107612fc237449184ce13a441481290422124441184ab1b965c442ca882b106611bc2a583e5079a20d4402950f2edd124625b846f83aa20f2108c129104e099c108883b08de208cbab87870fee1244273857b10791246bab87870fee188c953882b102e17a2237c12909d2)))) (q (q (ReplayFast.packedGroup 6 0xc2423682071eaa56c41638a81071e198c1ac89f92b2219ac9c4939b2bfe05c430585bb00f203f411f802905c20fb41b7870d06d63cc2109c09300ca15142bc92ff01d25d1c915835f269e02b412582128a8b024c29f80672c1e2a44546854514fe0d2c00084670a6515161028067152614fc320883f08ce4ba434c87ac8a7f019c547452388b200f228ec88927ae085a285c3191e750b7616e85548a1349c41778fad03be059c5ad448ba41e4182083c581020d0dd618c858f0c46331c28487f70ffa1e1c3828375091513a61928e81284e1e6c54c44d38a060192267c53b15d112ee484841b221112be9278930804702a40118938895b04044d044a3935e268408089aa894302bc8fa940e893310c42138f9089231ac415f8aa2891b0c5c8794489806a5b72243c0d100b100be889910b090a3da2001c003005d121601f8a590e061b9418e91fc88f305f46bc446f837e58f2219c067258102d619180b511dd0bee01382fb0521107e5468a912b162a2220ece791d820adc0394419a07e3d341888ec0800b001497543ed800a1bba1f0c005276d0f5e0029334879700143e541f9800a07e21dac0050d750dbe00286f0865300143e642e1800a1f2215ccec10976422a150c0671399099e1338e351e7d099e021803f1d65085e60c93b12ada39e2099d1c502660e8a108c1f720fe3d9c84541f783ee4164215905c83ef109c83341f389964d120f3ceb31d6e106c76041d1909a3d1481c8eb924223894a9f419f86da0f7420b419b97ea54ac53141559e8a3ae4a509080822b04540f2826a8267074408e41299e8a41f483292851ae9049e2d28fb6820325d410281010f7626c497d85290cc60cd42a8852f134e26a40e188f9133e49bc3cd89a282030814ae2899f06ae2622061ce650c1e399a01ec06707422d34a634023833e481a006c4cb287d001600683d9001a00141f48804801b0014006880500460f746664023800a00346758805024e00f401180c319d2136c0ea812881870014006843119d9012e26580c2801b00341e683d310750036093804b00460f4c4158833001a20f40aa8823099613dc252882d0622505c25d8831069a04ca006c12707a620cc025882b007a008c080800d03aa208c25688308267209420d8826825331ac0aa8ce7148e338c20d8cec824f00140938c3307a620d2093c00507b60fac402404b804600f402793bd000254544a8804b187630b40948c29185630f4392860f2301012e0258127007a00040118951009e54541468133192a05546494133800a04cc67583d3106504ce0aa8ca5026632620aac4b52eb6202a099c583074a1f94982860f18cd012e01e8001004625440279515026605540258ca1192e337c307930682b715fcae84155800a323c64683cb105d049e01e800100462544027951502b6049c0aa8c7518c231946318c770b06183c982415b804601f441e4155800a049c63583cb18d104ce66d83dd106504a601e8023009e0004a8a8951185230b4615800b1879049e01e8023023a033ca17400d8b0600dc1d387590fa61d7c38287570f0e1a8c2a381e703ee152493993c9194a121c242800d0aba497c17085be8233013409b876101a500160028127194a046468583eb186e0f8435487d12d120fa468441278096049c08c813318620f8466f86a90fa23284b448490824f04641f581550046049c184815b02521da43828883051a321a0adc3e90231049e09396a7004505560938023099618ac099865702aa0c249f487690e0a056caa78c2682b7055418493e90d521d5c3b487050046132c08c803d101654940ad8c5f097632145238c81083632220adc30927d21da4382952502aa00f40ea83d682ab0a34011413387d60462093c0230996046409393e90eda04ca093c0230b2600f468a81270862291c68741338046166c2b284cb0c56046401e93e90ed21c140998c8902aa33e491c92450a3a112c5d14155807a10642ad8d11193607540568cc918ee216418b82932a4a55c461e4133a7d21da438280230b3600f420d8431026633cc64081d5197e31b415b885882674fa435487d10eae1da438286cd0b4a008c2cd84cb023200f435081e703e6291c642804315860fac2679525250e5914a1141198096001401e883b104604642b288270836209421893e71061046601180052206208a04fc4df29f50016002804b80460f7426f809e800b0014025811918d1012e02597590f1247dc00281328097001441d802309560464025812d197a0554659862d03360fac0998c310ed21d9401987050f1a12342ac815b044632f415b8cde8337008c18b815baa2231f20aac00502aa1e248fb8133826620ea08cc005107611d41d7803d03aa04640aa878923ee04ce1f084a28233008c2a385490a8a32cc38494d327264eac606409f804600f49ef88310b324be4413841f1049012e01e80232a1631a2002c005095a12d42558475009604640aa404b875e027c025813307c21aa42d287d118ee501c6324133807a008c2a585470a9201340ea8cb7042e1c2409a94d3155a4e4c9d580ef17d9012e01e804b03aa008c6878cb70b2651e2025c04b1079027e0ad8133007a011401181a907d6027c416415b807a30940ea8c3882670fac41e409f86525dfa002c0050eae1aa404f40058a8e152408c8487090a00142ac83a68233) (ReplayFast.packedGroup 6 0x416425983bb11aa505a1ddc3bb07c629421ddc04d290906de01f81b71d720eec03e88ad20f90eee0db892d1d7106de05d81b707c612120dbc03f20fa4a9c03e40bb836e41e401f8d7503523ae401984b5025a12c482c907b0b320f8c6e580bb20fa412470c84cf056a40e49d88f452792083c68085850df61c0ca3586d306c2186499490710d620eeca0441b7836e06a475c41b7836e0c242bd93d30c5a40e418690488af7051401f907d0ad601f4a93456b8b324a9c279cf45062254bc81c443987b210e46ba41b7a0f2055c82c81b7065f0f8c83e41b782ae41649538f450b0a587a0abc03f074a505c7a2807d000241f41328aae807f055c0d6806504c63d141f29059007e549ca0b403f87ca41640ab8eb9095612fc25a9713210241e431581b7035a01941318f4502ae3ae401f945720fa0f9482c95270f6a1bec35484b520f240447dc84ed09ee489483241b7a84a259a0abc157210206a6271832f0ca9055e0d483e520b221fc7a281571e3e4a7a0abc04707b641941f781cd20fa0f9482c83951e8a1e1480894850d52478c7dc903920fe533ca5686250836055a041c253069a084203ed0591aea16e41f883af00fa202c3ab87870a5a3ae427986332392202c3af86cd0eae1e1c8f18037072a0bac92c856b1f7241e4105852500ba537409690d7129a2914353808301b6080c0db456b800248b492c833529063ee2279d059210213cc2b0c4db042113ce840828d20f2166c00085832a2254bc30e903911c2412418692b709e602322a3c4dd042114b6108905903aa29ca03ed0590a5a3ae4029807d210212cc83c853380020a2a296d059097e12d4840828d20f1149635e880a899f133c290c14503bd133e0008dbe89433014a0b4485a10241e482c84851e8a0c7425a9416890b41642cb800104ca532c70c893f0ebe1b9caac90488873508c83244138e420b32200c09525510ee60d5815487670fc484193f086ab57245eb43139e9a0c4c81f434f82ea5c620abd3ff02ad0c86018857f1a390bee170956085d3010c69c4247808200fc6a841d1a08e410c20d905083371cc42dd856082ab04d419094be802710bc009413f89b213241e6813f127a4dcc0aa8521293e113a0aac15502220b0a0aac3cd027e24f408880cd1036531a09fc11107ca048a088c3e5004d02ae83c90811e8a121475c40a98856104c83a409fa5c2219416c4057a62a379a028cab70bd62aea013c3dd079a009c1d98051013e050c6f380cf005f03f441f907e804f014402b8001004e167401791dd254e095c49682ef079a0324099890f00ea49c40164057805e0d5c05584e1099212ac02880a901a60f8c0178027013e0f341ee82bf121e0e8c13582ef03b64de40e181bf0a8a5d1449e851f03a2015c46e85470b5502ae02880a901a604441f1802f004e372c2b280ab04d60bbc15f83a3121e24bc9bc8245282102ae0d58504815304441f1802f015602a4a4c813e822300bc0888351003e0f8c13584fd1b96158c9ae8254822313f402883e3005e009c1e68dcb07ba158c2b283510222034c135844f05de0afc03582e9048a488cb99411184d60bbc91c840b26e6238c12383b8804f00bc177805107c65b1c26c8dcb04d6158c2b2806f0222009c069802d03020afc130854305a2126ca48825505f6480a013c26b00de009c05696bd18a65aec585411182aa02ac0548261293204420aac26b00de055412a83550a09055606982bf03a609ac16894990a0904feb3e8111ad761d4a059c52d099e2bba017c29f00a2027c1f183cd07ba066c0178dcb0ac615f42b28567027e06340d5850118a60a4c15f811104c2150c059812518221c54421840102aa16a421c8d012b7e350c9428ef882ab11d42528259011a2abc55a8ab12bb24e52059c2ef103a03c4059852482230bbc0ed83a3038606fc0e09007069e4da428f8259022103c6177967d18a600b415f807501e2504209fc02f1b96159c2b2829f03360f74028809f07c602f41e6850518a613ec09f815503aa52149e292a525c21284984415584020afc14984ed03b614a42a181610ad6126c42190870a2227ec0e494271d02015c19c8ed70ce218fc4658ac0827f04fcb1f402f853e0f741778051013e0f8c1e684ab0992138426c927103b6551ca208957127a1c540aa8057082a1604421857b005e16ac2968bcb15dd05560d081548337066c27084d9121d066e14f81ff07ba01441e68dcb0ac615942b395b3033614cc05792c68a6707fc4c59492833706940ff890f290a334c2508451034a0bbc1a591c10a0a264c29e88b7033614ca2d6d55d04b116ae7c88f0b2c3e463a2d4c8431f2e3a147ca8f6929123e3a2bdcf0f108627a474280731a9a3c222b5c44f1279156e45e82150bd64af229ed73115ea14f456e4109806608340844559862e0c644f4454b8f420ca22a4c20b178d14869d594092bba14822a3c58f0b0e3e822a2d37327f914fe07e86d6891f000491d441f947a17ac52043ed941a17ac504436b9bb63bb421a8f0e8497019ca5d82c92bc9084e32389e881fb019c549824b00ce14fc1098989151a5c643dd880301fa4a3423682071eaa190420f866f12be220429c8a8b091e2a1a125c0670a7e084c07e928d151a262423682071eaa1a64ae68a9281fb0d2c29f821300ce262454697190f76200c39d87c30f6e)) (q (ReplayFast.packedGroup 6 0x19cc3d5413f80ce190431e8b091626228c94e889f027e28441c786632b720544a6e85a70f6e182c8f581eb05c1051e0338107298d00ae07e835706ba0d440838067298e019c0aa808f1652051c0158b1313562d4c5918a1d0cc6080c0b896448057019c29c854d0f761ee437588030ff200ac584808d02af0094508402b8a72019c0ab81cb005628820abc067164a2c9c307961482ab2d0459e8b0f119e2c74ae48a18829303f40338149020e16e412f934708ca0d441ae8b2902aa28845ab8b37040a17ec9c0958482ab16e40a88975142231bc5094151ab723d443dd8641100656445844149820e16e407e806704be4d1c232814716aa2d4445a88b9162626ac5998b530bf60d441ae8b23143a0e3c0a48b44828f03f4033808f028e2c4c4d58b3d16a60d441ae8b23143a052c0f8414780ce023c07e814716823d441ae8682828f019c07e835106ba2ca429c854d249a1eec10386eb149e288404681cb164d04fe0338a111612023458982b11629043e6ab943d1b55041e07e85792e8e091497f80e903660bbc04a922b26ba041c147941f0285041e049886b1292470205dc00124ee530473640abac7617ac55f40a185d64702047d57d2b25020e35885dd264901f622c813e807f019c013c0a1004e0f8c2964027810601f40508027015600fc13581a9011e42049fb810f2071028675c8027017602840b0810721024f7c20b410780fa3d1401f8d750066009c23a8ca3063a163c52c86fb0dfa1aa43e983e320fa0f34832818305160e4a050ceb900fa3d1482c80a1180a220c381875d020e24fc8404107a0b202ac12f8fb9004e02ec263862b20fe106c1ec907105360732050ceb900fa549c9898083014101f6055803f04ca41f403e8de5004d02ee01380bb1bca084205dc027020e420426580bb028e4164b89952702ad051e0839081004e132c05d8eb90b3254bc279903902560f8c7a28eb920fa16141e681472a35041e0a880bb1d723d1452c86fd0fa61bec354858f063a41ec25e803f1aea00cc01384751946055483283e320fa060c083828babfa4f3ca4694430c42187c9be85fb0a9505561e6815181763ae47a2831d20f612f498840bba0f602ac013803f0176055413581a9011e420481c88d50c4a060c1e6905909720542087c625030502ee1f182108157009c05d80ab07b20f8c82c828b053e41ec25c908124ce507426b810f1e8a13b418481cd1f710a7e14f892301550a7e055802707c60a2c82c976104a50a2e05583e320b202ec25580271d7212fc840862b17dd0736832927f20b102ae0558083804e0f3404190588157073405d814701563ae405d9081053e4f52055c0bb039a02ac0a3ceb92a4e028683e8f450b0a082401f8d7520ca017c1cb8033004e11d4651952519220e4c37d87030dfa080c0a3818f0d521b2c3e986a7111a035c05280a107ad07360e6804d00aa47420e6c1a9210206ac0aa8027017612ac1459485061240e4312818309ee06de2558504830700fc6ba907d1e8a549437e87d30e061b2c37d86a90b0a00d4104802708ea328c83281cd19220e5ca40948d28861be444686690bfe174c2eb800482ab009c0a9c0530a6502ee05d8eb9004e13340d4908120922b8c344907e82a341f401f807d262606a49fb40bb81760544000829f0b2e532c8e8415181763d141f184a120b1043e2d992aa817700fc6ba80bb0322063c0138475194641f40a98f45036e05443719065039a055415095251922248437d86a9279e52349be80dd0f3e1e8c0c1836f1256043a150c027099205142b5920a82ab00fc1f84153853e01f20a8c14502a240e47a28311079a4c4a0a8c02709ee41f401f8141094a012c264807d165502ee0aa86e301763d140a28153241605420a9c0bb028a054c2cc95272625054e01384cb01760554371803f1aea00cc2798153024a00342808a028177009c146803f1aea00cc840829f01761d7c366807d087241f20aac155036f1d6c3808027007e35d47a281b72102132c150859909e6549419742a1958641620dbcf450e0229620aac75b007e35d401980ab21020a7c05dc2f520b102ae14680278176009c84084df0ac1009e05d802701563d140aa84e114b23ae20aac0ab017618cc25593f7262504a648b92ba815718cc05d803f02520f8c01f8d750176138475c803309b241ec83c907d0b02540c8244027817600fc05584e109b2009c2908eb8815702ac31980bb007e04a603e907d090a151c75c40ab8e021fa4381875d0c6602ec83c8f45015604a42428eb909ba41ec6639048825300fc6ba80350e061b9483c86330176138475c920b23f902ae05d84ab007e35d483e880b20b2138405540bba0f200fc6ba80bb210206dc7a2803502523ae4905812d096e47cc0948eb9036e3d1405d8a59210104a601f8d75036e3d1405d83bb20fa04a49fb952482530eec83e80bb210241e401f8d750df61c0c3ae81290efe4162094c72d035641e405d81b7077612c484086230736055481c88d52bea53840d58155207200fc7a2858f041241241508367079a421c09494ff0ef112c601f907d1aea12c402a948500ba169c8408f450b1e00d41048623073640e446a9405025e1bec35391e30e5a1be404d953d29c2173413982c706c20a447f944b1a1023d1482c84b327ee505a1ddc1b71e8a02ec840907907c6) (q (ReplayFast.packedGroup 6 0x77458180e9049221aa14ac47105290b3e04a828924562c0c0ee884b1669077698d82cf266e0ebc11c826d069607721b1c45903120e8414aca5f077a255c42f428981fa0d741ab83510a460542126d3430e824bea0e3c34b1629071601382c101f906969e08b3f278217ac5a14185a2023cac6729106830714a4059817983864d0401181da827b373c71184bf1c25040694c84a5038903de08883f081e30bbc23740c581aa3b0c84c408592e2527a011c02303561414042816309c2075493882ef039e032442d8eff28b20a4c08e84e3099a12ac02680c504d60fa4a208931127a4dfcaea817d2282450c89a8375229103160ea927105de073c064885b1dfe4ed4a2c8169035601341af817b0db655242398a55270624f402681cf0402144417780c910b604740ea80f1004e53a41fa80b3284e19048cc408582d2138c17781d5039e06ac0678509018a0214a83818502860d7a011c4fd03520bbc01180c5010a01ae0a180e6804701ac0e7804d290a0404229811d035207548ba80f7027a008a07bc1ab03520bbc0c080f7027b0d5c29f40f78ec65b0407b4101888601ae067811d009a13f4a4282bf09fa033c08e82ef116e03240ea81cf009a0404144930900d604dc27b8119094e216c2b980f080d7033c08e81cf05de22dc10080c90356013414a96c109f601ac1ec83772c2209ac1af4133922640d203ad4b1271901461ac951f06b20d7403a83530356024c09e847300a205e409990990896532c2818567275105e61a98359035611940bc94aa80a304f4049847300ea0d4c1ae83590356014496d81c7049901460d2813d012611cc1ac835d00ea49f41a9836307a206ac04991c1268e060c81980510636079a1b1c1a507a204f4049847306b20d7403a927d06a606ac8e081c7030640cc028824f86363aba0d2c13d012611cc1ac835d00ea49f41a981ab034a47040e3818300a208ee18f8f5a838f2c5c14d8cf706c506961ac835d00ea49f409e809308e60d4c0d5818d049a06940e3805180a256a20e3d34724d1069618f81a50976566a0d2c31f062a01ca09ec35906ba01d41a981ab012606b42808503027a4e8c0ef413da4fa02f496f82bd29960fc42b185670d7e04f4608853d13ba3b5a03ac35d06b206ac0498447038e01d41d1909908e614a405e80f51dad01d60d681ab088e0f7424383d3034a0d4c1ae809305de080449781c300ea0b14239829b049a10e491c41c7835a06ac22383dd090e0f4c28181a506a60d741ac809305de11cc0e3820108ca24bc0e1851f00ea0a6c2b7824e838f111c0498473035a06ac1ee84870a060d4c1ac82ef074603bc225951f0a86147c0e3823a888f111c049835d182111969bc94aa888f0d4c1ae8359013e140c0d580932a3e210c4b04445888a427c18d83d0888b0c348d044398ada0d4c1274417ac5214e42a883bb8d322202016c02d048a22121b2c35106ae05421a2c50b237d0a26144928e830f061c966417d97a605f219fc20b10f90ceea1b88ec865f00d424943038086122217fc1fd29650bd600095d685db0e6c22242dd813a2ef2150c357088d0a6e58b95cf268d027e5798afb15ee119c04f8a9101fa224c44785f305360e14046834b15920d640008a0b040a05c42e285550d3e1a6c2fc85f70f761ef4974873b0fde18cc19e861b12821894a01429b813e2a442f980fd20a1027e04f8af715f60ac44cc820705360a8446d8aa485370ac44cc8207013e2bdc57d830906b2000450582c5017a14ec2f585c502263d343f985f900f64cca04fcaf705362bec44882b113323a04103931705422b54000834b0cee0b1415f80bd013e09b429d85eb11923f8c3db87b90c661d0c3b98259087a0bac9ee83f306e652440dc8aec8563024c06783648543023457b829b15f64c5c56a867707020a840498999040e0a7a150c08d15f64c5c56a83810cee2bdc14d8a0b040a0a7e29d96928537119c57b428b87ba009a0f8c58f0b16467a0f5c5992a5d07361d7953114b905d60ba85528397143c84941b3a91a417a0b2c05302c9064e1a282d10401060e27482ca8293014c0a48165809a0b120a4c14902ab0d7407e4149803a03f41a8835702ca019ca63813f828e536c0338151027e2c020a3c067271504fe03384ad05be283cae48afe82030134a4291c081db03b4021803b1c8d03b64ad8f72805716248f187d10bde568200ec0fd06ae0d741a88067029200ac0a38b2902a204fc0808b5301fa019c08389af040e0d5c0468351164e0d749a782ef02aa03b459782ed003a077c0c181bf03b5060e00d804f05fe14ec78d401da69e0bbc436830326ae0b5c05683d10172007440740ed85de03b4181846282ab019c2a08b4f270219d4974410180ce0544594810114262c8c58482051ea25734307869905ba22041c085290a5e2c6c9378b208203019c59481070cc6040458996a500ce2874ab480a12bfd04063318067020252bcb58415196a22d5c4868b14827f019c5948107058e04fc4d78b53164e2884046820702aa1eec375873b02a2060c5a496211f4d060e0338b53020e4e0429d919b235211cc2a083bd277105463dd873b0dd618ec322817100ce041c4d78207118622fc163860f0c16054434c86650b821f448f1853b261a0c6c187819329ba0cea0aac06711922d4a0a8c38f0f761edc39d82e1067e) (ReplayFast.packedGroup 6 0x17c01a921882434dcc11582c081f704847b9809301f2009c03381e500ca218c6d180fb00e2451cae091571e650796090809502860a84a76803d2c3227c2090c0950246079409042f7ab8201c2160c2c105ee009c12f80fc85f3162c8a342f7804e03f40338fd7058209947b982f7058e00f413492611b46017401a8a6b0b5e0f6489442f7804e03f416082f706a20d741ab813e85ef0254179c03d02850b068a3802704b6451214ec35706a20d74594429797424dc45dd4247853a1252109d4432bf21f4422f962a838f052c1094167ab360c7c1e8831b1d8d03361ec80cc821b077c0b38b1081a748bc04240b78b163d7a024c2471cfd00f6024803d066d01261f183e90b26205405b910305de0f64086946f038e034c0248451009a0e8a069c0af12ae034c02681da838f24f4160410d87c60fa42c98815016e440c1ec81c705e6043414b8405283d0bce9b9844f010a11540fe840525ea1954a0f9236838f0f8c1f48815016e0f649c181c709c60a5c9fc844e858311e4057895712610a5e49e924508f102de1ec83e307d200f49c18337294e20549228de708f100f61f480b706ae00f432a416d89a2291a086c6b108e605b2073c0e7021a2982073cc0305820bcc60495b90f76039c4f082030696000414b42f381ce278410182c11762302c60496c5179e0d4403842c181ce4af44f0410d821a014459f41ed8a7615c2086c067278201c41ab83b70caa424a073c0e7021a03a2073c095019e0acc0f680e6821b019c04a809314c20eb460182050792302c9e0845908e214ec2a78beb21161edc30280e30a86492408682cd07ce2f6a14bc50d179d0a160d585c2850739a424f8dee83db050c141865483c30ef407b41978b4a38520cac14d248a23620bfc3230ca905b649e8478829b07b40ca848a816b118c011929080e32be40a68a09016a2b7c0388ac702e205fc55b94c315e101c619a8af9016a2b7c0bf8ab70c8e0534504814b00e2265c1018af1052e14e43dd94750dd61e5c40183a52d5a11d40f08a8f050a2b4c98b81c1013e1954b378197298a19bc4f48ae502da160c383941b09f65b04b1e82f729360dfa142c6470cee0e049ad41e1829a282457c817f156e02d456f8539070a59dc04f417f95f201c44cb814d1412080c05a8adf013e0d2c56381bb15e1053657c80b515be2bc40bf8aeb0a5601c44cb8207013e4bec3dc87f900a203a433a8895029905fe038899715e2081c0d580b515be070c57c853903ae02f460885550f721dcc02880fd01d223ec8eb838301aa0fcc569817f198505361ac8ab6816b02d404f8af100e20534504834b00022b1c6088670829b0d6405ac0b501d22be455b8385013e1904578814d2c3628220a6c09f15f22adc3208071132e2bc410384ff15ca3044ac540b5813e2bc457c8051141202d455b81690a261eec39d8803029a0d2c563414d8cc657fc179866a816b2bc404f805114122be40388997040e222c44386411822060c3d68f510d32197c32e8fe30bc617c4a78407195f20784073809505620acc57880fd01d2053405d8205087620fc8ba818320a246cc1c283e915a6470455b80b500e109fe6dc8103018508ae42782c083e30524a42403d87c60fa413481f101f6048caca81431572136c26580e5126211e4067803c83e312ac1f183d907d209a412f826500ce08ac1639373003a523c13f893d081611e46d88db509ba131c26d8035287a07c489b89df228e45248a085eb116508ae1ec83e9045624f417c844e84570d4428183e307b20fa4134825f04ca04fc142847909ba136c115428584ca0fa41a883d90b92171c142900a85f30fa401e83d9127a0d4413285c90b8e0a1615f85452406527c1428541275508ae6fc84ab00ce113c49e84791b6a1c54263821f287a1bec8949135228e45248a08fd70ba6188c19f40b787de0d8c98a83e3042202dc26d865507c60d8c108802712c602dc19b83d90b26136c52880af26e654bc901836528de23cc11582f886cb009c4b184db2a5e480c202433789b6071a05bc3e307b20d8c0138337016e304219bca51004e258c05780cd01a6013c17cd175298d02de1ec83e306c6084401389630b9202dc2e38a5103aa4dcc1b282bd05f20cda1b2c265057d0d8e1f18211004e0f8c1f783630246258c92286b10ae64e0c1b2814309b610149e9436586c60fbc091802707c6258c92293830246009c1d0814d15710d8e49e8026866f222416d42cf93a22dcc16f8c1c852b169c2d28fe084b7183c126c067051109261248fa9012a09342008feb07ca0fbc1f583db22ba46bc8cf91732126184c21482751cee0b245509030849b025c04a83eb1822467a124c2192126019c1f28df922ba210437e87d307de46bc1f583db233e51348b941dd80025cea0e3c651255505ce09a81ab297d0546312830f0d123f12075c00104b6005ca2540e996ae2d445ac80eb143e08140748b4702e6144c29d87bb1006572c58a8151164a0934a62836900e905460748b4701d6287c28987bb1006572c0e340eb81d22d1c5ab8661012626b45a882070a062cfc2a88b5881d3592c07494c7151e06341b240e9831a0bbc04a80e903ba054422c83a101d6565423b8337030d05460c6815106ae2a3a0eec579248e11640a840e9812a2d4414482ef03120d8cadc87b724921ddc1678295166a))))) (q (q (q (ReplayFast.packedGroup 6 0x508c12e8d2c826f03f405c8173074a08aa061c0b907b206d205cc01f02e602e47328583004e04dc0a88d2d006e030c94a82571bf905461318137817208fa081c32726a502e608180b902e60994000801f074a009c72e89fd2dfa0b2a081c8ad1bb600f41418e68817305cc4568ddb007a39a425f848f002e007c07588391c560cd4312831528c1007e0b983a50172007c26e8814803f007c000818d017206a40b983a502a605bc081835f066a39a473393a71c5638e4187871102a102e66ed80b902e60e9440a40b9803e05cc05c813702060a3425a8e60826f007c0b98e69097e040e0b9826304ca095c6968e65004e1f946fe40b9803e06340b982a91a5a00041af8335017239a425f81031c5603ac6fe85251cca0f64729893f0eae478c3fa410382e639a425f818d003e00041af833500820ab449d40b9803e00040b984db0b360a34a978e611c7238ac25a830d155d007e00f82a11cd200b67338e390d1205cc1d280ed1bde486c20d8e570b220c6438087e92972398438186e50df60bbc01382c5102a131cb9e8e2b0eaa040c6ed8e07029204dc46380b900590a8601e81b4803f007c01e823f804e030c038401f9cd237bc0b983a51c720ad418c8ba9102a39740b791770389006600c801f013107961ed8e52836b08fc73240eb84ae03aa0b9ce4703ca05cc6f7892d036907960da91e91c8d06d66ed81b5007a399411f8e471bb654840dace471cd20f8c1e681e51cc206d4141c31b1c71079672381731bca37ba0dace651ca616941f28623096e399c013940701861f5c07387e910d2206473141739c8e0f8c10c8e471cca06d40f2830902e6558a0f2ce6503ca06d673482a11cc20e6c2c782191c8e38ac141812f1c720ad41f283cd1cce08746968e530df600d402f970b07264a14354946d28d6086c1018607279e06d41b380d7227d0a86734858f0432391c23a82a11cca0ac41e682b507ca394c733821d1a5a169437d87030dfa00d4b8581e50d521b2c3e9888d10f638aa158c309050a558a0f2ce651c8e07941dc8dda85430f8c72341e59c8e0a843da86fd0fa616142dc82b11ca60794a2142b1879a391a11fc23f1ccd0a8601983e51a590a2625a812d2722116a12ac06723cd07d639c868e83e7273c4e4852f138d070683694cf1f79065621384251bda3e840ea8e8c82cf56e43dc87f90f76200c1c086412c16183c7a84143ab92042c8f7411f82360c7c5f98166823714c403940b7856e1a2405b4117822203ea072c09501c9043e31f937a81cb016c091406b93de3f8a02dc1c107ba0254067805b00d60394033811702860a84a0f84ab021e02ec08d974f1b41045e06780e500ce0a2404a805b00d611642f5829c81cb0254067805b00d607041ee8d731af610c46bb8dbf028501ae07e883f1af5016e06783e907ba03e4035811700464c0c02d80fd04aa20fc830908f03ea41b202dc09500d6033c05d83e904d60d440a183dd2cfe11c40e080f9023e507c6df9245032a575400e805b19fd01ae158809500d6025408d80e52b3a55ec42f81c107ba36fc407893103e6102a158c0950565095625580cf03820f7404a82a10caa03f441f852683b300dc1d340cf812a0ac4150814309b606a406741658c4e2b9a02cc16500b10706000825508b2024c1ab834b0af207640e093d10db107060e0809509d6008c1bd8323012a0de212ac09510cd076604a84ea819f5a0c06781fd03b1016e02d825484fb044416242698afe1dbc789424789da4f3a11fc027058a096a0f2c0c3004d056e307800a824356bc01341038baa091a07dc12107b2009cae080fb228a056c7238103228a15fc8a3410380e20b1c01381e502063dca0f2c2c705c9056e07d82c7228a0b040138067228e5704038815b057a3dcc0f2825d1fae169ca0387d10fb6478c382920d29450796160815b057a3dcc07d9145004e57048a3857f058e368c01a913682b7451401382c101f6570403891470afe0b1c15f810384c6095c6d195d11fad03ee09080fb02b640241ed812081f7009cae0914702b6451407d82c1044a0d74131825706a2368c7eb800b20320af472381031396260c4f989d32b9227b2005d18100161c920adc2f7004d0486013815b05ee451c0ad812101f6009c01e914921d21a24a13415b82b644a4013806704c609a4ae08f73228a2a5ca2189270fb63bb438294e30046391a0adc3f104ca451c7b9858b004e019c6d18035043e1bfc3f187010e9a1bec8f183f12252017c09082c121d20afcb5e825f007a3f5c8a485af047e0c64344815b05220d841c3415b8b16019c2e685f505be5392090c027058e04848a381e504ca098c12b91452b82368c0ad8fd683cb0794a1c8da283cb009c17b8121000203ec01392df1c8e040c4c6803d229222b4776831b21d10486894802700ce3dcc09081e5031a09f48a29281012e368a13ec1211ee60b1c894802700ce0be412f82691fae368c02e884483cb04847b982c72252009c8a3858b03ca363c1348fd7228a5704afd41e5a252368c1f8832f04be1becaf48fd682430794776802302410796a1c8da3228e44a40138f730b160cbc37e87d32d12451401e9149058e1bec8f194ad1fae1cb4160814503ca09f41b1833706bd0d8e19a8341127642a219bc03d0b5a4aea0f2d4391b46451c89480271ee6162c19787030d96) (ReplayFast.packedGroup 6 0x3c000908f1b7e202c84995a90ebe0c6c90286e723fa4212228d06107a60fa47d1844788820252222c31920a1110e220948d20d910ee7a68f3d0d123d3a20ec4271f8d0f5e3218279863e0f4208cc0af023212bc2258278824f169c09340a5814a0f5a1d6c2bf07e90eae738816084ab032c8479171205e462412a8fe880b30b9c11383ab00b10d3e6be831b1a7509261248dc881c303841a740ab88ce02aa16ec3090a3900e601c82dc853f119c14f437f80ce10721bdc07711fd0da6028835e86cf15cca0f84a886cb11b481688d282db05b47b1432587b60fac9b942e9a91e452a0e4d5bf05d23afa0b3c381054d02d60b381c906fe0c941b3832f01690c96038816706fe07241b2834b064a119c014416780a203f205ac09f2b721ee43fc87bb100601c41bd864102ce56f433783ad0d32183c7c380b4805356e43dd88030e7605c4aff810506d200a221cc4590aed10de03b85eb012a185400185b901ed10a66ae860f1abd0dbe1c880db06dd0efe1df85b68133011404c44238a325d844a7857309f22f649d040cd87d20332134d3c9266209a2181cf711b690ba6437802680930ba4181804883c311640f0837488430c2c763440d962654cc57e42fd85fa4eca205c3e924c5101604a83f081f334ec74889351d7d00be01780f8880300bc25140bb805e02ea0f9c02f03e501b6017806c87eb00bcab742cf805e0b3a078c02f01e104fe017813e87cf00bc82043c9805e156a1dcc02f09210bbe17793b4823300bc08c41fb805e07ea058c02f016108560178214864b00bc1924163805e058a08ec02f02390ede01791c2875b00bc54c43a1805e531a1cdc02f160d0e4e01789da870f00bc512438385de3c421bfc02f13f50dee0179426839300bc0e44379805e22f2077c2ef01dd0b6e01782da86ef00bc6294375805e24f21b3c02f24d10d960178e8086c700bc5504361805e2a8a19dc02f15350cde17785bc865f00bc60841bf85de06fa193c02f28dd0c8e0179354862b00bc9b7431185de215a0bdc2ef02f506061778180861f00bc4be42f9805e260a17bc02f13890bce01789c085cb00bc4e742cb805e26fa164c02f13910b060178976856b00bc4c442b3805e2632158c02f13610ab6017899e855300bc4ba42a7805e2762150c02f12f50a26017899c850700bc4d94251805e26f211fc02f136d08ae017898683d700bc4e141e5805e272a0e2c02f132906f60178972836b00bc4dd41a7805e26020cec02f12f105ce017898482df00bc4cd415b805e275208ac02f13e9039601789b8812b00bc2394093805e271a02dc02f12fd015e2a08178805f025401782f301ca024c02d924706a22ae49f88114805f00bc04a805b00ad051e306801281f3051c3208b0680df01bc6c883dd01f101be0378d231a4901be0b7816101f201bc6a78d9d1ae204446c8848102e501be07c805b00de2a846b1406f80de356c6ce816f02c2056c6b8406f8002095c0de8241123236440378d6282e70f4c6c9416f87d203e607c8d911b2e109c6ce40f99b3a365c08880f882470c44039406f9b3a09b416184311b32106c03782511b29041e10c880881f310bc69240cf9d82244c81f40bb95460532049c09500b603da017c02f02de025402d817305e60484067809500b602ec091402f8126162c017821902de033c04a805b01f205cc01381071b72096c67f805f20124592049c05b012603940118f0f062e4442049c05b01ca024c0118f0e8127025402d802f01f20864aa08093079a03eca0b84ab096a0abc8c8402f80b6033c04a82f3005d05ce067805b005d05be02d80cf007f00fc074416d82da04446f5416d879a0f8c1f28d4f02c23d947b692211e790586890819d21de058421a816d1c7905860b991211b3605847b5858b036a443c8278421034d05860b091232a4207120b0c1eb00e607140f28e3d224205bc21b911522360584211910483d724b40e241e58222071689081b5a21e109c87741a7879a43ea0b7c1c5034e366c1f290ef03ca06d40b741e5838a069c6cd8173a21e0f940b990ee838b161c89041a7896e06740d3819d21de06d621a9120834f43bc0b7910f0e3e427c0758fcf2346413a0ced1210222004c1ee910e82e7109c890416da09e4484218911b03aa01cc03380bd02e605b4891417382de24cc7b5416da24210c488d80cb015e0754039858902da445409684b508b60c2432a941f11a105be71e9121209e016c550900f023a01cc25f804f0c66032c21880af22364ddc0b78309088a03acb7e8fcf05920f542a0840d218215cc945416f815e01cc25f858d05de05bc225826102f61c7c22d909f025a4f7488a416f80e6010492885070a320a2488a4151af0e12cc25f8f08826f013c24740ed86121952061c19d039e0cea05cc4df03d500b690d80b70e02157c153401f803e030c73480b90059007e00f80c31cd204dc0b980b91bde0e940768e671c720adc90d86890e021d3420d8e57070e0d84a0481c4803f0544091816f026e007c4fd8e1882df02e406181ab2ac505460d380c31cd202e46f781731bb6558c25f803f1751030e73380c307de39940f28173017237bc2408026818700fc01e8e651a5a02e46f7801f2502030c7294137804e0b1c0b980b91bde16441d280ed003e019c0618e5326e604dc10f86fb0e06478c36594ad1bfa)) (q (ReplayFast.packedGroup 6 0x15048609239027209842b9817b060d041e26980030956041c08c81f708620f4c2238f768233060c82e410787d207da081c103026e0582081c003057a3fb4829811d00e602a40889043127e109c3ab802701e2131c82583d30e56169482240f1800610c482640df81a6047406f80e39eb608ec12783d081bf034c054811d04b2532c2b2927d1576068426381a1000602a415e811d0526150467e92390d12247a069c04f122902a602780a9122a089432a40cf817a2f84153846911f6035406d82d716e902a602880a900060af405e80cf01ce08541e485eb004e301c04a8b1707aa036c1b240cf81524a9c027811d2dfe485c2a192a312ce0254282849b01de0eda05dc0fb055e054205cc41b22f902a602880a9057a02e42cb8229045a02d458b809500e2279cae340b981920af4027811d0172025458b80b504c6095c28281812d820f1c0df82ef1906076a05cc04f091e013c28280b9000208d205cc04f0192060415e804f04c60b4c07b83bd078a03c2054c04f01520d74131848f03c21412054c2bd016a2c5c6f340a78006116430691bd255a0722052cb6505ca0b7c5e440a3915a0136026802307c6205426e803d2a96019c16280fd06ae023a026c02707c601340018085884e3cfa026c219014601340ea80bb0422053408c96fd039e0afc1dc91f5010a112c266862f1745028e92d8034813b02741f2802324b502760118034813708641a2839f00970c2c1e84035820e012c01a83191c22000c0208107009600d400183190655012e0258003013601061ee80408137000c020800328aa1bec3548003086a02046b9404b8352388a01ac03507c60864001804b004e051c16280e880970f7401a403b856e410a01ac03b006a35cc00181d51c26482437d86a9009602061e9809520aa11041f481b28097000c01a81d51c2601062178026806b00ec0ea803b006a01042598047800610d41b684231c35010600180e70bde2ea201dc02311b100d626684dd09c212ac0018587282e417482d86870c46473c326803b0ffa384c382816305260872001c005006a3d3400184ab09c24184a0b8037806a3d34002800309c6111484940038006424c0d480048007000c6bd8331006a3d342c780031af600141ed906d072e082402385a515c2521481f83130c4a0f948308785282e1aa437c84b309720704842908b08460fdc83a4035800635ec1f28005023a294400183eb1af5000e0028003125a00da001c04b0222012c7a680350082423c1ee83cd004e000c836839d08ba3cba025cf4d006a0104847804b1c4229441e9809520da1104a46839d0ed20304ba8404b80460012020c0050082012c011932c8097001402a859507be4b4c97e83cf004e1354845842d015238841f380d3057d010600280370b3a04741ef92fd1c42009c216908a800b0014006908f007a424c8308ec1001e25a47a6400d800a41841ca8ec1008235ec0198ca91cb2020401b8103048e3d341468933287a003405e804b212612ac15c84b5019204948289463210a04ec18b955301aa38c4110821b20ea258c0c781910149025e1ff948281033b040408f4d014e3b04002906101023d340208d7b282e5c2c15c84b520da42141e9834d04a502060028041006e35ea002c097000a37948424005808235ec04b800f211e0f34836839704823ef42d3805d0416548484985811d8200cc654812d0c4612dc06f84ef0102152435380150d26180436187d10ed21e44a21945321ae19ec0024081812e54848498623008235ec76080b90322063c007908f079a41b41208fbd00ba16040ee80331952026c06786c30fa20204a2180e3013a028c71082bd1ff1038e06b85a700ba082c1da81f90fd61c8cb8f930f114e09cc93a40cf8c4616043548787067e1fc486b85cd07fa1104283840f20e902e60208d7b012e003c84783cd20da0e5c1208fbd00ba082ca9090930b020004760803328461b0c35491e30f0e1fc49e7948308820cd405c81990136033c8428623096e435c19f83b1147e41d2067c0411af60f348368397012e003c84782411f7a082c02e8ec100660004a1186c323c6520c19a80b903321aa49e7817729ba1fc407195212126160494a85fb0e5a4a5c3348475245a13c4067879f04e2104a05cc12d02564214916903e812f01047a683e3035e423c7608d7b0066025c3da83dd0df61c0c37e80270d521b2c3e9945302bd025e7a68ec1063a106405c909280830fbc04b80651d820f941f5906104c601047a6837d158629441298211096a02bc1d6917721090df67a6908f1d821d7c38280a70f69025e04b83eb065e009a198c3ef211d0a3637d86a914a20f4c2218094848f1c0c36582930096388452880c107a64a4c836404b8e061d747609061064e0034847803d127e424a006c7030eba1bec3548ec110165bec25a908500960034123906c82073b0401b8f4d20c2040c847803d12d2424a081d525014f0c5c828403786fa00dc847803d265a0474293403786fa1144830803706da23640538423210a12cc84983311b7d029e76096fb096a0a348424037895600dc1ca811d06c63b04b7d82b91ff212d41e9820d210a02548368a470206110402f9075207e5234053812b27e911468308a510422047476096fb096a166ca0a908486fb418401b807708a22944108811d06c63b0482881d306fa) (q (ReplayFast.packedGroup 6 0x246a096c067052635f48488fbf20a60174015953d054a0b1ca7b8ffa824f24fc3ac87d30eae0e54000807d04ae0a4c11b859700ce000c1b18461063605847d98fed0b4e252c31c93fe8233000414994c11b7e0422051c3e90145042e000825704610426033804e815f138c05740cf8212019c06792c90966011c02740cf80ce033a084c0671c46019c15d905282070a4c0ee40df80ce4f0400140cf827a0aec8f240858026294203ec00b24ed013e00988d8807700ec042804f00fa35ca027c0df010a00ec001857f004e1834000807104ae040c067800b023a3ed407494c1046e3accad095d120c615943e882c70e5a53dc7f7826f009e04ca081c003004e1834038825700fa3ed41908e1281bf021401d807d20bd02160018427004d00ee01d80270006004c042403b8006009c21380030026027402480df020600ec00180270c1a59fc11186fd0fa6109c6b98c9f04d2155ca2785a30b42410c342868905f5040e0098003004e109c04e8eb3062e410a06fc0130006009c213905e812f17ac0014041acfe087c37d91e3287a09ac44d8d731f6a025c79b4013800601041f18111002615fc03e83dd079a0f946f480271c2a348454281470425004e1f180130515033e00581dc80fb4a9c03e828a819b0b1406780cd10120c2405340cf858a033c00e839a819f000c44480cf01be02747a740df86120c641a28de926c6015421a8f3e819f0b1405740cd9112027421d40af861202a400180af01d217ac00183a1053a20fa063c3090152000c9c083a10046031401992770c820a72057c3090152000c9c080af06f20e1431a40af861202a401380c7015e49dc1b1811d064e0d44a6a80e2815f02bc96483090152009c1e98395061202a40578003004e031c03f90b7270212ac066803323b6190431c83a70eae17bc2f2843512d61be40cb8e1e819b137446c40c7812a110418480a9015e000c2558df9018a41cc14c91d9019a0fac1e983a7272e10cc3ab86a9291a492c04e8f40818b008c44440af80fa0c2414580a980ce029e07e8155003a0e84052c351027d003e019800f063604dc199400f801e04dc75984351b9d013e2d391e30e56520c151905a8067222401990630006072c005804f06c209da019c3e3111242444f4830907ca5cec6be800b00660f74013837b00062eb430695f9079a41ba008c2bf001702bc08880a7015212ac027811d014a01cc005848f04ae098c0b091bd00de004420e8033021615fc65a400b814e0d440548057018a02bc05484ab02220294053825704c601bc027848f02c200442f582bd0206002c7e68fc70836294c7e584491f91002e3f2800b2009031605280af0222029c11280a90956013c247825704c6058403780110c1e2f241ae80df183d004600887e51fa102960578111014e08a411280a909560af4027811d05a60d741318257091e0d449bb82cf00ae040c0628379014a031c06784fd021214a42a687bb0f6e1cec40180df023204b4ac8860b024d04b660b967b17cd049e1c786632b920b8452b867d14dd04665b882df02b5037e53c83551841031e91c8573283e0c044ee831f08920f44aab831b1d36037c76980c71da90316255804f091e040c9bb82cf023a02f429d8119018a0fcc91c8573283e0c04b1d87b70f721e943b9843d0bd61a2413c8296818b4ddc08c804f091e177c27e83bf018a452a08cc2db08d2119c0b340c58c3a013c247853b088212ac08e80cf2c761eec3db88030eee04240e983b703fe03bc2268409092e3c8c12a90b7018a183c2f186890cce0a543358965280503160088119018a1f944d28fde818b03146d78d5f1f3e35aa08cc119018a36bc21482e31ad504663f2880b1fce3f7c7d78e970eae0834176410987460eda081c375012a4944067c0fb0efa10543f29012815f033c0018111014e08a411280a9057a013c08e810320860744218904d0a8202bc91c85730cb233f2081c0cf0222029c114822501520af414980c90205041e5e285eb1781040e08e80950206000c255804f07d20fac1e9810709b642dc08c81e70196095c2db85df08ae452c077861d024a116c7f78d7320ae04247da4119a16e074c2a08095162e000c25580af218248e41ad8d610fb209842b681d902f65ccc3af8759024e1d443e985bf0bd60e2a083c4fd029a076c1b391ca820704740818eb3061a0c6c81a95d320c5040e027811d000610c404a844109560fa41f583d31eee040c26d831b01c602bc0f3410389b6046407140cf80060444053822501520af40138103084e07dc21590430a82074c1bc82db2e4a17ac1c080ce8207009c00181112db103c653a85eb14e103aeb5582c881a70de416d86410629029e08880a701520af406994cb25be158c05a8b17012a13f42698b9a81a70af405a8b1701a602a206fcec91da65a2476a40d3845a0b546d284d32c461012053c0d301520af4027811d0006037c081830924fa532c96f80eb0afa01c40538027025a041c078831b1d66079c21880af1d7903c600184ab1fda410c0b08fb3267a0e9c07885a70eae1cac263904a820f02a4083812d8a0621fa083c11d061249f483180eb1f7e4b7c8489053015212ac1a78525066a0da2081c11101a6037c00180a9057a041c0819063009e046620d842720ee02bc01341038006034c081868900022aea057c0af26ee) (ReplayFast.packedGroup 6 0x1fe43db87a50e86023443b887515562aec33b85e700ae0044559826d03725904033937080f301dc0308aae80ef0d44032c065173a007c012855300ca1ee43fc87b70f4a1d0c1038039011a4c5c5c886770bce01a601c9317172219dc00f808d11ce23940308b93004a0b6c02b8011172a09b40dc85170a2a019e1b98629025e0fec055819b05e1019601c806506d1018e031939e80cb007c01285530f761cec033806506ba0234122803905b6007c9cf8011236a4b3c168939d01a20c4451c406580ce007c01285530f6e0d7404682db003e198c9cf806480cf08e400f80250aa61edc163806105b60234331806306ba019601c9347262e00945198a350bf60f8452040638aa61eec401873b0dd657fcbc0962d2b2204ac03d94dd07121c3a01cc02505b600ac00f82ad00c6154c3db877700ca284404688a500d22c249cf823900720b1cada93472a622c3201cc02505b600ac0328a1100c6007c0348b092c5a05c4156806700f2154c3e18207113e228c0308afd081a00e41b7406980560d4453f40678056019453f82db06a24a72032c06100563002031c02b003e14ec58c40618056018453f802b00c2007c1a8808d16320d740ab8b0880c301440328061004a0b6c00f8067011a15343dd87b70e76200c3bb8063040e01a452087dd15760d445d382392b6a4d1ca988baa80d317ac20b4063803e018c046406780c2007c1418b65040e2a54046835103762d72030c06100cb12ac5d74061803e009416d802b0a9a1ef43f78061055a11849b04061804a0b6c046801f0a9a1edc924806300c249d2031c05105660b04102835105ca06ec165406184da0042012c2db003e0794046807106ba28f41a88bc902b22e645da802509fa039a022c399008a100c3b8876b0d721d5c37a847f074d01162418757074e11f423d9228803f011400f80bd00562c4c55a800717820b6c1648095004e09fc13282c4808b007c05e802b16262ad48da8107268e03ac001401f956a0d7451d8351172e05c41c7808d0cc62f04164820300562c4c00382db11ee00445e281070f4e000c5b09317173e19dc0218ba5012a1ac42fd80dd003e36ec8bd832903f2002c03d807907f206c410d8f9480870e3c0468663268e08e49cd87370e7620041e5860b0cd900fe20f8002805b032c7d2401180220b0a00cc02b2879003601580e8800f0fac1f283ef000e0034a1c826329e6021430982c504990036a1c800d07ca0fac00383db07de006417a8dec8033009ca7980fb003e10d48b385831cba385c813802b142a1bec00c825d1fc900668f1871300c2092a006c00704c60b12003c00707d60034808802d07ea0064ad2802706ae0292016c00d07ca0fac00380fb008a0a4c005802d287a008c06484ab00ca022c1ab8091037e195428281db19060542006c045034601441bb4007807e002c021808b001a01141ed83eb07ca097401182bf037e076c1ba8325089e527c8fa80070a8205fc16d80d313d212347be403f8086022c01f40438186010c0228065011206fc0ed4043808a07ec1bb805100850036006832e808702640318260801b109c1ed83eb07ca0fbc03b808b007e0a4c00580670612003402180691eda0c6c6df824880d30c2403b8969287a0c5c12484ab096a4d140c293e7222d010e0a28425084e05f4ad58fa1066e50f40a09348801b002cb3f8293084a109c0ca80690086087c37e87d30019019e1f283ef011600fc005967f084a109c1ed83eb00ce065444186fd0fa601a4006c0231dfa513400640699e4207548d4406787ca0fbc045803f001659fc21383db07d601dc0338337024a116c25584bf04920fac1ed89570016011432a9463248a0afc192800680cf1044213918922c20c0c2d28e1d04a500fe1ed83eb064e0e0c1ba402d804e044407d83db005a00f47c98f7f0b4a40447ca95af1e52501c13a87d11d16019c3548086805b00fc1f78121005900fe08b81d509323e52016c1171d0a3e5c49f87590fa60fbc7c985811f2a00b4344831b046615742df402d805a01a401f829312663da2016c9e91e1e0e940348f0106d610c49578e851e16210c03980b7005a17349f3815080d301a4005803e80d3007c1ed83ef28b60e94a79836b2a9610d449f9167124a1d62033c3a51cba0934005830313ae1052015c02b00fa45d4056829307ea033c01e81030056033c03e9175015a0a4c03380df0212136c184941f08c60a3a033c0cf00fa0444015837f22ea019c0018293095604640808bbf056e01a479f41018c5602b4881856529ee0a3c9f3810109ee0fc49ba8094823300ac1bf8067000656ec15b8f468213033c03e811100ce000c01580df09b6042415b94172085042679f84311e91033e033802b019e04244448003052611841ab883e821301f41498162819f00ac8ba807d0526040c19d80ce8207008c03e40cf80ce000c14981a500560dfc033800323ca0adc979407d901200ae149802b285e040c0338003023a042406784dd278100ae081802b259200ac149807d00fe0eaa03ec119020600ac03e8067019e000a03ec58300ce040c01591db074e1d643e98003010a10d42f783d328863852015c0010526019c0018119020600ac759906320860c6c230402b800201f412b829305ea08dc2cb856500ce000c08c812d024e34ec75f8e910f260174015953d058e)))) (q (q (ReplayFast.packedGroup 6 0x1360268053971201160228052809b0134017835106ae2dca029c04d171d01160268053008a28c2029c053009a2e342368207005e56e43dd835706a2007cae28b7080a70944026c04d00a600ac144405380a601440184053805e01340da805b01ca119c2f5853b0c823f8c34c80510f5a0062026c02f040e01345c5846d00a628bc1ab8351003e2dbc0b894c307aa015c5c193a50f761edc39d874310aa2ddc8e082eb268613f45bf405380a200ac582404d808a013404b802f145a014c02dc357003d014e320802f06a22db433187ac809b00bc026824d06ae014400f8a2d06a219040a18b6c809f01440aa404d8ef61eec401804d040e11b40178357003e5b1430787b90ff2013c20b83d4809f00bc1a8805716d214bc01f404d805e0d5c00f86410cdd00fe320803e808f19dc1a383e0808b0d740174043802a27a201cc01f0a3e48b40064031840e081400c402f816a000c03885eb154d00761639408802b028c0188039003e00540aa80fd005603a40d48351003a00bcb5b813e803b0054018801c80730054018835701f900c6018803580460b12018c0010062007c0578015006206ac0a4815d006a0b9c8ea835e806b047427084dd102a0f4c05a825709ba0474003810c806300ac00a81ab014e4e9c0188035045205240b5813102a6123c0d4811d0a0a0b0c3188cd329ae5b041e182e9016100d68e3835e806300540a481ab04ae03fca0d81bf06be02d40c98010802b00c400a811d009d00c600a80a3013a000c7a4800700760f742188f3e802b00d408e808509ba00d495393a7023a001c00180a3033e383c04a842307a6083c220896f007239640218d731c26020482d905500621da48fb8629025e169402f80150f8a02fc2f085e30229010e0518003006a047401c8e5909ba4e9c707820f000e011c21a86291a4238542d2805f291a229c35485e1288900e682f84351c3d00d6001800700720f740ea80351e7e10d46f44039800e028c01d4005a5ba008c002400d9d0e156408d4005801a03f441f8004801b0d441ab800d003e008c01591c1014e2224193968e801b0d5c00f94c10056031a004c00d0056287401c801d003200240608097144500e600c80090182081c50785fd05be1714511400980560064103846b108e288c7cd85eb0aaa1e9c3dd87b9141e1e743b9843f087a0fcc01c844126ea0ebc1de8a1b003a07b403585c503de035c06c858d0d3e17e42fb84f5022600240224039803211ac1038a230aaa1ef43f787b70eee3e6c50b80dd0bf654c443883af086d006617c81a70072007c0b9822b0c8217ac233853b0032016c33a838c8033069c115853b05f217ac01c801f02e61904012830f2c8e15048d6865324f60ea47d0801922a900feb04868e80730d5c0de402589561414255803f00a65aa41849205009a010c3dd879708ea195401c81450c860094231852909821e5404a9199233e146405c40258c8600e4184803f009a010c3dd8803020a0094029920503121e5c23a8145000e018424d84690a6e13041d281c306124b74a5a8201017a0d8c06a80ef11f6121c05440538c86013402187bb1006041401284ab0612195401c814500a50186321804d00861eec4018105004a00fc25583090caa00e40a296a900a70f5c45d83511419013601f84ab0612195401c81450c8608ac02687bb0f721ef440187f90fde0414012818900a6070c24d820100c20be43ca91190aea0a8415492dd00160254421406185f200e40a280f308ce1a5c88c82a905420bbc96e405389565aa402d83d7021d00fe25583090caa00e40a28643007e009408288070f7e010c026c2f9045614e4233854c8087081cb8c960314f100960ce8a4910a2214c526846d0a72446451b8024807f12ac9c9849d000e0ef41e683d90f2a02ea01cc4ab0a0a00e4115853709560c24321865513d200fc0ce879b0cc604140dd82a11002078c39b80a1067900fe17c84ab061224e40c4803f0a9a44643dd87b90f7a0a843cb87f90fde4de4261857508ea0aa49c99317077a01b201fc18908b21e541de96c1000e535c1428053009a0aba01cc5370c86081c97d87bb0f2e200c261810508ea00fc52480390f2a59340db40398c8614dc10392fb0f76200c082803f14921e5c261847509560c2432a89e9007207540db849d000e54d201fc6430a6e081c97d87bb10060414262839508da00fc88c8a3700862144012ca431426038401240438a6e190c10392fb0f761e5c26184750f6e1ddc255850503124e4cb6083af2a620d44500403f8c8614dc10392fb0f761e5c2618475100604143db877709562934282818927265b040e6403987824662012d317144d007e01c8051004a0b6c00f808d007e0b04adc87b90ff21edc3d28743040a018c03082f700724c5c179805705ca07cc04986770bce17ac30b800303d60acc121804300d1018e0468061007e0bdc012801f05060e442fe806305820814159835100ae0b9416580930cc6227201fc03f00c7014401c403f80c600fc01c802505b6007c520801104da3d64adc4063807e01945b2403f804a019401f80b5012d00fe046835d00ca0d440318387007d018e16d801f2b721ef43f780670a76018a033c8d70049018e0328061004a0b6c00f806316b90196032852902f22372032c07900724c5c03b8065066a007c01285530f72) (q (ReplayFast.packedGroup 6 0x110401781fd0746553403884c70b3e0314037800d001e0e9c03687570eb21aa43e9948d280e00c2007c039006e004ca45800e807f140c00c4035800e09aa014c045006a00a4a1186c30d524efc04a401f807e007a004c2c7001100be460802e805b0c24054400d801a00b203dc407005d01e618480d280ef0c24a0f4075858e02d202cc059005d01ce21c802e80e30c246df406f801a3a0a036c00d1aa501ae184808e80d30b1c19c406786120bfa032c02f06124d42031c30925150186184923c80bb1f54017405b858e330202ad347005d014e18482c710410136184934f005d012e16c802e808f0c249164045801a3d2a021c00d1e590106140802e807300347bd4037801a3dd201ac00d1a9500c60068f80805300347a0402586120c12011c2c70521008607a802e802f00347c14013801a3df2007c16d001b0054007803d07c6008400682190815003e00780710042005c0d48012802f005400780710042005c006821911e1008600f800f0061005e0078019002e0d6400f40178006003c41f800f00e2086416280230027003410c8217106e008401e80170c1e004a007c357003e003410c800f002600f400a851e8027003410c851b02c206a4009400f803e003c00f800d043200940d4809b006a02a2012c01f043209f4012400f8052008c015801f001a20dc007943d09561952014c219058a0054012c00d0432085c010825b002d00861858122802f003485083171da9004e0068319009500360068013006100360068111001a005c2cc91e926da13940ef40178042004e00b800d07c60864003835704d646d405480128043007c015800d07c6086401082c500aa4d8c273853e802f0444006c219002e00f4b3f81a90c5a00fc00f80250032063400680fd0082245c2b4400d804a006400b862d007e003498b835306010096006803f002e086401e800723c24f5c98b922d035218cc00f80a90432001c015803b004a0c5c1e98342804b00acadd82aa802f00540148017007e00341638129004900a600b803f001a0b1c12f8015004b08646fc801f0056001c0248559043e01bc03986fb063a478c7e9805d047a0cd401c8042802f00fc00f8017002a008610c855911120584747860f00e1005e01f802b001a001c10c91e1002a007c10c80390049003610c803f003e005c05a800d007a00a2006c03f003e005c05a80370b160864010800d0032063400a80418056001c10c88890c66010418b80f91d650106015800700de3cdc7d94021802e02d401f801f004200f410c8029802a2222010c0150056005c05a803f003e001c10c804911120104a738021050d005e01f801f000e086401484ab001a09ac01e801703e2008c01b80cd0659005e10c800704d600f41a88038801b12ac00f89530682062c9b6800d026a4d8c00b82fc8053005401f801f0052010e015803d004b50f401240298432001c024802b007e007c135967f1982087c37e943d0fa600a418b8eb31dd23bd4b448ef2807f0d5c018c359003100a6015821902c20aac878968921c9003e10c800e804b086460a400f801e0c5c72f400f884201ca000c03d07c60004456800f003d006601f80190086009404f832300e20d2c00f8641030617ac1dd87ac804b0d7c01f8019013e0094021832300e20cbc0148555157a1edc0c185eb0156000c3058046804b00fc012804300320c8c0188070807f00940218019013e011456e8053009a2b44705801100ae0d2c1368ae9003e06e41c083710e8e1d0c48080b31006203401f40538032010c012804515ba027c1b481c500e20c8c0b4832f1202014c98b92dd005e02f49934053830624041978169158a198c0b8838f038a01c45688e0b00a61a3c319825905d657fc39e873b0fde0f2c9b085fb005e2b6402b829a80a7198c0388813101a1cec1f093990bfa17ec11c802f268e2b62022c09f064612ac31f804d1c1601141a580010a7a2404562868f0a1a204a022c4ab008a007a026d317016a0132012c0250306014c00c802b00e211b402d80611502027c0148e8880c30064021802b00b62a0c04f834b003e0e04b3b405b802a0012021c05b00e205bc44c889715ea060c0308ad7003201942a987b70e860044136809f00c6007c038816f08da010c02b8aef0cfa0dcc27e81648087007c57189e70085018e038816f08da018a032c07102de11b444b889903d2016c0308ad703722bbc04f8057298a2b8c0a5801f00c70d2c0148aca80c30a4c0ba805fa62e00ba02dc02b1525014e01582b480634c5c01780b511b500960158a8c8033027c01280710032281c236803100a64c5c4ff8a0d0cee0fb40c191b7053e4ba43db83810c7e1e9400f86830696015c14d8a05263a2802029c02b13f101364808002804b009400480b5107e000a004c02506ba0022012c051004a02d40388a07006200bc2fe85c514190096017804d14e20d5c53b801f004a1a0c53c8641006214ec03a84fd14d1013600c80db0bfa11ac16f800301e217ac018835714f6004400f802504da299416680570e46263c3df854e808b195400a81c6805f0114029804d07aa08fc017835d00be28ac00f835100b6080c0a5966d16d501360268b85005e0d74515805b00be007c1a88b6b171219048e0805705d62e042f595ff0cea14d40fa405f86ae00ba02dc045170d010e32a814b0085) (ReplayFast.packedGroup 4 0xb72011c02b004500260158351003e000400a8009005a008e0028022804b00ac012402d8406236c012402984ce00a2000c001005900160008004806b0004085403180021002017c0010539009600080e880470004ab44021800201aa00ec00100fd006e0009518802f000415a401380020ac2008c00116a9003e0008b1e801b000459b400b951a0006005803d07c6007c00688ad04ca018413d8001124601d400d805d00be01540128349128a140428183e92532277408f8392801b005400f800b007a222428f82eb07d20f64421800d00ea01ca006c00b007a097c2dc8375062a01e422080550086005c77b8a670011002e00a800d00a2004400f80ed0026008403a801d000e002c12b82272132003c439401d8026004400f800d01da008403a835100a20b1428f8067008e076ca498035003a363c02d8053010603da010d2b31112038c00592dd2132008c2b980628027003400f80ed00a20134009800b03ae52540ef401380220104162851f01a20bbc03281bf0272076c01092452925003e0c38504801b007c006800b25ba015c0ef80112146527c007806900ee5b1c700400f8022015ca4f800d00164e1484c8007003e0164025814f076e01ea006c007007e0d44162827d2cfe007c255804904d613f402b8011293e0ecc1e98095076e))) (q (ReplayFast.packedGroup 2 0xf4c1ee8028800f00ac000800a800b0064000c02500560004002846d005d00160158011000300ac00f801500020d440048005000e007401a803b00aa116401182070aaa1eec401800d0c820414ae58033001e13f4076400d804a00ac10385550f7a1fbc117800c8047008c00f4005803e00041a88015000a) (q (ReplayFast.packedGroup 1 0x4a002c02b0002005c015800106a200c2000c02b003e00140008015009e001c00d80330a060082003c025000a013c003846d004e0fa40d68015031a) (ReplayFast.packedGroup 0 0x12802b0002001402780030bd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35594 : (runProg 6 (evenMask 217) (s35594,get4 s35594 0) p35594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u124 := (R u128 (R u108 (R u92 Z3116 92) 108) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s35594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R Z7421 u118 118),(R u1 Z3 1)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z4929 u20 20),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1887,(R Z5846 u126 126),Z1887,Z1887⟩,⟨(R u63 Z2821 63),(R Z6932 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4232 u20 20),(R Z7551 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1053,(R Z5195 u20 20),Z1053,Z1053⟩,⟨Z2096,Z6203,Z2096,Z2096⟩,⟨Z3184,Z7044,Z3184,Z3184⟩⟩,⟨⟨Z364,(R Z4414 u124 124),(R Z7705 u94 94),Z364⟩,⟨Z1283,(R Z5323 u112 112),Z1283,Z1283⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6643,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3493,Z7145,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z550 79),(R Z4747 u112 112),Z7807,(R u79 Z550 79)⟩,⟨Z1507,(R Z5499 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2543 49),Z6808,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3689,(R Z7263 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7451 u118 118),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R Z4950 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1933 38),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2917 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4258,(R (R Z7586 u94 94) u118 118),(R u1 Z201 1)⟩,⟨Z1083,(R (R Z5218 u20 20) u112 112),Z1083,Z1083⟩,⟨Z2130,(R Z6363 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3242 63),Z7073,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4488,(R (R Z7730 u94 94) u118 118),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1317 92),Z5347,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2343 u111 111),(R Z6717 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3540,(R Z7170 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u108 Z595 108),Z4786,(R Z7838 u118 118),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5529 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6840,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3722,(R Z7288 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4044 u124 124),(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4978 u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨Z2978,(R Z6991 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u38 Z263 38),(R Z4306 u124 124),Z7605,(R u38 Z263 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5240 u20 20),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2157 u44 44),(R Z6507 u94 94),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3341,(R (R Z7093 u88 88) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z452 65),Z4656,Z7748,(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),(R Z5401 u124 124),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u78 Z2381 78),Z6738,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3579,(R Z7206 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4814,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u100 Z1798 100),(R (R Z5581 u112 112) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6873,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3763,Z7322,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R (R Z7529 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z1006,(R Z5039 u120 120),Z1006,Z1006⟩,⟨Z2038,Z6107,Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z7016,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4366 u126 126),Z7631,(R u15 Z318 15)⟩,⟨Z1198,(R (R Z5296 u20 20) u124 124),Z1198,Z1198⟩,⟨(R u108 Z2177 108),Z6567,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3415,(R Z7124 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4716 u112 112) u124 124),(R Z7774 u118 118),(R u78 Z497 78)⟩,⟨Z1447,(R Z5427 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6779 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,Z7226,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z726 15),(R Z4886 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1857 100),(R (R Z5702 u112 112) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u38 Z2756 38),Z6898,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3811,Z7369,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7436 u94 94),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4934 u20 20) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5850 u120 120) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,Z6943,Z2862,Z2862⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4242 u20 20) u120 120),(R Z7561 u88 88),(R u100 Z176 100)⟩,⟨Z1070,(R Z5202 u20 20),Z1070,Z1070⟩,⟨Z2107,(R Z6227 u118 118),Z2107,Z2107⟩,⟨Z3195,Z7049,Z3195,Z3195⟩⟩,⟨⟨Z370,(R Z4420 u126 126),(R Z7711 u94 94),Z370⟩,⟨Z1288,Z5327,Z1288,Z1288⟩,⟨Z2300,Z6663,Z2300,Z2300⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z557 79),(R Z4768 u20 20),(R Z7815 u118 118),(R u79 Z557 79)⟩,⟨(R Z1525 u14 14),(R (R Z5505 u112 112) u126 126),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u49 Z2547 49),Z6814,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3699,Z7269,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3954,Z7473,(R u65 Z30 65)⟩,⟨Z903,Z4959,Z903,Z903⟩,⟨(R u38 Z1937 38),Z5967,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2932 49),Z6962,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4264,Z7590,(R u65 Z221 65)⟩,⟨Z1087,(R Z5222 u20 20),Z1087,Z1087⟩,⟨Z2135,(R (R Z6393 u88 88) u118 118),Z2135,Z2135⟩,⟨Z3318,Z7078,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z411 1),(R Z4504 u120 120),Z7734,(R u1 Z411 1)⟩,⟨Z1324,(R Z5351 u126 126),Z1324,Z1324⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨Z3547,Z7181,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z606 108),Z4794,(R Z7849 u118 118),(R u108 Z606 108)⟩,⟨(R u100 Z1752 100),(R Z5564 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2606 49),Z6845,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3737,(R Z7292 u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R (R Z7515 u88 88) u94 94),(R u65 Z64 65)⟩,⟨Z960,(R Z4988 u120 120),Z960,Z960⟩,⟨Z2004,Z6051,Z2004,Z2004⟩,⟨Z2987,Z6995,Z2987,Z2987⟩⟩,⟨⟨(R u78 Z281 78),Z4314,Z7612,(R u78 Z281 78)⟩,⟨Z1130,(R (R Z5245 u20 20) u124 124),Z1130,Z1130⟩,⟨(R u108 Z2164 108),(R (R Z6527 u94 94) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨Z473,(R Z4672 u126 126),Z7753,Z473⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5406 u124 124),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3598,(R Z7211 u88 88),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z658 79),(R Z4822 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R Z5585 u120 120) u126 126),Z1817,Z1817⟩,⟨(R u100 Z2689 100),(R Z6883 u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3769,(R Z7344 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4114 u124 124),(R Z7535 u88 88),(R u65 Z118 65)⟩,⟨(R u92 Z1016 92),(R Z5044 u120 120),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u38 Z2045 38),Z6131,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3073,Z7021,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z334 79),Z4372,(R Z7690 u94 94),(R u79 Z334 79)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5303 u20 20) u112 112),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2182,Z6587,Z2182,Z2182⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4724 u120 120) u124 124),Z7781,(R u78 Z504 78)⟩,⟨Z1455,Z5438,Z1455,Z1455⟩,⟨(R u113 Z2528 113),Z6789,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3651,(R Z7241 u94 94),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z731 15),(R Z4894 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5819 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u38 Z2765 38),(R Z6903 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3823,(R Z7395 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R (R Z7442 u94 94) u118 118),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4938,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1925 38),(R (R Z5858 u112 112) u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2875,(R (R Z6948 u88 88) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4246 u20 20) u124 124),(R Z7565 u88 88),(R u100 Z183 100)⟩,⟨Z1075,(R (R Z5206 u20 20) u124 124),Z1075,Z1075⟩,⟨Z2113,Z6267,Z2113,Z2113⟩,⟨(R Z3199 u64 64),(R Z7054 u88 88),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z378,Z4448,(R (R Z7716 u94 94) u118 118),Z378⟩,⟨Z1296,Z5334,Z1296,Z1296⟩,⟨Z2314,(R Z6695 u118 118),Z2314,Z2314⟩,⟨Z3506,Z7157,Z3506,Z3506⟩⟩,⟨⟨Z576,(R Z4772 u20 20),(R Z7821 u118 118),Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6829 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3706,Z7274,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3992,(R Z7488 u118 118),(R u1 Z36 1)⟩,⟨Z912,(R Z4965 u126 126),Z912,Z912⟩,⟨(R u38 Z1941 38),Z5991,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2961 u123 123) u125 125),Z6970,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z4292,(R Z7595 u118 118),(R u65 Z232 65)⟩,⟨Z1091,(R Z5229 u20 20),Z1091,Z1091⟩,⟨Z2143,(R Z6407 u94 94),Z2143,Z2143⟩,⟨Z3322,(R (R Z7084 u88 88) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z434 65),Z4624,(R Z7739 u118 118),(R u65 Z434 65)⟩,⟨Z1334,(R Z5362 u126 126),Z1334,Z1334⟩,⟨(R u38 Z2353 38),Z6727,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3559,(R Z7191 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z630 15),(R Z4798 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z5569 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z6856,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3745,(R Z7307 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R (R (R Z7520 u88 88) u94 94) u118 118),(R u65 Z68 65)⟩,⟨Z966,(R Z4998 u112 112),Z966,Z966⟩,⟨(R Z2025 u111 111),Z6071,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3012 u124 124) u126 126),Z7000,(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4322,Z7617,(R u78 Z290 78)⟩,⟨Z1167,(R (R Z5254 u20 20) u112 112),Z1167,Z1167⟩,⟨Z2168,Z6539,Z2168,Z2168⟩,⟨Z3375,Z7103,Z3375,Z3375⟩⟩,⟨⟨(R Z482 u14 14),(R Z4688 u124 124),Z7758,(R Z482 u14 14)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5412 u112 112) u120 120),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6754,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3604,(R Z7216 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u78 Z704 78),(R Z4834 u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u100 Z1848 100),(R Z5640 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2705 49),Z6888,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3793,(R (R Z7351 u94 94) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4192 u20 20),(R Z7539 u88 88),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z5051 u112 112) u120 120),Z1037,Z1037⟩,⟨(R u100 Z2063 100),Z6147,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3125 63),(R Z7032 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4396,(R (R Z7695 u94 94) u118 118),(R u79 Z343 79)⟩,⟨Z1259,(R (R (R Z5307 u20 20) u112 112) u120 120),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6603,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3460,Z7133,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4732 u124 124) u126 126),(R Z7794 u118 118),(R u15 Z518 15)⟩,⟨Z1471,(R Z5442 u126 126),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3670,Z7249,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4900 u112 112) u126 126),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u100 Z1867 100),(R Z5828 u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u38 Z2770 38),Z6913,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3830,(R Z7402 u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z7446,(R u65 Z20 65)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨(R u38 Z1929 38),(R (R Z5864 u112 112) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2884 u64 64),(R Z6952 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z188,(R (R Z4251 u20 20) u126 126),(R Z7580 u94 94),Z188⟩,⟨Z1079,(R Z5210 u20 20),Z1079,Z1079⟩,⟨Z2121,Z6327,Z2121,Z2121⟩,⟨(R u63 Z3237 63),(R Z7068 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z392,(R Z4460 u120 120),(R Z7722 u94 94),Z392⟩,⟨Z1306,(R Z5339 u126 126),Z1306,Z1306⟩,⟨Z2326,(R Z6711 u118 118),Z2326,Z2326⟩,⟨Z3522,Z7162,Z3522,Z3522⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4782 u20 20) u124 124),Z7829,(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5518 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6835 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3716,Z7279,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4028,(R Z7494 u88 88),(R u1 Z40 1)⟩,⟨Z917,Z4973,Z917,Z917⟩,⟨(R u38 Z1945 38),Z6015,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2969,(R Z6985 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z239 65),(R Z4299 u112 112),Z7599,(R u65 Z239 65)⟩,⟨Z1095,(R (R Z5233 u20 20) u124 124),Z1095,Z1095⟩,⟨Z2153,(R Z6441 u118 118),Z2153,Z2153⟩,⟨Z3326,(R Z7088 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z446 65),(R Z4636 u112 112),Z7744,(R u65 Z446 65)⟩,⟨Z1356,Z5397,Z1356,Z1356⟩,⟨Z2360,Z6731,Z2360,Z2360⟩,⟨Z3574,(R Z7200 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z634 15),(R Z4810 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R Z5577 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6866,Z2647,Z2647⟩,⟨Z3759,(R Z7313 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,Z4092,(R Z7524 u88 88),Z87⟩,⟨Z999,(R Z5032 u112 112),Z999,Z999⟩,⟨Z2030,Z6091,Z2030,Z2030⟩,⟨(R Z3016 u126 126),Z7012,(R Z3016 u126 126),(R Z3016 u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z4352,Z7627,(R u15 Z305 15)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z5288 u20 20) u112 112),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u108 Z2173 108),Z6557,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3395,(R Z7118 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z486 78),(R Z4704 u124 124),(R Z7766 u118 118),(R u78 Z486 78)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z5416 u120 120) u126 126),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u49 Z2511 49),Z6763,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4846 u120 120),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5652 u124 124) u126 126),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2719 49),Z6893,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3799,Z7359,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R Z4200 u20 20),(R Z7546 u88 88),Z146⟩,⟨Z1046,(R (R Z5055 u120 120) u126 126),Z1046,Z1046⟩,⟨Z2087,Z6167,Z2087,Z2087⟩,⟨(R u63 Z3137 63),(R Z7039 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z353,(R Z4408 u112 112),(R Z7701 u94 94),Z353⟩,⟨Z1268,(R (R (R Z5311 u20 20) u120 120) u126 126),Z1268,Z1268⟩,⟨(R u108 Z2219 108),(R Z6623 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3467,Z7138,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z539 79),Z4738,Z7800,(R u79 Z539 79)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5490 u112 112),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u113 Z2539 113),(R Z6803 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3682,Z7254,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z741 15),(R Z4921 u20 20),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1875 38),(R (R Z5836 u120 120) u126 126),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2811 63),(R Z6921 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3847,(R (R Z7409 u88 88) u118 118),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z7422,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4930 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R (R Z5847 u112 112) u120 120),Z1897,Z1897⟩,⟨(R u63 Z2823 63),(R Z6935 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4236 u20 20),(R Z7553 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1057,(R Z5196 u20 20),Z1057,Z1057⟩,⟨Z2102,Z6207,Z2102,Z2102⟩,⟨Z3185,Z7045,Z3185,Z3185⟩⟩,⟨⟨Z365,(R Z4415 u124 124),(R Z7708 u94 94),Z365⟩,⟨Z1285,(R Z5324 u120 120),Z1285,Z1285⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6647 u118 118),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3495,Z7148,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u120 120),Z7812,(R u79 Z551 79)⟩,⟨Z1509,(R Z5501 u124 124),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6810,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3691,Z7264,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3918,Z7452,(R u65 Z26 65)⟩,⟨Z889,(R Z4951 u126 126),Z889,Z889⟩,⟨(R u38 Z1934 38),Z5955,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),(R Z6958 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4259,(R Z7587 u94 94),(R u1 Z211 1)⟩,⟨Z1084,(R (R Z5219 u20 20) u120 120),Z1084,Z1084⟩,⟨Z2131,(R Z6373 u88 88),Z2131,Z2131⟩,⟨(R u63 Z3244 63),Z7074,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4492,(R Z7731 u94 94),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1318 92),(R Z5348 u112 112),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6718,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3542,Z7171,Z3542,Z3542⟩⟩,⟨⟨(R u108 Z600 108),Z4787,Z7839,(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5530 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6841,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3724,Z7289,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u126 126),(R (R Z7512 u88 88) u94 94),(R u1 Z45 1)⟩,⟨Z948,Z4979,Z948,Z948⟩,⟨Z1978,Z6035,Z1978,Z1978⟩,⟨Z2981,Z6992,Z2981,Z2981⟩⟩,⟨⟨(R Z268 u14 14),(R Z4307 u124 124),Z7609,(R Z268 u14 14)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5242 u20 20),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2159 u44 44),(R Z6511 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3351,(R Z7094 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z455,(R Z4660 u112 112),Z7750,Z455⟩,⟨(R u92 Z1370 92),(R Z5402 u126 126),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z6741,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3589,(R Z7207 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4818,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u100 Z1799 100),(R (R Z5582 u112 112) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6879 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3764,(R Z7330 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u112 112),(R Z7530 u88 88),(R u65 Z115 65)⟩,⟨(R u92 Z1010 92),(R Z5040 u124 124),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2039,Z6111,Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z7018,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4368 u126 126),(R Z7632 u118 118),(R u15 Z320 15)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5297 u20 20) u126 126),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2178 108),Z6571,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3417,(R Z7125 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4720 u112 112) u126 126),Z7775,(R u78 Z498 78)⟩,⟨Z1452,(R Z5429 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6782 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3644,(R Z7238 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z727 15),(R Z4888 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5704 u112 112) u126 126),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2761 38),(R Z6899 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3813,Z7370,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7437 u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4935 u20 20) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z5851 u120 120) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2866,(R Z6944 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4243 u20 20) u120 120),(R (R Z7562 u88 88) u118 118),(R u100 Z177 100)⟩,⟨Z1071,(R Z5203 u20 20),Z1071,Z1071⟩,⟨Z2108,Z6231,Z2108,Z2108⟩,⟨Z3196,Z7050,Z3196,Z3196⟩⟩,⟨⟨Z372,Z4424,(R Z7712 u94 94),Z372⟩,⟨Z1293,Z5328,Z1293,Z1293⟩,⟨Z2301,(R Z6667 u118 118),Z2301,Z2301⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩,⟨⟨Z562,(R Z4769 u20 20),Z7816,Z562⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5506 u120 120) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u49 Z2548 49),Z6815,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3701,(R Z7270 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3966 u124 124),(R Z7477 u118 118),(R u65 Z32 65)⟩,⟨Z904,(R Z4962 u112 112),Z904,Z904⟩,⟨(R u38 Z1938 38),Z5971,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2946 113),Z6964,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4266,Z7591,(R u65 Z225 65)⟩,⟨Z1088,(R Z5223 u20 20),Z1088,Z1088⟩,⟨Z2136,(R (R Z6395 u88 88) u118 118),Z2136,Z2136⟩,⟨Z3319,Z7079,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z414 1),(R Z4508 u124 124),Z7735,(R u1 Z414 1)⟩,⟨(R u92 Z1328 92),Z5356,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2349,Z6723,Z2349,Z2349⟩,⟨Z3551,(R Z7186 u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R Z4795 u112 112),Z7850,(R u108 (R u92 Z607 92) 108)⟩,⟨(R u100 Z1753 100),(R Z5565 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2608 49),(R Z6846 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3738,(R Z7293 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R (R Z7516 u88 88) u94 94),(R u65 Z65 65)⟩,⟨Z961,(R Z4989 u124 124),Z961,Z961⟩,⟨Z2007,(R Z6059 u94 94),Z2007,Z2007⟩,⟨Z2989,Z6997,Z2989,Z2989⟩⟩,⟨⟨(R u78 Z284 78),Z4316,Z7614,(R u78 Z284 78)⟩,⟨Z1133,(R (R Z5246 u20 20) u126 126),Z1133,Z1133⟩,⟨(R u108 Z2165 108),(R Z6531 u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3357,Z7099,Z3357,Z3357⟩⟩,⟨⟨Z475,Z4676,Z7755,Z475⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z5407 u126 126),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6750 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3601,(R Z7212 u88 88),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z659 79),(R Z4823 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1845 100),(R (R Z5586 u124 124) u126 126),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2695 u120 120) u124 124),Z6884,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3771,(R Z7345 u94 94),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u124 124),(R Z7536 u88 88),(R u65 Z126 65)⟩,⟨(R Z1019 u88 88),(R Z5047 u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z2046 38),Z6135,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7024,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z335 79),Z4374,(R Z7691 u94 94),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z5304 u20 20) u120 120),Z1235,Z1235⟩,⟨Z2187,Z6591,Z2187,Z2187⟩,⟨Z3434,Z7129,Z3434,Z3434⟩⟩,⟨⟨Z509,(R (R Z4725 u120 120) u126 126),Z7786,Z509⟩,⟨Z1466,(R Z5439 u112 112),Z1466,Z1466⟩,⟨(R u113 Z2529 113),(R Z6791 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3661,(R Z7245 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z732 15),(R Z4897 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5820 u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u38 Z2767 38),(R Z6906 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3826,(R Z7397 u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R Z7443 u94 94),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4939,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1926 38),(R (R Z5859 u112 112) u126 126),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2878,(R Z6949 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4247 u20 20) u124 124),(R (R Z7566 u88 88) u118 118),(R u100 Z185 100)⟩,⟨Z1076,(R (R Z5207 u20 20) u126 126),Z1076,Z1076⟩,⟨Z2115,Z6271,Z2115,Z2115⟩,⟨(R Z3200 u64 64),Z7055,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z379,Z4452,(R Z7717 u94 94),Z379⟩,⟨Z1297,(R Z5336 u112 112),Z1297,Z1297⟩,⟨Z2316,Z6699,Z2316,Z2316⟩,⟨Z3517,Z7159,Z3517,Z3517⟩⟩,⟨⟨(R Z586 u28 28),(R Z4776 u20 20),Z7822,(R Z586 u28 28)⟩,⟨Z1659,Z5514,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z6830 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3707,Z7275,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R (R Z7490 u88 88) u94 94),(R u1 Z37 1)⟩,⟨Z913,Z4967,Z913,Z913⟩,⟨(R u38 Z1942 38),Z5995,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,(R Z6982 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4296,Z7596,(R u65 Z233 65)⟩,⟨Z1092,(R Z5230 u20 20),Z1092,Z1092⟩,⟨Z2144,Z6411,Z2144,Z2144⟩,⟨Z3323,(R Z7085 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z437 65),Z4628,Z7740,(R u65 Z437 65)⟩,⟨(R Z1339 u94 94),(R Z5393 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2354,Z6728,Z2354,Z2354⟩,⟨Z3560,Z7195,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z631 15),Z4799,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1786 u36 36),(R Z5571 u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3749,(R (R Z7309 u88 88) u94 94),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R (R Z7521 u88 88) u94 94),(R u65 Z69 65)⟩,⟨Z967,(R Z4999 u120 120),Z967,Z967⟩,⟨(R (R Z2027 u111 111) u119 119),Z6075,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R Z3013 u124 124) u126 126),Z7002,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4340,Z7620,(R Z296 u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5255 u20 20) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2169,Z6543,Z2169,Z2169⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩,⟨⟨Z483,(R Z4692 u126 126),Z7763,Z483⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5413 u112 112) u124 124),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2478 u64 64),Z6756,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,Z7217,Z3613,Z3613⟩⟩,⟨⟨(R u78 Z706 78),(R Z4835 u120 120),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5647 u112 112) u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6890 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3794,(R Z7352 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4194 u20 20),(R Z7542 u88 88),(R u65 Z130 65)⟩,⟨Z1039,(R (R Z5052 u112 112) u124 124),Z1039,Z1039⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6155,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u63 Z3126 63),(R Z7034 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4400,(R Z7696 u94 94),(R u79 Z344 79)⟩,⟨Z1260,(R (R (R Z5308 u20 20) u112 112) u124 124),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z6615,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3463,Z7134,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z519 15),(R Z4734 u20 20),(R Z7796 u118 118),(R u15 Z519 15)⟩,⟨Z1473,(R Z5450 u112 112),Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R Z6796 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3672,Z7250,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4901 u120 120) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R (R Z5832 u112 112) u120 120),Z1871,Z1871⟩,⟨(R u38 Z2773 38),Z6914,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3831,(R Z7404 u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7447,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4946,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1930 38),(R (R Z5865 u112 112) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2885 u64 64),(R Z6953 u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z194,(R (R Z4252 u20 20) u126 126),(R Z7581 u94 94),Z194⟩,⟨Z1080,(R Z5214 u20 20),Z1080,Z1080⟩,⟨Z2122,(R Z6343 u118 118),Z2122,Z2122⟩,⟨(R u63 Z3238 63),Z7069,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4464 u124 124),(R Z7727 u94 94),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,⟨Z3524,Z7167,Z3524,Z3524⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4783 u20 20) u126 126),(R Z7830 u118 118),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5519 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6836 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3718,(R Z7281 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4032,(R Z7497 u88 88),(R u1 Z41 1)⟩,⟨Z934,(R Z4975 u112 112),Z934,Z934⟩,⟨(R u38 Z1947 38),Z6019,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2972,(R Z6988 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z244,(R Z4300 u112 112),Z7601,Z244⟩,⟨Z1096,(R (R Z5234 u20 20) u126 126),Z1096,Z1096⟩,⟨Z2154,(R Z6443 u118 118),Z2154,Z2154⟩,⟨Z3327,(R Z7089 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z447 65),(R Z4640 u120 120),Z7745,(R u65 Z447 65)⟩,⟨(R Z1362 u28 28),Z5398,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u38 Z2362 38),(R Z6734 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3575,(R Z7202 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z643 u14 14),(R Z4811 u124 124),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1791,(R Z5578 u120 120),Z1791,Z1791⟩,⟨Z2652,(R Z6867 u118 118),Z2652,Z2652⟩,⟨Z3760,(R Z7317 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4096,(R Z7525 u88 88),Z88⟩,⟨Z1000,(R Z5033 u120 120),Z1000,Z1000⟩,⟨(R u38 Z2032 38),(R Z6095 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z3017 u124 124) u126 126),Z7013,(R (R Z3017 u124 124) u126 126),(R (R Z3017 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4356 u112 112),(R Z7628 u118 118),(R u15 Z308 15)⟩,⟨Z1185,(R (R Z5289 u20 20) u120 120),Z1185,Z1185⟩,⟨(R u108 Z2174 108),Z6559,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3399,(R Z7119 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z491 78),(R Z4708 u126 126),Z7767,(R u78 Z491 78)⟩,⟨(R u92 Z1434 92),(R (R Z5417 u124 124) u126 126),(R u92 Z1434 92),(R u92 Z1434 92)⟩,⟨(R u49 Z2514 49),(R Z6768 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3637,Z7223,Z3637,Z3637⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4876,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5690 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2724,Z6894,Z2724,Z2724⟩,⟨Z3800,(R Z7360 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z152,(R Z4204 u20 20),(R Z7548 u88 88),Z152⟩,⟨Z1048,(R (R Z5056 u124 124) u126 126),Z1048,Z1048⟩,⟨Z2089,(R Z6179 u88 88),Z2089,Z2089⟩,⟨(R u63 Z3138 63),Z7040,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z356,(R Z4410 u120 120),(R Z7702 u94 94),Z356⟩,⟨Z1273,(R (R (R Z5312 u20 20) u124 124) u126 126),Z1273,Z1273⟩,⟨(R (R Z2241 u111 111) u123 123),Z6627,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3488,Z7139,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z543 79),Z4739,(R Z7801 u118 118),(R u79 Z543 79)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5491 u120 120),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u113 Z2540 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3684,(R Z7255 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z747 79),(R Z4922 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),(R (R Z5837 u124 124) u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2814 63),Z6922,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3848,(R Z7410 u88 88),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7434 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4932 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R (R Z5848 u112 112) u124 124),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z173,(R (R Z4240 u20 20) u112 112),(R (R Z7555 u88 88) u118 118),Z173⟩,⟨Z1058,(R Z5200 u20 20),Z1058,Z1058⟩,⟨Z2104,Z6219,Z2104,Z2104⟩,⟨Z3186,Z7046,Z3186,Z3186⟩⟩,⟨⟨Z366,(R Z4416 u124 124),(R Z7709 u94 94),Z366⟩,⟨Z1286,(R Z5325 u124 124),Z1286,Z1286⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6651,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3496,Z7149,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u124 124),(R Z7813 u118 118),(R u79 Z555 79)⟩,⟨Z1518,(R (R Z5503 u112 112) u120 120),Z1518,Z1518⟩,⟨(R u49 Z2545 49),Z6811,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3694,Z7265,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3922,Z7470,(R u65 Z27 65)⟩,⟨Z901,Z4952,Z901,Z901⟩,⟨(R u38 Z1935 38),Z5959,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2921 49),(R Z6960 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4260,Z7588,(R u1 Z212 1)⟩,⟨Z1085,(R (R Z5220 u20 20) u124 124),Z1085,Z1085⟩,⟨Z2133,(R Z6379 u88 88),Z2133,Z2133⟩,⟨(R (R u63 Z3247 63) u64 64),Z7075,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z406,Z4496,(R (R Z7732 u94 94) u118 118),Z406⟩,⟨Z1322,(R Z5349 u120 120),Z1322,Z1322⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6720 u94 94),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3545,(R Z7172 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4791,Z7841,(R u108 (R u92 Z601 92) 108)⟩,⟨Z1712,(R Z5562 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6842,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3733,(R Z7290 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4056 u20 20),(R (R Z7513 u88 88) u94 94),(R u65 Z62 65)⟩,⟨Z949,Z4984,Z949,Z949⟩,⟨Z2001,Z6043,Z2001,Z2001⟩,⟨Z2983,Z6993,Z2983,Z2983⟩⟩,⟨⟨(R u78 Z275 78),(R Z4308 u124 124),(R Z7610 u118 118),(R u78 Z275 78)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5243 u20 20) u112 112),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2162 u44 44),(R Z6519 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3352,(R Z7096 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z4664 u120 120),Z7751,Z459⟩,⟨(R u92 Z1375 92),(R Z5404 u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6742,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3591,(R Z7208 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z656 79),Z4819,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1800 100),(R (R Z5583 u112 112) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6880,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3765,Z7331,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4110 u120 120),(R Z7532 u88 88),(R u65 Z116 65)⟩,⟨(R u92 Z1011 92),(R Z5041 u126 126),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2040,(R Z6115 u88 88),Z2040,Z2040⟩,⟨(R u63 Z3036 63),Z7019,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4369,(R Z7688 u94 94),(R u79 Z328 79)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5300 u20 20) u120 120),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2179,Z6575,Z2179,Z2179⟩,⟨Z3418,(R (R Z7126 u94 94) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4721 u120 120) u124 124),Z7779,(R u78 Z502 78)⟩,⟨Z1453,(R Z5430 u126 126),Z1453,Z1453⟩,⟨(R u113 Z2526 113),Z6783,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3647,(R Z7239 u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z728 15),(R Z4890 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5706 u120 120) u126 126),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2763 38),Z6900,(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3814,(R Z7381 u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z7440 u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4936 u20 20) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5853 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,Z6945,Z2871,Z2871⟩⟩,⟨⟨Z178,(R (R Z4244 u20 20) u120 120),(R Z7563 u88 88),Z178⟩,⟨Z1072,(R (R Z5204 u20 20) u112 112),Z1072,Z1072⟩,⟨Z2109,Z6255,Z2109,Z2109⟩,⟨Z3197,(R Z7051 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z375,Z4440,(R Z7714 u94 94),Z375⟩,⟨Z1294,Z5332,Z1294,Z1294⟩,⟨Z2312,Z6671,Z2312,Z2312⟩,⟨Z3503,Z7155,Z3503,Z3503⟩⟩,⟨⟨Z565,(R Z4770 u20 20),(R Z7817 u118 118),Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5507 u120 120) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6816 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3703,Z7271,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R Z7484 u118 118),(R u65 Z34 65)⟩,⟨Z908,(R Z4963 u120 120),Z908,Z908⟩,⟨(R u38 Z1939 38),(R Z5975 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2947 113),Z6968,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4268,Z7593,(R u65 Z226 65)⟩,⟨Z1089,(R Z5227 u20 20),Z1089,Z1089⟩,⟨Z2141,(R Z6399 u88 88),Z2141,Z2141⟩,⟨Z3320,(R Z7080 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z415 1),(R Z4510 u126 126),Z7737,(R u1 Z415 1)⟩,⟨(R u92 Z1329 92),(R Z5359 u112 112),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u38 Z2350 38),Z6724,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3553,Z7187,Z3553,Z3553⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z4796 u120 120),(R Z7851 u118 118),(R u108 (R u92 Z611 92) 108)⟩,⟨(R Z1763 u102 102),Z5567,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2609 49),Z6847,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3739,(R Z7296 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R (R Z7518 u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z964,(R Z4990 u126 126),Z964,Z964⟩,⟨Z2010,Z6063,Z2010,Z2010⟩,⟨Z2990,Z6998,Z2990,Z2990⟩⟩,⟨⟨Z285,Z4318,Z7615,Z285⟩,⟨Z1153,(R Z5251 u20 20),Z1153,Z1153⟩,⟨(R u108 Z2166 108),Z6535,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3359,Z7100,Z3359,Z3359⟩⟩,⟨⟨(R Z480 u14 14),(R Z4680 u112 112),Z7756,(R Z480 u14 14)⟩,⟨(R u92 Z1422 92),(R Z5409 u120 120),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6751,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3602,(R (R Z7213 u88 88) u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z660 79),(R Z4824 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5634 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2700,Z6886,Z2700,Z2700⟩,⟨Z3773,(R Z7346 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u126 126),(R (R Z7537 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z1023,(R Z5049 u124 124),Z1023,Z1023⟩,⟨Z2050,Z6139,Z2050,Z2050⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),Z7026,(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z4376,(R Z7693 u94 94),(R u79 Z340 79)⟩,⟨Z1236,(R (R Z5305 u20 20) u124 124),Z1236,Z1236⟩,⟨Z2189,(R Z6595 u118 118),Z2189,Z2189⟩,⟨Z3437,Z7130,Z3437,Z3437⟩⟩,⟨⟨Z512,(R (R Z4726 u120 120) u126 126),(R Z7792 u118 118),Z512⟩,⟨Z1469,(R Z5440 u120 120),Z1469,Z1469⟩,⟨(R u113 Z2530 113),Z6792,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3663,(R (R Z7246 u94 94) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4898 u112 112) u120 120),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1863 100),Z5823,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2768,Z6907,Z2768,Z2768⟩,⟨Z3827,(R (R Z7400 u88 88) u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7444,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4940,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1927 38),(R (R Z5860 u120 120) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2880 u64 64),(R Z6950 u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4248 u20 20) u124 124),(R Z7578 u94 94),(R u100 Z186 100)⟩,⟨Z1077,(R Z5208 u20 20),Z1077,Z1077⟩,⟨Z2116,Z6283,Z2116,Z2116⟩,⟨(R Z3201 u64 64),(R Z7057 u94 94),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z380,(R Z4456 u112 112),(R Z7720 u94 94),Z380⟩,⟨Z1298,(R Z5337 u120 120),Z1298,Z1298⟩,⟨Z2318,(R Z6703 u118 118),Z2318,Z2318⟩,⟨Z3519,Z7160,Z3519,Z3519⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4780 u20 20) u112 112),Z7827,(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6831 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3708,(R Z7276 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R Z7491 u88 88),(R u1 Z38 1)⟩,⟨Z914,Z4971,Z914,Z914⟩,⟨(R u38 Z1943 38),Z6003,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2966,(R Z6983 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),(R Z4297 u112 112),Z7597,(R u65 Z237 65)⟩,⟨Z1093,(R (R Z5231 u20 20) u112 112),Z1093,Z1093⟩,⟨Z2145,Z6423,Z2145,Z2145⟩,⟨Z3324,(R Z7086 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),Z4632,Z7741,(R u65 Z440 65)⟩,⟨Z1341,(R Z5394 u120 120),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z6729 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3561,Z7198,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z632 15),Z4806,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1787 u36 36),(R Z5574 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6861 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3756,(R Z7310 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R Z7522 u88 88),(R u65 Z70 65)⟩,⟨Z969,(R Z5000 u124 124),Z969,Z969⟩,⟨(R (R Z2028 u111 111) u119 119),Z6079,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R Z3014 u124 124) u126 126),Z7008,(R (R Z3014 u124 124) u126 126),(R (R Z3014 u124 124) u126 126)⟩⟩,⟨⟨Z300,Z4344,(R Z7621 u118 118),Z300⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z5256 u20 20) u124 124),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2171,Z6547,Z2171,Z2171⟩,⟨Z3392,(R Z7105 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z484 u14 14),(R Z4696 u112 112),(R Z7764 u118 118),(R Z484 u14 14)⟩,⟨(R u92 Z1428 92),(R (R Z5414 u112 112) u126 126),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6757,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,Z7218,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z715 78),(R Z4837 u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u100 Z1850 100),(R (R Z5650 u120 120) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2707 49),Z6891,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3795,Z7354,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z139,(R Z4197 u20 20),(R (R Z7544 u88 88) u118 118),Z139⟩,⟨Z1044,(R (R Z5053 u112 112) u126 126),Z1044,Z1044⟩,⟨Z2083,Z6159,Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z7035,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4404,(R Z7697 u94 94),(R u79 Z346 79)⟩,⟨Z1262,(R (R (R Z5309 u20 20) u112 112) u126 126),Z1262,Z1262⟩,⟨Z2215,Z6617,Z2215,Z2215⟩,⟨Z3464,(R Z7135 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z524 15),Z4735,Z7797,(R u15 Z524 15)⟩,⟨Z1490,(R Z5451 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6799 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3675,Z7251,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4902 u120 120) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1873 38),(R (R Z5833 u112 112) u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2775,(R Z6915 u118 118),Z2775,Z2775⟩,⟨Z3832,(R Z7407 u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7449,(R u65 Z23 65)⟩,⟨(R Z886 u20 20),(R Z4948 u112 112),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 Z1931 38),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R Z6955 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z199 1),Z4254,(R Z7584 u94 94),(R u1 Z199 1)⟩,⟨Z1081,(R Z5215 u20 20),Z1081,Z1081⟩,⟨Z2125,Z6347,Z2125,Z2125⟩,⟨(R u63 Z3239 63),(R Z7071 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4468 u126 126),(R (R Z7728 u94 94) u118 118),(R Z401 u80 80)⟩,⟨Z1308,Z5345,Z1308,Z1308⟩,⟨Z2339,Z6714,Z2339,Z2339⟩,⟨Z3525,(R Z7168 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z593,Z4784,Z7831,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5520 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3719,Z7282,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4036 u112 112),(R Z7498 u88 88),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4976 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1948 38),(R Z6023 u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2976,(R Z6989 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z247,(R Z4304 u120 120),(R Z7603 u118 118),Z247⟩,⟨Z1108,(R Z5235 u20 20),Z1108,Z1108⟩,⟨Z2155,(R Z6495 u94 94),Z2155,Z2155⟩,⟨Z3328,(R Z7091 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R Z4644 u124 124),(R Z7746 u118 118),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),(R Z5399 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u38 Z2365 38),Z6735,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3577,(R (R Z7204 u88 88) u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4812 u126 126),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u100 Z1796 100),(R Z5579 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),Z6868,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3761,(R (R Z7318 u88 88) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R Z7527 u88 88),(R u1 Z91 1)⟩,⟨(R u92 Z1004 92),(R Z5035 u126 126),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u38 Z2033 38),Z6099,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3019 63),(R Z7014 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4360 u120 120),Z7629,(R u15 Z309 15)⟩,⟨Z1186,(R (R Z5294 u20 20) u112 112),Z1186,Z1186⟩,⟨(R u108 Z2175 108),(R Z6561 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3412,(R Z7120 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4710 u112 112) u120 120),(R Z7768 u118 118),(R u78 Z492 78)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z5418,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R u49 Z2515 49),Z6776,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3639,Z7224,Z3639,Z3639⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4879 u112 112),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5698 u112 112),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2745 113),Z6895,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3803,Z7363,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4208 u20 20),(R Z7549 u88 88),(R Z162 u20 20)⟩,⟨Z1051,(R Z5193 u20 20),Z1051,Z1051⟩,⟨Z2090,Z6195,Z2090,Z2090⟩,⟨(R u63 Z3140 63),(R Z7042 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,(R Z4412 u120 120),(R (R Z7703 u94 94) u118 118),Z359⟩,⟨Z1274,Z5313,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6631,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3489,(R Z7143 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z544 79),Z4744,Z7802,(R u79 Z544 79)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5492 u124 124),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2541,(R Z6805 u88 88),Z2541,Z2541⟩,⟨Z3686,Z7256,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z748 79),(R Z4923 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5839 u112 112),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6925,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3849,(R Z7412 u94 94),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7435 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4933 u20 20) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R (R Z5849 u112 112) u126 126),Z1912,Z1912⟩,⟨Z2860,Z6939,Z2860,Z2860⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4241 u20 20) u120 120),(R Z7556 u88 88),(R u100 Z174 100)⟩,⟨Z1063,(R Z5201 u20 20),Z1063,Z1063⟩,⟨Z2105,Z6223,Z2105,Z2105⟩,⟨Z3194,Z7047,Z3194,Z3194⟩⟩,⟨⟨Z369,(R Z4418 u126 126),(R (R Z7710 u94 94) u118 118),Z369⟩,⟨Z1287,(R Z5326 u126 126),Z1287,Z1287⟩,⟨Z2295,Z6659,Z2295,Z2295⟩,⟨Z3498,(R Z7150 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u126 126),Z7814,(R u79 Z556 79)⟩,⟨(R Z1522 u32 32),(R (R Z5504 u112 112) u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2546 49),Z6812,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3697,Z7268,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3950,(R Z7472 u118 118),(R u65 Z28 65)⟩,⟨Z902,Z4953,Z902,Z902⟩,⟨(R u38 Z1936 38),Z5963,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2926 49),Z6961,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4262,Z7589,(R u1 Z213 1)⟩,⟨Z1086,(R (R Z5221 u20 20) u126 126),Z1086,Z1086⟩,⟨Z2134,(R Z6387 u88 88),Z2134,Z2134⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z408 1),(R Z4500 u112 112),Z7733,(R u1 Z408 1)⟩,⟨Z1323,(R Z5350 u124 124),Z1323,Z1323⟩,⟨(R (R Z2347 u111 111) u125 125),Z6721,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3546,(R Z7177 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u92 Z605 92),Z4792,(R Z7842 u118 118),(R u92 Z605 92)⟩,⟨(R Z1736 u36 36),(R Z5563 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6844,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3735,Z7291,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R (R Z7514 u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z951,(R Z4987 u112 112),Z951,Z951⟩,⟨Z2002,(R Z6047 u88 88),Z2002,Z2002⟩,⟨Z2984,Z6994,Z2984,Z2984⟩⟩,⟨⟨Z276,(R Z4310 u126 126),Z7611,Z276⟩,⟨Z1129,(R (R Z5244 u20 20) u120 120),Z1129,Z1129⟩,⟨(R u108 Z2163 108),(R Z6523 u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3353,Z7097,Z3353,Z3353⟩⟩,⟨⟨Z463,(R Z4668 u124 124),(R Z7752 u118 118),Z463⟩,⟨Z1381,(R Z5405 u120 120),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3593,(R Z7209 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z657 79),Z4821,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R Z5584 u120 120) u124 124),Z1809,Z1809⟩,⟨(R u100 Z2683 100),(R Z6881 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3767,(R Z7343 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u120 120),(R Z7533 u88 88),(R u65 Z117 65)⟩,⟨Z1012,(R Z5043 u112 112),Z1012,Z1012⟩,⟨(R u38 Z2044 38),(R Z6127 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3037 63),(R Z7020 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4371,(R Z7689 u94 94),(R u79 Z331 79)⟩,⟨(R Z1205 u20 20),(R (R Z5302 u20 20) u126 126),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6579,Z2180,Z2180⟩,⟨Z3420,(R Z7127 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4722 u120 120) u124 124),(R Z7780 u118 118),(R u78 Z503 78)⟩,⟨Z1454,Z5436,Z1454,Z1454⟩,⟨(R u113 Z2527 113),Z6786,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3649,(R Z7240 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z730 15),(R Z4891 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1860 100),(R (R Z5707 u124 124) u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2764,Z6902,Z2764,Z2764⟩,⟨Z3816,(R Z7386 u118 118),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7441 u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4937,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R (R Z5857 u112 112) u120 120),Z1923,Z1923⟩,⟨Z2872,(R Z6946 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z179,(R (R Z4245 u20 20) u124 124),(R (R Z7564 u88 88) u118 118),Z179⟩,⟨Z1074,(R (R Z5205 u20 20) u120 120),Z1074,Z1074⟩,⟨Z2110,Z6259,Z2110,Z2110⟩,⟨(R Z3198 u64 64),Z7052,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z377,Z4444,(R Z7715 u94 94),Z377⟩,⟨Z1295,Z5333,Z1295,Z1295⟩,⟨Z2313,Z6691,Z2313,Z2313⟩,⟨Z3505,(R Z7156 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z567,(R Z4771 u20 20),Z7819,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5508 u124 124) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6817,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3704,Z7272,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,(R Z3984 u20 20),(R Z7486 u118 118),Z35⟩,⟨Z911,(R Z4964 u124 124),Z911,Z911⟩,⟨(R u38 Z1940 38),(R Z5987 u94 94),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),(R Z6969 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4288,Z7594,(R u65 Z227 65)⟩,⟨Z1090,(R Z5228 u20 20),Z1090,Z1090⟩,⟨Z2142,(R Z6405 u94 94),Z2142,Z2142⟩,⟨Z3321,(R Z7082 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z426 1),(R Z4512 u126 126),Z7738,(R u1 Z426 1)⟩,⟨(R u92 Z1330 92),(R Z5361 u124 124),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2351,Z6725,Z2351,Z2351⟩,⟨Z3557,(R Z7188 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z618,(R Z4797 u124 124),(R Z7852 u118 118),Z618⟩,⟨Z1765,(R Z5568 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6854 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3742,(R Z7305 u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R (R Z7519 u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z965,Z4995,Z965,Z965⟩,⟨(R (R Z2024 u111 111) u119 119),Z6067,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2991,(R Z6999 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u78 Z287 78),Z4320,(R Z7616 u118 118),(R u78 Z287 78)⟩,⟨Z1154,(R Z5252 u20 20),Z1154,Z1154⟩,⟨Z2167,Z6537,Z2167,Z2167⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨(R Z481 u14 14),(R Z4684 u120 120),(R Z7757 u118 118),(R Z481 u14 14)⟩,⟨(R u92 Z1423 92),(R Z5410 u124 124),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2476 u44 44),(R Z6753 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3603,(R Z7214 u88 88),Z3603,Z3603⟩⟩,⟨⟨(R u78 Z702 78),(R Z4825 u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u100 Z1847 100),(R Z5635 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2701 49),(R Z6887 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3774,(R Z7350 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4190 u20 20),(R Z7538 u88 88),(R u65 Z128 65)⟩,⟨Z1025,(R Z5050 u126 126),Z1025,Z1025⟩,⟨(R Z2055 u36 36),Z6143,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7031,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z341 79),Z4392,(R Z7694 u94 94),(R u79 Z341 79)⟩,⟨Z1247,(R (R Z5306 u20 20) u126 126),Z1247,Z1247⟩,⟨Z2203,Z6599,Z2203,Z2203⟩,⟨Z3445,Z7131,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4728 u120 120) u126 126),Z7793,(R u15 Z513 15)⟩,⟨Z1470,(R Z5441 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z6793 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3668,(R Z7247 u94 94),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4899 u112 112) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5824 u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2769 38),Z6910,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3829,(R Z7401 u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7445,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4944,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1928 38),(R (R Z5862 u124 124) u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2883 u64 64),(R Z6951 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4249 u20 20) u126 126),(R Z7579 u94 94),(R u100 Z187 100)⟩,⟨Z1078,(R Z5209 u20 20),Z1078,Z1078⟩,⟨Z2119,Z6311,Z2119,Z2119⟩,⟨(R Z3203 u64 64),(R Z7066 u118 118),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z383,(R Z4458 u120 120),(R (R Z7721 u94 94) u118 118),Z383⟩,⟨Z1305,(R Z5338 u124 124),Z1305,Z1305⟩,⟨Z2319,Z6707,Z2319,Z2319⟩,⟨Z3521,(R Z7161 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4781 u20 20) u120 120),(R Z7828 u118 118),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5517 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),(R Z6832 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3710,Z7277,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R Z7492 u88 88),(R u1 Z39 1)⟩,⟨Z915,Z4972,Z915,Z915⟩,⟨(R u38 Z1944 38),Z6007,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2968,(R Z6984 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z238 65),(R Z4298 u112 112),Z7598,(R u65 Z238 65)⟩,⟨Z1094,(R (R Z5232 u20 20) u120 120),Z1094,Z1094⟩,⟨Z2146,Z6435,Z2146,Z2146⟩,⟨Z3325,(R Z7087 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),(R Z4633 u112 112),Z7742,(R u65 Z441 65)⟩,⟨Z1355,(R Z5395 u124 124),Z1355,Z1355⟩,⟨(R u38 Z2359 38),Z6730,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3572,Z7199,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z633 15),(R Z4809 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1788 u36 36),(R Z5575 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2645 u119 119) u123 123),Z6862,(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,⟨Z3758,(R Z7311 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R Z7523 u88 88),(R u65 Z71 65)⟩,⟨(R u92 Z998 92),(R Z5001 u126 126),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6087,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3015 u124 124),Z7009,(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4348,Z7622,(R u15 Z302 15)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z5257 u20 20) u126 126),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2172,Z6555,Z2172,Z2172⟩,⟨Z3394,Z7106,Z3394,Z3394⟩⟩,⟨⟨(R Z485 u14 14),(R Z4700 u120 120),Z7765,(R Z485 u14 14)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R (R Z5415 u120 120) u124 124),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R u49 Z2509 49),(R Z6762 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,Z7219,Z3632,Z3632⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4845 u112 112),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u100 Z1851 100),(R (R Z5651 u120 120) u126 126),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2717 49),Z6892,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3797,Z7355,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z141,(R Z4199 u20 20),(R Z7545 u88 88),Z141⟩,⟨Z1045,(R (R Z5054 u120 120) u124 124),Z1045,Z1045⟩,⟨Z2084,(R Z6163 u118 118),Z2084,Z2084⟩,⟨(R u63 Z3128 63),(R Z7036 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R Z4407 u112 112),(R Z7699 u94 94),Z349⟩,⟨Z1267,(R (R (R Z5310 u20 20) u120 120) u124 124),Z1267,Z1267⟩,⟨(R u108 Z2217 108),Z6619,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3465,Z7136,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z531 15),Z4737,Z7799,(R u15 Z531 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5452 u124 124),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),(R Z6802 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3680,Z7253,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4903 u124 124) u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1874 38),(R (R Z5834 u112 112) u126 126),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2808 63),Z6916,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3842,(R Z7408 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7450,(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z4949 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1932 38),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2914 49),(R Z6956 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4257,(R Z7585 u94 94),(R u1 Z200 1)⟩,⟨Z1082,(R Z5217 u20 20),Z1082,Z1082⟩,⟨Z2128,(R Z6361 u88 88),Z2128,Z2128⟩,⟨(R u63 Z3241 63),Z7072,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4484,(R Z7729 u94 94),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1316 92),Z5346,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6716,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩,⟨⟨(R u92 Z594 92),Z4785,(R Z7832 u118 118),(R u92 Z594 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5528 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6838 u94 94),Z2594,Z2594⟩,⟨Z3721,Z7287,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4040 u120 120),(R (R Z7499 u88 88) u118 118),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4977 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1950 38),Z6027,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2977,(R (R Z6990 u94 94) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u38 Z251 38),(R Z4305 u124 124),Z7604,(R u38 Z251 38)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5239 u20 20),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2156,(R Z6503 u94 94),Z2156,Z2156⟩,⟨Z3335,(R Z7092 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z450 65),(R Z4648 u126 126),Z7747,(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),(R Z5400 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2371 u14 14),(R Z6737 u94 94),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3578,(R Z7205 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4813,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u100 Z1797 100),(R Z5580 u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6870,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3762,(R Z7319 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R Z7528 u88 88),(R u1 Z92 1)⟩,⟨(R u92 Z1005 92),(R Z5038 u112 112),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u38 Z2034 38),Z6103,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4364 u124 124),(R Z7630 u118 118),(R u15 Z315 15)⟩,⟨Z1192,(R (R Z5295 u20 20) u120 120),Z1192,Z1192⟩,⟨(R u108 Z2176 108),(R Z6563 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3413,(R Z7121 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4712 u112 112) u120 120),Z7773,(R u78 Z496 78)⟩,⟨(R (R u92 Z1444 92) u124 124),Z5424,(R (R u92 Z1444 92) u124 124),(R (R u92 Z1444 92) u124 124)⟩,⟨(R u49 Z2518 49),(R Z6777 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3641,(R Z7225 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4880 u120 120),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u100 Z1856 100),(R Z5700 u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R Z2750 u118 118) u119 119) u125 125),Z6897,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,⟨Z3810,(R Z7368 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4224 u20 20),(R (R Z7550 u88 88) u118 118),(R Z163 u36 36)⟩,⟨Z1052,(R Z5194 u20 20),Z1052,Z1052⟩,⟨Z2093,Z6199,Z2093,Z2093⟩,⟨Z3182,Z7043,Z3182,Z3182⟩⟩,⟨⟨Z360,(R Z4413 u124 124),(R Z7704 u94 94),Z360⟩,⟨Z1282,Z5314,Z1282,Z1282⟩,⟨(R u108 Z2272 108),Z6639,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3491,Z7144,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z545 79),Z4746,Z7805,(R u79 Z545 79)⟩,⟨Z1505,(R Z5497 u124 124),Z1505,Z1505⟩,⟨(R u49 Z2542 49),(R Z6807 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3688,Z7258,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z751 79),(R Z4925 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R Z5843 u112 112),Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6930 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3854,Z7413,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35594 ok35594)
