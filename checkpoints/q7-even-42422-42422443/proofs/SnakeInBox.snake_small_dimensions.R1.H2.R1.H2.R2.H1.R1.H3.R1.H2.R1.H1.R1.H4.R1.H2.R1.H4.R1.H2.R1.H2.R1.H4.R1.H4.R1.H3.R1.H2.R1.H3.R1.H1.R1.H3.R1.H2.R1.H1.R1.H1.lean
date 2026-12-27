import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 8117540285406610391122) (lf 57349)) (node (lf 92487031301390908245950482) (lf 16912449576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1008918480139583560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 9932275724) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960357789828) (lf 12885450816) (lf 109960357789828) (lf 109960357789828)) (node (lf 67623924949035) (lf 15034056800) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 1080977168320561230) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 882786896194338836) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 113260637093966) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026932878448541828) (lf 1008892084881096732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345474209) (lf 11140849702) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 115461874925636) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 918839886764048400) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 112161863958574) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789404873) (lf 120953527591004) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 8117450199120411656248) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 1387172460663054386) (lf 12080283700) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 64327672045637) (lf 9298140907827865796680) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389332) (lf 884748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1206980094371930122) (lf 927831143905607708) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16980123829) (lf 16912449620) (lf 16980123829) (lf 16980123829)) (node (lf 9224371956933029609626) (lf 9298167937122211463254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 9002983966861419020308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 1080983764853276739) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489772093634) (lf 1135006070465789992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 14093639762) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 13556875338) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 1135019265948090384) (lf 417827) (lf 417827)) (node (lf 14765629642) (lf 8855337974269622157364) (lf 14765629642) (lf 14765629642)) (node (lf 137454927306954) (lf 101164197019656) (lf 137454927306954) (lf 137454927306954)) (node (lf 3457359) (lf 1098979471933440056) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 138550679928886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 138552156323924) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 108858899480588) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 864790095440904244) (lf 13892968591) (lf 13892968591)) (node (lf 1564847) (lf 810733698323644444) (lf 1564847) (lf 1564847)) (node (lf 139103322218715) (lf 127556167467103) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 13153894442) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 9664364560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852101) (lf 1135012667535654952) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 101159298072618) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 134154915053656) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174537) (lf 1080943083460100112) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 7600959383852160712768) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 7969822176946659196936) (lf 16175194319) (lf 16175194319)) (node (lf 3424597) (lf 107759387934788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7305658333200028598407) (lf 900809545336029200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136309) (lf 131954281152576) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 963883575726997582) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 115458653700116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 8855274910680699322396) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 778252) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 127555295051826) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 864770297587630096) (lf 270359) (lf 270359)) (node (lf 128107668906181) (lf 1080977167783411752) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 972886377539240006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 909828284765110314) (lf 3178809) (lf 3178809))) (node (node (lf 11142328850567594819598) (lf 10469965852) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033483997203) (lf 105561170018368) (lf 50033483997203) (lf 50033483997203)) (node (lf 13577380161132323242088) (lf 9002902895471056437256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277149) (lf 8560235114981610897478) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 90119) (lf 3244397) (lf 9003002018643323879512) (lf 90119)) (node (lf 102816619585683) (lf 11677630510) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 927851480038883400) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 1098959680723648524) (lf 16846315699) (lf 16846315699))) (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (node (lf 16845856947) (lf 13825114190) (lf 16845856947) (lf 16845856947)) (node (lf 121510733439179) (lf 1135024762163740756) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 8560172037099036901396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840616371454885892) (lf 113260637388878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 47834057990151) (lf 8855446047466539712540) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 13154222148) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 918844284810625040) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 828737101985054728) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211591) (lf 7748524324844804292664) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 12148170901) (lf 131953475846196) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632900) (lf 1135017065582624840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 882806686598234124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973579) (lf 1134996726765027356) (lf 1140973579) (lf 1140973579)) (node (lf 1482909) (lf 14362280022) (lf 1482909) (lf 1482909)) (node (lf 68725987057755) (lf 1080983765390327898) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 11140415526) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 131952335061104) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1135007169977434152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 14765514844) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 14764703824) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 963849490866536464) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 927840484922605620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868458) (lf 9127460872) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211601) (lf 8560280143281303289912) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 12482936890) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 117661435363414) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 134148203872268) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898509) (lf 100066497855542) (lf 44531361898509) (lf 44531361898509)) (node (lf 11806492703664705568800) (lf 112160655343644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766813) (lf 9127583752) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 14093533226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 131951059927056) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 1008916274136809512) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1044932977064927282) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 15570141288) (lf 3326251) (lf 3326251))) (node (node (lf 1333096278779019272) (lf 98966515908636) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62127843434513) (lf 8855337980866691924032) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 9002839845076273135624) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 9002956971651933814852) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293829) (lf 1008895936393117712) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737953542185) (lf 113263120072776) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426865737) (lf 113257751412814) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615707) (lf 9932996628) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 112163609141320) (lf 10403094675) (lf 10403094675)) (node (lf 11953868501719538221060) (lf 918844285615931420) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1843423) (lf 118753631862796) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 108863999754296) (lf 17248821441) (lf 17248821441))) (node (node (lf 188431) (lf 79170474672144) (lf 188431) (lf 188431)) (node (lf 1044953874296258756) (lf 8053751848) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454243881) (lf 1044946171204460618) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 1044936275599491114) (lf 3506491) (lf 3506491))) (node (node (lf 1071961176664227982) (lf 12214255656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 8855419045659984740416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 1044909887320621064) (lf 16175194345) (lf 16175194345)) (node (lf 3440993) (lf 972892974139195472) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1099005860212736104) (lf 1106053)) (node (lf 8929043885775664726162) (lf 11677925422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 981894675970031688) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 12348489740) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (node (lf 1581243) (lf 131955220676686) (lf 1581243) (lf 1581243)) (node (lf 121510733373595) (lf 123153356161108) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 972858889278717972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85771907383428) (lf 123158389325908) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821732469624815622) (lf 927837185984806952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 13154115652) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 118760544075846) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 900799098364952592) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 864790090139303988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 9002902921859335503928) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 16443187381) (lf 105565330604086) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587207) (lf 1080977173957705806) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908754100) (lf 945857082320945164) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9731956875) (lf 113260637044776) (lf 9731956875) (lf 9731956875)) (node (lf 1135012671697354908) (lf 14630715482) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 68725718605853) (lf 1135039055815180400) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 11140726822) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 9664004112) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 900825483422728232) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 15570108511) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 118761349382226) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 79172890951696) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 8265123228703135580212) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051)) (node (lf 3342673) (lf 9003056044246666379320) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 12483231802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 119860458618970) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 91269397528596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728588) (lf 981886984287633466) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1581217) (lf 1080949679992406044) (lf 1581217) (lf 1581217)) (node (lf 139103053652125) (lf 909801897895477256) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067553) (lf 884778) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 6641530507245635469328) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874249) (lf 113263388508200) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 891820484734795844) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 828753594659717158) (lf 3522863) (lf 3522863))) (node (node (lf 1333122668064743432) (lf 109961632350236) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 62128917192721) (lf 1008918479602712640) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)) (node (lf 3277145) (lf 9002983993249698086980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205152082650513412) (lf 10940022812) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11511308765289750364200) (lf 123158724870216) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987498056) (lf 9298122896727891165262) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980599027) (lf 7231952420594004721684) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 1080973872671359048) (lf 14161207443) (lf 14161207443)) (node (lf 125907840344261) (lf 8855337961075482624028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 14966489108) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 118759604551736) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 1134986279256391696) (lf 1319055) (lf 1319055)) (node (lf 1044953874296242312) (lf 1080987063388209192) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642313) (lf 990907373118521426) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 120953527566378) (lf 3440961) (lf 3440961))) (node (node (lf 16174669969) (lf 1671208) (lf 16174669969) (lf 16174669969)) (node (lf 133605361377491) (lf 1008911877701107776) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 945830695786921992) (lf 7986913395) (lf 7986913395)) (node (lf 3539297) (lf 1044953867785797712) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076821) (lf 1135017065582329928) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 14093533196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559947) (lf 89620666974236) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980074677) (lf 14630469716) (lf 16980074677) (lf 16980074677)) (node (lf 138003407855771) (lf 138546787582036) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 7969939277134040809492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 98966516703364) (lf 1008923975214694486) (lf 98966516703364) (lf 98966516703364)) (node (lf 127008023060679) (lf 927840484519739432) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 655423) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 134153707094086) (lf 3408145) (lf 3408145))) (node (node (lf 15101075617) (lf 981896878617214992) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 9298023803242437673012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 972878680488017976) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 119860458373204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 1098979471933243404) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 131952334995496) (lf 11745222795) (lf 11745222795)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 68725718556701) (lf 105015709261880) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 11140956198) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453641) (lf 963875879145439272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531652258) (lf 981863891657768976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 900819986669961270) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927727) (lf 828737101985300488) (lf 7449927727) (lf 7449927727)) (node (lf 3277139) (lf 8560181070686570725444) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 702640711203520528) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 12885590080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1135030265090900064) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 107762072190996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87970662170760) (lf 927847087293972544) (lf 87970662170760) (lf 87970662170760)) (node (lf 614467) (lf 8264925057125391384604) (lf 614467) (lf 614467)) (node (lf 9298167940976811278492) (lf 1044909887320743944) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034753) (lf 108863597101106) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832378013) (lf 8043483056850111528976) (lf 14832378013) (lf 14832378013)) (node (lf 110514274869385) (lf 13691191336) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 8117396146029278461990) (lf 3375413) (lf 3375413))) (node (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771728) (lf 963875879145603136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084186217) (lf 891787498379329544) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391835) (lf 945864778902536262) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110510650499205) (lf 12215148598) (lf 110510650499205) (lf 110510650499205)) (node (lf 105565532897460) (lf 13826097230) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034163414) (lf 9298140911126400680014) (lf 15034163414) (lf 15034163414)) (node (lf 16846315739) (lf 8117396136133673811988) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 13691805780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878649893058) (lf 981896879422521372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106390194929471084095471648) (lf 990873288258060308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 134152767569976) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 810727103401459728) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 918844286823890990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487820872) (lf 1044953867785855064) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 7305793459875714990136) (lf 3547567) (lf 3547567))) (node (node (lf 131954281660560) (lf 14630469672) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 1135012667536113728) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 9002983960264349253640) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 1098999263142838352) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 9002984000946279481426) (lf 90117)) (node (lf 102816619602099) (lf 98967723868206) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 1080976074177642568) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 828743699054886924) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960827576454) (lf 1671331) (lf 109960827576454) (lf 109960827576454)) (node (lf 11585104751532957909018) (lf 16107798640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104575551798932480008470554) (lf 1135020364117508174) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 7748515297854340235284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931262867980292) (lf 981897979403911246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1630279) (lf 1080949679992766492) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 1564714) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 118760409858116) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627507527822) (lf 7600923328666862616592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 963865983540953134) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789388489) (lf 127550597431391) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 8560172056890246201400) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 1387172460663054356) (lf 117659824472116) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 51132995510293) (lf 1008916275747618888) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 16375513100) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1206980094170578948) (lf 1008895937198424092) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1581213) (lf 119861129461846) (lf 1581213) (lf 1581213)) (node (lf 9224371956382669815962) (lf 8855446081551400173658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 8560280123490093989908) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 1080987066810892384) (lf 12282159239) (lf 12282159239)) (node (lf 7896134315035445444742) (lf 837769590141796392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 14497079384) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 134153975529546) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 927820693713305616) (lf 1368227) (lf 1368227)) (node (lf 14765629636) (lf 9298059832039456702516) (lf 14765629636) (lf 14765629636)) (node (lf 13429788193594314408036) (lf 107761266884616) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 9002956965054864048184) (lf 3490127) (lf 3490127)))) (node (node (node (lf 107762072748165) (lf 3441021) (lf 107762072748165) (lf 107762072748165)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 981902380201885782) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1098987168514752524) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 1008905283517022260) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581121) (lf 837755296490520604) (lf 1581121) (lf 1581121)) (node (lf 123709890977949) (lf 74773166129160) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 13288128554) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 112163608395816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 105015708942378) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 127558113624156) (lf 3195179) (lf 3195179))) (node (node (lf 57728185999399) (lf 1134986279257047056) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523123217) (lf 900825484228100160) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194287) (lf 8117396129536604045320) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 1098986069003206724) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 112161125957648) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 12885884992) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 981897974504915022) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 118757188632596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570207763) (lf 105564055994432) (lf 5570207763) (lf 5570207763)) (node (lf 1728707) (lf 837755300651417628) (lf 1728707) (lf 1728707)) (node (lf 778331) (lf 107758515421196) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 11946262578) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 900799095143464976) (lf 778273) (lf 778273)) (node (lf 119310502109321) (lf 1135020364117164072) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 101160438923306) (lf 3309881) (lf 3309881))) (node (node (lf 11745419407) (lf 138548935098396) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 8043744292016778559552) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992464) (lf 9002920909869565952008) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3318163) (lf 8560262136579375169606) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 9003056061838852423768) (lf 155655)) (node (lf 133603213631667) (lf 117659421818926) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 8265069196502723313736) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 11140382732) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812045835) (lf 14362894422) (lf 1812045835) (lf 1812045835)) (node (lf 16845856923) (lf 117661569302606) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139091) (lf 1008926169741606996) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 9002893894868871446548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981059645553156100) (lf 1135020366734786638) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 98531217821735768226848834) (lf 1080949680529866780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564909216) (lf 12819300408) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 900799095949033488) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 9298167915131978907694) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108541542600) (lf 1044909887320064008) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227975) (lf 7969885253729721565240) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 16443154611) (lf 12080578612) (lf 16443154611) (lf 16443154611)) (node (lf 102762974726248130400632852) (lf 113263388557390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 891813885987192844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 98966985670696) (lf 3154255887) (lf 3154255887)) (node (lf 2072757) (lf 138552827412566) (lf 2072757) (lf 2072757)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 101166210285606) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 864793387331960872) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 14764728412) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 15570108496) (lf 3391773) (lf 3391773))) (node (node (lf 30239321546759) (lf 981863889644453904) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644900102929432590) (lf 8265069185507607035956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517284) (lf 115457848393736) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 990893080339775544) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669463) (lf 119859250413626) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1135024767532761174) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1098993765584617484) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143082815497) (lf 1135007172595253302) (lf 18143082815497) (lf 18143082815497)) (node (lf 1441222253865320480) (lf 927827290380107804) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103322218701) (lf 860288693024784392) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105473) (lf 14496235562) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875818004) (lf 9664659472) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729259970569) (lf 1080973869248479272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 105015709139000) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 134155988795496) (lf 3359023) (lf 3359023))) (node (node (lf 1333122668064743462) (lf 100066027552796) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 62128917192777) (lf 900825486644019264) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 8117540277710028996676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40134926016521) (lf 1080953530431176720) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524816023605) (lf 13422461000) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 8265105228598277226574) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615675) (lf 134150351650836) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 927851485340483656) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 900805693018800156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1827035) (lf 7248535564) (lf 1827035) (lf 1827035)) (node (lf 1157563658807279808) (lf 111063023042616) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86441664369572614215221262) (lf 963849490866176016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 138546787287080) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 111057922941002) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 101162317971498) (lf 3350935) (lf 3350935))) (node (node (lf 1581231) (lf 12482723880) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 981890279936835648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 74774039101448) (lf 17248952553) (lf 17248952553)) (node (lf 3473761) (lf 1044950569250865232) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 8929061900174174208146) (lf 138550143057966) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 1008916274136907848) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 13153894412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (node (lf 12953542813) (lf 13825409102) (lf 12953542813) (lf 12953542813)) (node (lf 138003542139035) (lf 1135030259721961556) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 990873288056635412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98966516703378) (lf 131952334995540) (lf 98966516703378) (lf 98966516703378)) (node (lf 118211393167559) (lf 963865983540641832) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 13289119814) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 120959567364166) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 9298059812248247402512) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 7896071253637961613364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976939) (lf 7748299118475156291592) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 8560199078488010473528) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025301) (lf 13691699254) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 113263388852302) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706416615604) (lf 972878680487821324) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956871) (lf 10939433000) (lf 9731956871) (lf 9731956871)) (node (lf 532543) (lf 138553095848026) (lf 532543) (lf 532543)) (node (lf 68725987057749) (lf 105012488036360) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 118758396592166) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 98965710602256) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 112163071459368) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 884799) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 120960372670546) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 1134986279256752144) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 8855446060660679245876) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 9127690248) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 1098979471933669432) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1135026966556016730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 9932455956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728584) (lf 1080966176089964602) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2105537) (lf 85769960357916) (lf 2105537) (lf 2105537)) (node (lf 1135030266232520908) (lf 945830694914506760) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067521) (lf 16375513130) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345243) (lf 7379400270195359711248) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745161) (lf 13690896424) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 7231952430489609371686) (lf 3162419) (lf 3162419))) (node (node (lf 10994736874783047434250) (lf 13691486236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771784) (lf 927847081992372288) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946281) (lf 8560172030501967134728) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293529) (lf 8560280149878373056580) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9740205152083120300038) (lf 1335336) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987481672) (lf 8265123242996786741326) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16980599019) (lf 7305739396888977145876) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 113263389204558) (lf 12013756563) (lf 12013756563)) (node (lf 112713432342661) (lf 900805695434719260) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555800657) (lf 882786897200971796) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 120958627840056) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 7379481334988652527632) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 123153356161064) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1044950569250971730) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 1099005860212703274) (lf 3473729) (lf 3473729))) (node (node (lf 1581201) (lf 13825065000) (lf 1581201) (lf 1581201)) (node (lf 120410953375891) (lf 9298167925027583557696) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 9002956938666584981512) (lf 8255348851) (lf 8255348851)) (node (lf 3162467) (lf 118754504278096) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 64325255864371) (lf 109963242962996) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 8265105225299742343240) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 14496235532) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15944059559941) (lf 819744752848519196) (lf 15944059559941) (lf 15944059559941)) (node (lf 1532061) (lf 15033172052) (lf 1532061) (lf 1532061)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 8117513229723985657876) (lf 17249050869) (lf 17249050869))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 98961684070440) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 1564752) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 13556645962) (lf 3457297) (lf 3457297))) (node (node (lf 1008911880453062800) (lf 1008918476381487120) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849541) (lf 918844287226544180) (lf 121509793849541) (lf 121509793849541)) (node (lf 7181262891) (lf 91268592222216) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 990893079265935416) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 123158993305684) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147507) (lf 945863679390810124) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 10939727912) (lf 13892706443) (lf 13892706443)) (node (lf 1581247) (lf 16107110512) (lf 1581247) (lf 1581247)) (node (lf 12839492374438441861204) (lf 107764958093380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 134151559610406) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745223) (lf 981890277923356712) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 16375513183) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 120960775323736) (lf 3424553) (lf 3424553))) (node (node (lf 1035923583015338118) (lf 9298140877041540218896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 8855401025763917086774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 945863679390908484) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 89619861667856) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 131955086524528) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943288) (lf 108861583835156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 105558753935395) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 7084360458003596869660) (lf 680003) (lf 680003)) (node (lf 1135028616763637916) (lf 74774039224328) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 11946033202) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345237) (lf 702640714760290320) (lf 14832345237) (lf 14832345237)) (node (lf 128107668906183) (lf 138552156323880) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810471) (lf 119857237147676) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078722576) (lf 981890277923520576) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 7748524298456525225992) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490139) (lf 972886377069412422) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79174032212100) (lf 12483584058) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886417590) (lf 1671252) (lf 12886417590) (lf 12886417590)) (node (lf 14564376776) (lf 8855446074954330406990) (lf 14564376776) (lf 14564376776)) (node (lf 16846315707) (lf 8560117993903508357140) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 119860458971226) (lf 1220629) (lf 1220629)) (node (lf 918844288368394372) (lf 1008918477186793500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106390194929471083827036192) (lf 1044916484390510612) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 9297969740255699828752) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 900815588623450158) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807456308923179341512744) (lf 118754504335448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 882806687403638840) (lf 3178821) (lf 3178821))) (node (node (lf 1466419) (lf 15033172008) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 927853686846767176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 990866692060708872) (lf 16577896691) (lf 16577896691)) (node (lf 3178857) (lf 127550597431376) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 9003002015344788996178) (lf 155653)) (node (lf 100617462112403) (lf 105564793733166) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610195) (lf 112163608789064) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 882786895388639244) (lf 16577880243) (lf 16577880243))) (node (node (lf 109960827576452) (lf 1671363) (lf 109960827576452) (lf 109960827576452)) (node (lf 11585104751532957843482) (lf 1671288) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961242) (lf 981902372551442516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 10182981059645553156114) (lf 1008919577168183374) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 47833655336967) (lf 85769960718364) (lf 47833655336967) (lf 47833655336967)) (node (lf 1013431976714764448) (lf 778282) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 120959433146436) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 864770298930003984) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 8855401021365870575662) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080992019110461640) (lf 9126903816) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 9002893914660080746552) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 12416622771) (lf 119858847760436) (lf 12416622771) (lf 12416622771)) (node (lf 64327672045589) (lf 9298167929425630068808) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676543674628493180980) (lf 828753594659684364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206980094371930116) (lf 1080953531236483100) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 2072769) (lf 123159664394326) (lf 2072769) (lf 2072769)) (node (lf 1810525) (lf 1008926171352268890) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 9003001981259928535060) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 123156242038880) (lf 14429642887) (lf 14429642887)) (node (lf 8486430125394151096454) (lf 864791188308672552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 14496292952) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 14093533264) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 927820696129224720) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 112162266316852) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 108860778528776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539279) (lf 8560262128882793775160) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 13691732026) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 1008923977966157910) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 1098989367538040844) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 1441187619047669792) (lf 864776894657396764) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 139103053766861) (lf 666607518017028104) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 13556596778) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 119856431841296) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 927851479636181032) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155989721284) (lf 882803389875388466) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260715) (lf 14764834908) (lf 3260715) (lf 3260715))) (node (node (lf 57727112241161) (lf 10469310492) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 8043681241621995257920) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 8560117987306438590472) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 7969939303522319876164) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541129293831) (lf 927831143100301328) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524816023607) (lf 138551351017536) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 1008919572671791182) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 120956211920916) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 1613893) (lf 864776895999770652) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 108858027065356) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 134152364916786) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 112159850037264) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 123151745450024) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 1044943972181205062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 972878680487821354) (lf 3359035) (lf 3359035))) (node (node (lf 16040452263) (lf 11677319208) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 963875881427320896) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 945830694042075144) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375457) (lf 990900776921169990) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3309933) (lf 1098997064119713880) (lf 155659)) (node (lf 6863008549520194945170) (lf 123156980039726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 927851482454802504) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 344076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 1126004372998078618) (lf 119860592590926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 891794097328144404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626117) (lf 119857706909780) (lf 99516339626117) (lf 99516339626117)) (node (lf 98530627489893313900199942) (lf 9298239962830412316700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 12348809272) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 111063962566726) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 7896107262643771342864) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 7896026217641687826484) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957033582792) (lf 74774038544392) (lf 131957033582792) (lf 131957033582792)) (node (lf 3260743) (lf 8560181064089500958776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400518164) (lf 981897982155374670) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138554908754148) (lf 909828284765110284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 105564055535656) (lf 5301739535) (lf 5301739535)) (node (lf 16980025501) (lf 123159932829786) (lf 16980025501) (lf 16980025501)) (node (lf 68725718605909) (lf 1080987063925211232) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 107763280150566) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 138549404860536) (lf 6107144219) (lf 6107144219)) (node (lf 44535120453701) (lf 1008908577555300392) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 15570108479) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 884816) (lf 3490077) (lf 3490077))) (node (node (lf 56628540153895) (lf 1008885487811330064) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717255) (lf 1008905279020630068) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441600868452) (lf 118756383326216) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260753) (lf 9003002001051137835064) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 123157785346106) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1008926176989413466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1044956066809085964) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 864793393975787578) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581241) (lf 85767544438812) (lf 1581241) (lf 1581241)) (node (lf 123709890863261) (lf 882780300131205128) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067577) (lf 14764703786) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875817996) (lf 138548129792016) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333810761) (lf 109959216431144) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 101161445752888) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 16375513196) (lf 3440943) (lf 3440943))) (node (node (lf 1333122667058085896) (lf 102265050841116) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 53331750363153) (lf 927853686309896256) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 882780299124572168) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 8560262135479863541828) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205138888510980100) (lf 89619862323216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279119913) (lf 117661166649416) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584173128) (lf 8855401038958056620110) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255332443) (lf 828743699055067156) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161191059) (lf 981894680869027912) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 8043681221830785957916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 12819005460) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 12348686392) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1008885487810969616) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 981902372551442472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500754985) (lf 127550328922192) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 1098979471933243434) (lf 3375425) (lf 3375425))) (node (node (lf 1433745) (lf 12885426216) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 9298140903429819285568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 1098953083654373384) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490145) (lf 1098993765584617552) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 8929061901273685835922) (lf 100067638165556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 1080973869248577608) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 13288128524) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624369291) (lf 1335416) (lf 13624369291) (lf 13624369291)) (node (lf 16980123835) (lf 138552290541646) (lf 16980123835) (lf 16980123835)) (node (lf 138003407855819) (lf 131949449314388) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 1044916484390387732) (lf 16980599029) (lf 16980599029))) (node (node (lf 98966046916740) (lf 10939727956) (lf 98966046916740) (lf 98966046916740)) (node (lf 127007486189767) (lf 864790088797028392) (lf 127007486189767) (lf 127007486189767)) (node (lf 106994141370981130044981282) (lf 13288333382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 127556637229126) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 927853683088670736) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 8043645206227906461748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 7969660047360073564168) (lf 8255283307) (lf 8255283307)) (node (lf 3195211) (lf 909828287046959160) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 16443154581) (lf 113261912113206) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038939215151174) (lf 1135020369486250062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 990893079265738764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 117658683621416) (lf 11745239183) (lf 11745239183)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 105013293342740) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 120957419880486) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 100065222246416) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852103) (lf 927847081589604392) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 1564780) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 127557442535506) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 8265105194513416765456) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 9298239976024551850036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 134149546344456) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 891820483728162884) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 13691781184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1080987069562355808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 97866467393556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956873) (lf 102265521111098) (lf 9731956873) (lf 9731956873)) (node (lf 565315) (lf 1134992876326158364) (lf 565315) (lf 565315)) (node (lf 1008927827197264028) (lf 972852292678778888) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034801) (lf 101167015591986) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813397) (lf 702640712344371216) (lf 10805813397) (lf 10805813397)) (node (lf 119310502125765) (lf 123158993305640) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 945863680263340100) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 828753596270444582) (lf 3309875) (lf 3309875))) (node (node (lf 10994736881380117200906) (lf 113260167282716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502259728) (lf 8265069192104676802624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856946257) (lf 882780301003620360) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342681) (lf 9003002007648207601732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205152083120300036) (lf 11678277678) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 105565532897460) (lf 13422755912) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 8855419053356566134862) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599003) (lf 7748461254658811691028) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 13690896419) (lf 14161240211) (lf 14161240211)) (node (lf 125907571875973) (lf 9298059818845317169180) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095537232) (lf 945837291984273428) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227907) (lf 127555697705016) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 918829991159250960) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 1135030259721961512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129453998121) (lf 115455969452114) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 7231952437086679138354) (lf 3506497) (lf 3506497))) (node (node (lf 1974465) (lf 688168) (lf 1974465) (lf 1974465)) (node (lf 133605092909203) (lf 1080969471739166784) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 8560262102494514708488) (lf 7852679251) (lf 7852679251)) (node (lf 3195235) (lf 1098997064119550032) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 13691682868) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 8855419050058031251528) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 14764703756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887580933094851559428) (lf 837759151358033948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 2072763) (lf 16107044948) (lf 2072763) (lf 2072763)) (node (lf 8191345281055680184474) (lf 8855446079352376918102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 9002956945263654748180) (lf 17249050845) (lf 17249050845))) (node (node (lf 5838921751) (lf 1008926174237950042) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 1008905279020367912) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 778320) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 118760812511306) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 1080976070419546128) (lf 319523) (lf 319523)) (node (lf 120960038027460) (lf 900818887158333492) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943819) (lf 9127149576) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 1044936275599687736) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 131955086458964) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 972885277557686284) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 138549404860456) (lf 11745222791) (lf 11745222791)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 12839492374438441861148) (lf 115461539487826) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 11945787434) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 13691387920) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 1080969471201902632) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549)) (node (lf 3457321) (lf 127557845188696) (lf 3457321) (lf 3457321))) (node (node (lf 1035927981061849222) (lf 1008885489422041104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 900822185693216826) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 972885277557784644) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 1135039061183922288) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 111060607123476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1543675923) (lf 105564055699520) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 7379508363183486566428) (lf 1614019) (lf 1614019)) (node (lf 1135030266232406172) (lf 81370235961356) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8657969217) (lf 118759201898546) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084564) (lf 9297861653864642740240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125705) (lf 113255335444520) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 107759388057668) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 828753598149492774) (lf 3359031) (lf 3359031))) (node (node (lf 11142328850567594852390) (lf 123155772080156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 1008911876090396736) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 7969885227341442498568) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539291) (lf 1044943972181082182) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900799099506311300) (lf 12885426211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886417588) (lf 14362968150) (lf 12886417588) (lf 12886417588)) (node (lf 123159866687688) (lf 1008919574282502222) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250203) (lf 828743702544842772) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509587) (lf 123158993854560) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412634141899923931268) (lf 927827290783072284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 81371108990996) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 7379517363785671557136) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 927853685101936686) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751456828358694338600) (lf 1098997064119550015) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 7748515317645549535288) (lf 3195205) (lf 3195205))) (node (node (lf 32439284441139) (lf 16107044904) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 112163608494152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 9003056017858387312648) (lf 16846332147) (lf 16846332147)) (node (lf 3211625) (lf 1099005860212703312) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 8560280160873489334360) (lf 286725)) (node (lf 133602945179827) (lf 13691633710) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369429) (lf 1135019269706186824) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 945837291111350284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (node (lf 12550824091) (lf 16913105020) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825608357357895706) (lf 1008923970718318676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 8117450179329202356244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981059645083369476) (lf 1080977171206242382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 56630687948871) (lf 8855419025868775440412) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445746397716005191840) (lf 12819251250) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227913) (lf 127556503011396) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 8265006115321614434320) (lf 2214830097) (lf 2214830097)) (node (lf 129206375243915) (lf 8265123225404600696878) (lf 129206375243915) (lf 129206375243915)) (node (lf 131957033582820) (lf 747672307484426248) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162439) (lf 891813886658396216) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1080973869785677896) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187076642734132) (lf 1044926379994693644) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1171471) (lf 89620667629596) (lf 1171471) (lf 1171471)) (node (lf 16980123805) (lf 131955757547606) (lf 16980123805) (lf 16980123805)) (node (lf 53332555817045) (lf 9298167939321234718810) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 9003056024455457079316) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 14429905047) (lf 14429905047)) (node (lf 8486466154191170060422) (lf 1008906378532012072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 14967046232) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 14496235600) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 9298086833846011674640) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1135019268364009524) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329750628) (lf 111059801817096) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178833) (lf 972878681830260792) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 113262180548666) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1080981572004216918) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 127550328799244) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 100066497560630) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441222253865320504) (lf 900805692213231644) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 121510733389981) (lf 12818907144) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 655402) (lf 1958079) (lf 1958079))) (node (node (lf 18143888187405) (lf 123154966773776) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 109956800512040) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 972875382422962226) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 134155183489116) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999369) (lf 95667980976156) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 8265042170506912530496) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 828737105475076104) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 8117513256112264724548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133315338247) (lf 89619862028304) (lf 40133315338247) (lf 40133315338247)) (node (lf 66524279136297) (lf 13691846728) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 1080977167783460942) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615731) (lf 127553281785876) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 112163608395811) (lf 10134659219) (lf 10134659219)) (node (lf 11953940565910847266882) (lf 9298023790048298139676) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 778319) (lf 115455096930316) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 107764488110136) (lf 17248952513) (lf 17248952513))) (node (node (lf 221199) (lf 927820693310341136) (lf 221199) (lf 221199)) (node (lf 128107668906121) (lf 131948912214056) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243913) (lf 108858899685446) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 990893079265738794) (lf 3391803) (lf 3391803))) (node (node (lf 131403384938639) (lf 12080021544) (lf 131403384938639) (lf 131403384938639)) (node (lf 63228026183699) (lf 9298122889031309770816) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132188991568) (lf 972852292208951304) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3408225) (lf 9003056051943247773766) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 9003056064037875679324) (lf 77978150488493595035746308)) (node (lf 8929061901273753084066) (lf 131953073193006) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 9298086864632337252424) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 11945787404) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 16107044899) (lf 5033271307) (lf 5033271307)) (node (lf 12953542837) (lf 123159127523406) (lf 12953542837) (lf 12953542837)) (node (lf 138003542139083) (lf 1080987063388209236) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 945837291111841812) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 810733704834072708) (lf 123156241842260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217785703672605851654) (lf 810743593928343592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 13154902084) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 13288210502) (lf 3195149) (lf 3195149))) (node (node (lf 6509830161) (lf 8043681215233716191248) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 7084387492795500675124) (lf 129207314768011) (lf 129207314768011)) (node (lf 131957033566408) (lf 81372987424776) (lf 131957033566408) (lf 131957033566408)) (node (lf 3293511) (lf 891813888537444408) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 12416622741) (lf 102266795671606) (lf 12416622741) (lf 12416622741)) (node (lf 1761367) (lf 1008919579919646798) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 101160438923276) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 109962102112296) (lf 5301985295) (lf 5301985295)) (node (lf 2072733) (lf 131956025983066) (lf 2072733) (lf 2072733)) (node (lf 51133398294557) (lf 9298240000213807661152) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 108862791794726) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 102262634922024) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 15570821224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 16375513168) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 1080943082922999824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1080962874132299828) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 1044936275868319800) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418983) (lf 131953878499386) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1080983771027472474) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 1099005860212703244) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44532435656717) (lf 102265520816186) (lf 44532435656717) (lf 44532435656717)) (node (lf 17248559289) (lf 1008892084880736284) (lf 17248559289) (lf 17248559289)) (node (lf 139103322218653) (lf 891787499385962504) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 15570108458) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361557) (lf 702640709391581200) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852041) (lf 1135017065582231592) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 105015709368376) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 801731996492840998) (lf 3506479) (lf 3506479))) (node (node (lf 10920940896786378440712) (lf 105563585773596) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843385361) (lf 112163071623232) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 7748515291257270468616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227993) (lf 972885278900027460) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605864921497911300) (lf 1134996725959720976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524816023593) (lf 119860189937736) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900403601495457864) (lf 963883578008715342) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8255135803) (lf 1044916484390076436) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 1008916278633300040) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 8265042150715703230492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1827023) (lf 9932890132) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 115461069619256) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 1080943082922639376) (lf 1319063) (lf 1319063)) (node (lf 1044953874296258696) (lf 1008926169741606952) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500738633) (lf 972892974609006674) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 1044956066809085994) (lf 3408193) (lf 3408193))) (node (node (lf 1974447) (lf 13422362664) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 8855446067257749012544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 8560235080896750436360) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 990910671452045392) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 109959216529480) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 655372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 111061010333835) (lf 16912769148) (lf 111061010333835) (lf 111061010333835)) (node (lf 1532085) (lf 14362001492) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 1135039055815114836) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599005) (lf 1098959680724140052) (lf 16980599005) (lf 16980599005))) (node (node (lf 810733704834072708) (lf 138549404860500) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 113812943986823) (lf 900818886352863272) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 13556768842) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 13288439878) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 112159850397712) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 8855301945472603127860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 666607518889443336) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 945857082321141816) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 1098979476296319124) (lf 12214501430) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151126) (lf 117661435084884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908639412) (lf 1044936275599491084) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892722831) (lf 123156241842216) (lf 13892722831) (lf 13892722831)) (node (lf 516151) (lf 15033368672) (lf 516151) (lf 516151)) (node (lf 68725987057693) (lf 105015306608690) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 102264245534736) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874311) (lf 105558753935400) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 884831) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 14093746258) (lf 3211559) (lf 3211559))) (node (node (lf 819750800901554310) (lf 8265123208911926280208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 918844287360761910) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 6789149491433807593480) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 7969885260326791331908) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 113262583201856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 123158993502304) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 101165002326036) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715081) (lf 112163072270400) (lf 10805715081) (lf 10805715081)) (node (lf 581699) (lf 6641611578635998052380) (lf 581699) (lf 581699)) (node (lf 1135030266232520860) (lf 990866691188293640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 107764085456946) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 7895909104260166680592) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595147973) (lf 131955086458920) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 972885278027612228) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 7969822193439333613606) (lf 3326259) (lf 3326259))) (node (node (lf 1433647) (lf 10469670940) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 927847084408291392) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856913489) (lf 9002893888271801679880) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359067) (lf 9003056050843736145988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499207) (lf 12080930868) (lf 110510650499207) (lf 110510650499207)) (node (lf 105565532897460) (lf 138551887888456) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 981897976518230094) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980598971) (lf 7969822183543728963604) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 13691543636) (lf 14161436819) (lf 14161436819)) (node (lf 125907840311429) (lf 112160655704092) (lf 125907840311429) (lf 125907840311429)) (node (lf 106390194929471084095537184) (lf 972858889748545556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 12348915768) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 6862999522521609830416) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 138546787581992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500509225) (lf 990910671653404760) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 8560118010396182773810) (lf 3522881) (lf 3522881))) (node (node (lf 1974417) (lf 14362001448) (lf 1974417) (lf 1974417)) (node (lf 133605361344659) (lf 9298239982621621616704) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 972852293551194120) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 1044956066809086032) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 113261777895476) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 981894677983346760) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 15570108428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1206973497100812292) (lf 864780749122306076) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581237) (lf 983124) (lf 1581237) (lf 1581237)) (node (lf 9224371956933029675162) (lf 1008923972329013334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 8117540251321749930004) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159251) (lf 1080983764853276707) (lf 12282159251) (lf 12282159251)) (node (lf 118211393151111) (lf 1080962874132037672) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 14094426194) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 127556905664586) (lf 3522833) (lf 3522833))) (node (node (lf 352291) (lf 112159850692624) (lf 352291) (lf 352291)) (node (lf 13758972100) (lf 8043681235024925491252) (lf 13758972100) (lf 13758972100)) (node (lf 16846250187) (lf 97865662087176) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 101162318168120) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 12214796342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 13691191380) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 1098986069003108364) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 819754099167117364) (lf 13892706439) (lf 13892706439)) (node (lf 1564855) (lf 16912449656) (lf 1564855) (lf 1564855)) (node (lf 123709890977997) (lf 120959097626716) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 12348489770) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 105561169854504) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1044926379995160614) (lf 16443580645) (lf 16443580645)) (node (lf 3522857) (lf 14496399448) (lf 3522857) (lf 3522857))) (node (node (lf 8486322024707295297670) (lf 9298167898639304491024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 918844288031850560) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 828737103596027912) (lf 16175194343) (lf 16175194343)) (node (lf 3391829) (lf 1044942872669454404) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 138552156323960) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 9932767252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1812111379) (lf 1008911880586788928) (lf 1812111379) (lf 1812111379)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 1564684) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 120958225186866) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 810727101253877776) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 1008919572671741992) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 882806686598234154) (lf 3424567) (lf 3424567))) (node (node (lf 11142328850567594852366) (lf 131951865233436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1080969471202066496) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084153425) (lf 8560181037701221892104) (lf 70926084153425) (lf 70926084153425)) (node (lf 3244381) (lf 1098987168514834502) (lf 3244381) (lf 3244381)))) (node (node (node (lf 900799099506311300) (lf 12886237248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1531963) (lf 14631403610) (lf 1531963) (lf 1531963)) (node (lf 15034163400) (lf 9298167932724164952142) (lf 15034163400) (lf 15034163400)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004465157) (lf 131955086876784) (lf 29139004465157) (lf 29139004465157)) (node (lf 1026930679425286276) (lf 927827293198991388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 12819152934) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 13153992772) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 7379562399781945344016) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 1008918478394753070) (lf 129206509478091) (lf 129206509478091)) (node (lf 108807751488355205353373736) (lf 1044956066809110620) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227973) (lf 7969876246530466807864) (lf 3227973) (lf 3227973))) (node (node (lf 32439150206995) (lf 983080) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970752647314) (lf 981896882375311432) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 1098953083654602760) (lf 16443662547) (lf 16443662547)) (node (lf 3228009) (lf 134148204101712) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p33264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe616e82f887330b841cc439385c20e4a1c8c2e107210ede27783b6876b13bc1da43bb89de0eea129c2bf04a5095e15f825684b30afc12c43f985c60fe2146c2bd051906f60d181bc8373068c0dc41bf834606fa106c1a5041908460d2821088030b8c20043fb85c60fea0dbc1a3036d0c9e16f832688ab13b422a445389da114a228c4ed08a1094615f825084ab0afc12a4215834a0852107c1a5041d084e0d2821286530b7c194432585be0c92190c2df06410c8e16f8322872b0b841ca439785c20e5a1ffc2e307fd1136276844c889f13b4227450789d2141a251c4eb0945127e275849e893b13ac24e44a189d6128280ec2e12039141627485048a0713a4281450989d2142205ec2df017941662769058a0ff069483f5063857e418a89cc041206d44de0ad8084a26b3b9c899c4271df144c62ed8eec8377157c0dd512f80760bb2896c109217f42fc176512b8a7e161c317c5230c5d1cee418873a8f931fbc3e4475f90621d7a894c623224f0bb4892c7831049448e07090faa2431c9441241e78d92079c0c140bd80be157c19440b9817a02e401642ed85aa0bb288fc4e10dbe13da88ed11d080a107c20d8e82a23b4474209840f1d09447674c84271f890ff617183fca23712d487b51198312445e095814a9f8f104c7e35115827a02c40c147c58dae139488983df0fae1f6442588410fca1f1488a90b88e5304ac272911307be1f5c3ec884b10821ca43e2814b222b058421b50f7832243da889c12f0cde0f7c24244fb89c213ea17fc03f05fd44462aa858aa21f119c22e8aa4a21b16fc2de852ea2171fa4417c831105d442688489ed04ca27a2884c26704de28c2883c5550b0d44160299103807a01ea880ce8b1fa2101c7e450ff9d4a3f542089004a1fb1ad435d86a0a1f70b5401d8107217e0bb21fec60b07f943e627686490632114a1fec0f707f943de27086df09ee422416550f5825a0f7c24150f38b32023428a81d30ff21d263b5874886030e6c18050f1947e27fc1318a62a1df03b41ff50ed807a0444875c01d00f543a627684e908f1439e02981bca1cb15742ac86c88403068410050e385c603b41fe50838dc2420a870c2e307f9392640187098fc61c22722c25702460202721ce431c8a0e9c72450df834615540dc50dd8156078286dc515035e1c043fc50d98d9a186434750d7a1a2075286ac5cb0b8e14ba869c43108dd0ba616a82e883ab067c04681d48a171b9428550d1a08e1c32867c25d145628541328a18a19b1b3c34750cb8072431a864c19f01220752863c53b05dd431629d859905aa067c046803903aa1d0417747838fc61e0a392c7e30e49430e2f585e90d91430634f8630a17f1e14393c76b0e4d42f629085230d0542ee28c851b0d0518de2af8636a173119c27b43b989d202dc1dc50b78dd2142285ac6d3059142ce27086db07a213e2858c2d50a760baa857c0cd133542b60469070a14f1ba485350ab883e041a854c09103a51d4e41c8752a14f13a40cc850aa14b02dc06c50a39dce070475650a19e1214e47854fffa1423f0429e8ffea14314e429d8fc2847f0adc11f509f8e0a1df2809c2b32025427601a82eaa1370b7c02c80c1065106ee0d1805f03ca06ea84cc2430c6d425e1e883c5132942563b6874b90961d2a849c17303020362848c8410e5505a631f816890271794409879e8ce319cc338852ea11f068c0dd4637834618da846c12d090d422e2db85e4a0a313bc0609050a1131dd43f6c7ef0fd905a615b81a90b6e07840b48240a10f19bc0978282a10b0af433f90838b7a1b22840c4eb057a1a04364507f8c1603dc108507d8bf618ca837c51520de16aa83dc54d009a0c42382c83b0e0941e637086a0a0ef143c2d350758cea1a82839c68b0b5541c601880cd013d41be40288390fe541b634584250c4941ae2ed90698b2e169a833c5990b4d419617585ab20bf1dfc404c82910111d0682f87408df31be44118624a0c719340938254a0c30d0c7d247938f26417e41c877aa0bb14f401d842705dd416e20980e302114166326812708a11c6634780d3107e210438c472390221c8a82bc79310721c322d6c149014904661b38082822719d424f4085823200540894083810a004404145a989d2142a286c5ad0a1a16a282ad053021d413e16e836105fd001e0038005209d414e07480e7030541462e683b885f70b7417d501f834a08b480f504f8bee080239cc4ef07711c0638087388f1f1f8c3c75039a0721d02826c6b10bca2124409c84b1025412e41c87928f0f0b7418046ef8dde1e1a824c0eb022940de16e9036a08f20e43a05045845e4102821c7890f294106166827c8f731be43dc47fd8a920c3a379c6f30ff91e263798788a07f0b7417f503d8dfa1d1a81dc793207320e4402473790761cda81bc543060140d60188e168f3703ac08b46fd8dfa1e6a819ce59045e3b9a818ce130a82387a39ac8390e6940be2a5857ca05b1fac38dc8190e3540ae0c9815ca0530484092802ca04f048c08f802ca04b19d409a849ea04702ac069463780be06f2165c2b3059518c631b851b0c61097612e902304c228c2811ca6304bb09ac12e8a3ea043119c22c8aa8a03f03ac3008210a03b04cc09a8396a037090c13c501987960f046175017a02a405c0188e00a02f363c80ac033006e3612809c1910591) (ReplayFast.packedGroup 6 0x4523b3c7670edd47468e882eaa2bb42540ef4c2383224572097c66f025d163e2c789bd18fa0f0c611458f8b1e26941df89908b1f0f341e38c0c8b1b163428b858ea3571b3c0c783d1096646aa8fac049035d47868f0814a8f43047c12843a987521e843f551f381d608328f8c12708a547be27b9115a22a1a3a8f6c2e305c212728f5c385027a12828f2c37d23c947a630f81011d49479e09c8182a3cb1acc35b84a123c705dc39c51e18e5a1da2395c4b70e55477e15a87650dfe0a0c08d81fb04a947760968484a3b705dc25045158de614528ecc03905d6475e04f91d58e2e1e128e9c6fb0e8d47462be91cf8de61df28e6c1952335472e01e90f300594726879807aa38f00fc17d516b8cea45aa219c76b025a19a40b58433090947168298114a38714642938632a3830c5c1dd51bf86260da28dec53f0c6546ee2658508a3730654266919aa36f0b2c0a691b58e5a1dd2267c6e3099d04c60988133005946ce0c1824d03d145062ba806b228146c62a18632a35f16ac8d6c717101d46ae84590b2a353191436451a78b760ea2302c6050d9146963ba87ed09f51bf637e8730a347015403e51a1825605328cfc6c103d1422e3f588170e361f943a580ab0b6e422c41d81c501a54676095866b0509466e3728508a333150c81f51978da6465616586918d22464e411876ea2b706448ad51918de6201a8c7c3730751463637184cb22a1462e8138256a31302bc1d55187831212dc8c246418d02128a21cc643023a10e22dcc66b02560ad425b86d1031613843f287e70eca424441182850506052c0a686910d1e420c04685990bee03842d38805208e1d4c3f981d3040219042dc87f4a30b0f448ad51598b6a4562243c0ad07560cfc2f240d18596453c068412f825e121a8c1c5552303014c847517f8b8617b28bec555211d45ee36982caa2f304d425051778b6a0ea28bac06b01a53eee2098fbaa2e7157c193517182ee03628b7c12d096219a4243516d8ed621128b5c37d094145a61c08096a2cf065426685088d4b0c4c1db45e786260eec36084528bc7179c35285e2a2cb062c27c51638312458636e82caa2bf130c284514f8e3a1dd2267c4cf229d457636f82caa2b71b7c165908909f1456605683a8a2af14fc2c55155902e17928a9c777103945460cb8508a29f0654284514d825a19a41ef8484a29716d42f251498fda206a8a3c1f3010545162dd81e0a1cf155487351438aa6162a8a0c0d30e3e179289fc7b90f0144a63348484a22b208c3f3502da05a034a889c1950b5144263c18730a2031d2439950f587460e7c1be84d6a1e7013c0288182a1e31bec39850dd82d61fe238fc71f1039431e2e083baa17314f489450b78b8217b285ac31308a542ae05680d2a1531b4425b84f6a13b363c2098db4a11b03dc3058212822f004400e8116a1071a3c29c869083cf0b040f34729895e1ca2839c19f21e5419616a90648f8b18f43e24e45857e39120b4c26702d141b688e9100a047138c87a4853806642aa428c6d7217116b601b85ac909f14e4836484d8a7241ca425c4eb222921062719112907f19cc841430185c20c0241dc2b921b920e688490f0906313a485b4829856642d240cc2d5218d1ff616a909c8fdf166c85447e389c642323edc2d70ff9077e15c81de83a7067c0e94779831a408a27cc4e109f10c2e16b830a86230b5c1884241856e09020d7c19d035d078615c81e086f30b641bc41dd85720772164c2b305910b1e15982c6858b0acc16242eb85aa0baa173c2d505cd0bbe16a82ee87d70b6c1f5430d85ae0c32187c2d7061d0fa616d83e887df0b6c1f7448389c6120a243c4e3090d0ea627383a88e5f1de439747778ef21dda3a8c7790ea11cfe3bc873e8e3f1de438f416b8fde05aa396c7ef0e591e8e3f787a28ed71fbc3ed471d8fde1c72007c76b001d1c5e3b587168e171dac38547578ed61d5a37dc7e30df51f4e3f187d28f5f1f8c3d747158fc61c523ddc7e30f75205e40c88168f4320643d0473d90321cf23e0c8310f811d6e418875a8f8f20c43e34823908220fa3ecc8410fb11efe42087be8ecf21043b347f590961fd237fc84b0dfd1f5e42587d68f87212c3e1479f90961e7a3b2c84b0ec91d76425875c9023204441147e190221f823e8c8110fa11f7e41487de8f5720a43d5479790521e5a388c8290e211f3641d87cc8f5320ec3d447f390721fca376c8390dd91ece41c87b28d63214c3584849909a1ac23fcc8510d611fde42786b08feb212435845158fea14523f9c7f30a291cce3fc85148e631fdc28a416b8e6205aa397c73302d51bfe397816a801f1bfc00746fb8df6003a37bc6f7001d1bd637a800e8de31bc400746ed8dda003a395c18b09c213e43f388410e5604ac0a5883f0cd61a3c3f2884b0eca0874141513d80821e1a141c2b505050a1615a8284890b138c242443589ca10d221bc4e5086d10ee272843a8873139421c43ab89ce0eaa1bbc2d906ed0dee16c837a86eb0b641ba43ed85b60fb227bc4e109ed13d627084f4a23f064488f42ff85ba0bfa089c4eb0225142e274850aa1cf068c87350ef85c643ba84cc55f213142ce0c790b2a0271b7c80950c98b36432282ec2d520b9421e15a9086a0f70b5c83d513b8a82413a812c4c9204907a616081e8877b13bc1de42fd85ba0bf224dc4eb0935)) (q (ReplayFast.packedGroup 6 0xf84825880520d6397a1f0c597011e0b6c1f6837b074a0f7c1f083251cb6152419f804b0622239c9384305a0620c146c792d11cbd0fb60478eae860b146c28c85310a2e00bc00a80130022038c96a85f50ada36cc6c283050f7a1ecc3938749103e0fb410b821d1b3e084c13f923d1b390fb66d985f520b6189492b884f02861a146d68daf09ba13f46d485db17fa30f419b85ed1b4a1704192430585b60fac1f6842f09020c9c1cb8da51b4e1524047859717fa23d418290f08adb146c29885170ada1c042fa80e30a62145c9688f0d043a20943dd882725b13c369688eda9d87152419f804b061d3abe2cb8378904b20942fa9257252a1c843d990da9c2b152419f92a08e03145c38081c7038a3abc77b8e151d713abe0e281c70bea038c28d85190a62145c9688f0d1d5e084c76182431dd93c3628d8517042206f4761c2251d553abe0e281c7104e0b6c76187470f760fac1f6842f09020c9c1cb8eae9d8709fc91e92db04863afa380c5170a6217d4071851b0a320b6c9238217043e084410987010f7a0fac1f6842f09020c9c1cb88271d5f09fc7748f0d04863abc76188f50a964a22380c27f04721d2438091f525b6090c77b923d1d7d4b6e13f8eb9247a3aa296cc3eb085e0c9c787524781c64b649238824a5b314c42fa86230ca62d1c1a88ba5044a3bb286dc5f501c60fac217832708f63c44413c33f17f915b62b682db0bea436c96c88269c2b090c0de48278bea038c3de882707d6188c2178653064e38441128e15067e2e7296cc2db0bea436c07192d2a5af089410851f58a9647d286dc217043e08447108e110472090c7058e0d033a152c0e280490b32436a2b6c56d043a383a2b6c5f501c60b6c96b81c51c16383c71081bd034208e41008e0d0ea61d5c2cc881f0e6615b431152d7968e0d4470b52d59b6a3cbc968c35117f94b3e1218210a063146c28b802f002a004473392cf1e963cf4017801500223d2428d85310a2e40c407182db1b624b4410b821d043e3b8477a82110426090c13f8eb71d9e06740248599011a474c0ea52d19b6217d407192d507d61ef43d98727103e416c312884f02861a147a184dd09fe3cac06692d1132e3c548528324a5ab10bc1938f1525a23caa969c727020d4b4619c8bfca59f115c1ee92cf064e10bc82c8f4b01c617d41f587bd0e4e041c10b821d04223b82967cf1517fa0cf46d852038c9a480a966c321065201541b841ad846218c20d5c19d035606b487852cba2f61bfc3b652c9846243028dbc189236d4b1e07285f907d94b162cc85aaa5871ddc41b52c18db24afe32e92bd906e1ddc16452bb8db20b2295cc5190a4e18b295ad2b5101a16aa95bc825256b1e0c82e52b38a46146c2c552b18f060bb4957c32b01054ab6177905f0b4d4aae15e82bf045247ca954c6530c454a9e16082bb03f14a962cc884ca543012c95052a380de39242bd52a1874e0c3a94fc5490af549f62998549066e176c2bd91910b4d410e821837899ff33fc93e92230d8e1ae494ec2c10576424c2f681f8a537004481f529985820aec84981f8a52f17fc870529581c6041a949c0e101c6341c9268d1ea523427c176528f885e4382946c78f0e614a2e37c878ca513166c88090c8a50f34bc29b8d0ea50b056c088528381ca1bb2940c48907f1448e2139122a4ff004400e81148afb023404f45158a2a15f293bd27714f949f69358cfea4f70afc15d8838a4f3166c1bc5277950a1184540512181c20874936912110a549b629a821d24d949d63dc878ca4e7139c057816aa4e31e24378526f926a099449c526d8bee495a935c2bf0582437a934c35905fd499e2a0913ca4cb152418552638bb6169a930c43d24bf0154193525d8122166c1bd525b811e028a92cc3610b19495e328841f0c4549561b082f8a4a717fc316525186c2493e2a082f8a49b0af415f924b81ee182c10a524986ca00fc17e513b808244ea2d2c8090b491d463a886b0a48b17dc070924504021d54923c725020d49161339243820e44843115241a35a028a91fc08d014548f62cc81d4a4770cfc2a4923980960c4291bc54305fd48d621e90e2a46710f41ad92318aa60c9a917c5f901ca0faa916c0ed022948ae2a1922986c60bfa913c3650a820bfa912c2bf057609d2911c2bf0582488602981b6a43f0ad433587f481a31b740c680d0a43b0fd422a46058c12181290dc1970a1548660ba84a2a34f02bc8d343a9831e02b41d484faa42f427c1745215827e1a0424f51ef8da247ba909c0b1016600b28ddc6e32375453e8a782c8a42304ac335828290630664418520f8c960962321c1970b5109060c783cd09f50476321811d0481483625b8b6aa417409c016820504a9324e25884af192548260968a4aa4032adc53884631549309e6138a9f08ca29d222fc45f2401481e31e91c1106a1fb43e484fb240b058421b514b8ae6452a901c12708a9278e25489e2a40329b42308a7488bf11ac22f8aa8a38318f432e40f181ea03c40c14c81950e12dc4e94c2788d6119c53549c18cd212b486649a5817e17048e049919322269461383c9181926961e183cf190126464e089a5078226428ffc135070612828fecc69078e26c24dec9bd195a27041e38c80937b26f41e883c918f926f64de83c5134947ee2e680c1077545a605d9168a3f3055482951f78082) (q (ReplayFast.packedGroup 6 0x4ed61968f06a7670a541508212a7631b4425984f6a75f4c9479553ad896e447a9d5c47523e14c8e09083fe8267008c0999322a64b4c9477f482d904620b29d4c6db09f54e9e26084a0a74b03cc0c153a3824e095a9d0c4690c2e198a9cfc16f08a54e760b785a8a6ef03cc9bb539b831220a29ccc7d90edd1cae368872aa72f12941d1539592de259c9c9c3c512d94e4602d81bca71f3b9c6d083451dd9118e2318469152d4e362bb8dc4a71708747294ed99e32396c10e8ed8a713014422a5387898a1a829c2d385270e0d3c1a08da2a70f3bfc1a48da8a70b36b479383451e054dee9bd8abaa70704fc146538180be423a9bfc23104f94dbe02d936ea6c301249b04825904a36d29bed37d05914da66d493691dfd4df69618660a6f72ad42338a9ca6f318fc47a5377850e084a753c6bd0d6e4dda744ce891d463a9a9bbc4cb0d414dd6009801b01014dce029805104b14dc6797821b1db54dbe12381bca6db0cbc787536583224d929b5cdb506663c629b4c3331e1d4d9e0198da2a6cb1b7c8d29012814b18fc33040a1814a000c0505361806a4d82884d10920b94d8e1af8055103d4d86037909fa13e1ff29afd10b09f520564178814a6bb03bc108535b8a9241ca9acc05506494d5e42782eaa6ab03849855353905619729a4c01d0429121e1e78486a48b087c922520788c2481a832c53b20c94d163229344a55314d49545329831a4ca2310c5390c4123d636688f4a4c714cc93143a9878e0ea28f4c4b923d11f1623087c4a21f106c9a45021a21e4082939c2b924e546160c79184a29b12bc8a65023895e408a428c4e110a147d60e291f4a43b191490e4233846648928afc19522bd47fe26391fea2f706248bd516b898a45aa865c2d521951fbe0cf87eea04b02dc86344eb89d640929a8c33706863bea9a7cb51078e2d529a6c08d269716640e953498a7a0d24176534789120e5a9a2c52d0a5640a4016831b08a54d0e1c080bb076d47c632691f0a683153c2a886c8a493150492448f588ce23d211fc63f047d4cfe26191cca67b04d424f4fe1832a14126f7c21f1b69376e6f78351066e376a6f7cfe1067237ba99bc679266d4cee02e8322a6734ce41a283391f6d4ce66ee832d1ba14cde09a83f1098e127a99ac59d07314cce2ab8324a66301640c1532fa65e266c1e18c2ea65f0f341df8994a65b4cb41e683cb13394cb64cd83cf18a94cae5ea83c3178d4ca6162909510754c8e08a815ca643064c05981829d4710842138ea29bbf4ca46ef9323067e4c826efd3291bbe373419b8dd2a6534cac991932926414cae6ef8dcaa6534c8c1a88fb4a64f3cac19c8f14a6434c847df5323868a4c8a992c33106863c3a991c34b06663f72990c35106723ee26efcddf1bd20cc46ec4ddf86860cb46ef531f8c0a084a277c4ef016e060a445c889111614ba98ec189031a24ba986c46126191f7e3ef87b6993f13842728c9ea637273c52c8101143140868108ab6890f16d405687750ee61c743d18817090e034a98cc5c50a5d4c5e25f837d23ca14240b6817109421af439c43ab815a0f242da83aaa62b180431653138d6e1af435051e789d6479a988c193214946860c491a0a61f099455b530d8dae4702985c5f704014c262548a86a60f20bc32e530596ba2d941e28b66a60708c4820530198ce323c1e389aea5ff008c1cc52fd93f627dc22c89f4a5f70cac04052f98826188a97bc3bf16c14bd601f92ac8b4b16943bf52f38e161e42975c6ef20f52c369758b0c8c431a2c31052f185aa1084952905f219549f62cc927ca5df1e14976c7170af94bae65584ab195d4ba616681f8a5cf085c04252e5874e495a8eac2ef014747540515295a52a1df2971c03d21d60452970c15b25bf08bc04252dd8bf208ec1005247a48e028a88fc1910dbe0b24844911ea5b7475417552d988c215e296ac3e506121bb2969c29b021d4b4601e92ad80a60202950c0eb04254a563798578a5131804075822d0425206691f91d5103149c632c882f0fed495e026854d061d491e0a180848df31be43c051cfa5a61e128cac3c51505324e54d8a89078a2a72473c8e719262ab425b8ab2992712ac649517384ae083a8b8c18b20d613e28aac7cd0ef945263888706a1b71b742da818d0792427681882c8a0d745242f2505b8dba0b1a818d1550ee53c368c9868e9d5f0b3413c4da780aa0c8a69ec6d30cd24652678c53b2559278e02f917291eb1384259861710a2442c32e48e793b6278c4ee484fa39e15ea413c16d22e120966cf821d1b1d207e2a983248e431ecc39047fb901614323a4c6c10bd91c0633a849a87c319242974305807e0104172854305ee0bd42a08305213a0044009802f07c21c042098e228e030044009802f07c2103420384131e963d347a38f411a7234f428c85310a2e1c047918397091e1d240e381c51df21fec75d47499e5e0d445a147018e021c5c407906b1e5d1c0604790711e5d15fe047809e87c3399c6c785310a2e38041f08e691cd6146428b8405081639747318e65072e0e542478481103e0e942fa85170e9215fc40287011019207e6788ced038e071472b8e510ff706f484781e504921b2427e847e8e930e943fd88030e031bbc3d987151d86396c193842f1cbe0fbc00690708aff14c472f83510bb6143430b857e8adb04d425143e19cd2) (ReplayFast.packedGroup 6 0x10742018e9ca9cf406462a54b58aae0eb49ac549580a652eaa49c095092e0502975d2eb0ef538ee2098e3aa24f449ca5a8e6aa24f103c2138e609fd700ec72f46278a7a00ec21391270c4d3f66a4b8341069e36ea6f2d4952925376e6ed8feb1fb20cfc6f254e584de2adaa71c197214953862338a92a9bf15640dc45e18bc250b2880c59b22021fba7b0d20308f12d465a88b569b17165c2cc8f609b0f362c0e18d86a9bb3bdc6d981c11d712d465aa83c516a1536e85690d126995316a628db2a9b32d145a483c5169517868a985e0816b02d406c54d788420bbaa6aca6914e5534e2bb8575192953462bb8575157551d6a3a8c02a4f3024493c5005880e10648024e9b883e105c2028e9a9d933b4c760840f1d91533e13d94c0a99b070475d54cb809a43c2a64ce1f038a382a799cf331cca104c7a354c7836209eaa62ceb9038a3d2273ace711cfe103c73a54c381c6104487d474590221d12a60d4bf1b62366c0e18da0a97f52fc0e381c11d6d52fe75581c51de952f629d85371e9152ee2ac908ea97315640f2908e9be750ac11b4dcf8892128a6cccd99084e10447d14d999f0a104c7be4d939b9e36446c9840f1b31373e6e78427082237ca6e7cdd70826373aa5bd2e51cb952d62088f38a967095c41c54b1902217d431254af9e0239642098f0aa95b305460483c5182552ae2b99458a9530f045af462b8c5618a488654a7916622dc45d84672945529647e83cb11fd528e45988b7115a446c44c54a19dda36a40e08eb0a93f3e747aa81c51b7d527613d8225277d526ea468da8a9332d5c1e08b50a92f3dec6df834b1f3952564fd846b13fd524e5a68b4708ce2d22a48c5770aea316aa47cecf038a3aa2a46cf2b29170714758548984ca28d2a43cec70bb63b3aa42c5db1c2d1b160d286c4a88b00ec21390b8a35f182ca224a6d8b3202348d7809e88c714ec850445b88b6118a4eec9dd14d9520e36d906aa0631b748189162a90312ac61c51b7825646daa3fcb7f06860cdc7bc53a5a74a2782a36d46d14c529b65368a5ea8b31b64a2c82c8a8fb03c41fd547b8c7a379aa3cc5710bc94c3e9878a3aa8ef3a6c2078e86984f309c5388a9b08d22adaa36d46d14bd51d61e28bfaa8e7114c22f547184ca28caa37c0eb022151b62338a58a8d7408452c54698322519e36f84fb2112308a2f0c6dd0bc151961be83b6a81f503c54d546382de05f406c4fdb86da3f6c1b844358c7a10d24eeca6d03122772a30c669025a12c4242545f831227829afc6d708c24d7c986423f847e0594141545d8c2e119c25991eea8b7132c1d14bc1878e2f02a2cd2c30cbd515e8469202a8ab01340d75453807a03a40885451a1f214baa27c31308a93e2e36c8f8aa89b1864366818d04d620a4a25d2c3238151267ce86511f41511e7cc8ff50ca63fc2362c6c50059511607b83fea88713043505441926624e4135894aa87f4cbc4c4543d81f608da9ddc297277550ee3fa86870cb14e7e9cf85a8a4df49bc4a5543982da1422a1bd07f08a950d618f8060934f0efc4d3532ba656261aa19cdad06723c42a18c16f04ad50be103860ca7971af436093caa74b273c13289ca9f171b345f943319f163e941988f7e94d34e945348a70a74b0f2c1e08a8e8d8b1b1c36280ef274950b636e82c8a85703b408854298c661a82a13cabb156a11845535425887a0db2a11c55706513f6e18984789beb02dc1db4bef8dae1b645f74de78db24df26eecde71bea0d4419b8ddc9beb37d419c8fe29bcf379c7ed833f1fe12eee31e863f177529b60c8818b139d118e5358a6d08ba29d222dc463153e116c5545421a672379c7de83331fb5507e8f8845ea83b14fc9f454198aae0c82900c5172831117e22f92008d474f74351541b84d6286aa0cc5190b9d2e3631e8b8ca82f18f49fb54158b3a0e529a7d34f12c9504e00880130185259e4b683bf12cd504602c8324a81f118454b540d8a5a0ffaa05c9dd0202289aa04c0230221501e0b78254902b205432f4a69878a29a2a02c3f1098a127aa01c6c1024e500c90182df21aa068c0d28258a807171c2e586c105c64f6c86a81a304b14b369668368a8031e8c3ba53ff803e0c9276cd2f3104a0ce476c53fd83120b229fdc18f078e13ea9fcc4b3223d4fde0c4882925864f9a9fac5230a4e173a9f9c25504a6048c84753f18d9a062c99153ef8346069412953eda216197a991c4b70c324c8c27b53eba43e19ac424c83d0d1d1f66272914d0cd21f64424454f8a9e161a8f0d211025647829f4c54f0b094c662e49318a7cf1b3430b865ca7c3049c9f09202a7cb13348a853e38d8e1b148298110a7c3182c12c53df88a211340928324a7bb0b8c16f844ca7b70694171860b0a5d4f661038254a7af099405246a3a052114a331c5ff0c65197e33186a30cbd4f5630b91c0a7a719ac9e8c6170d1d4f3e30e861916d54c8e3f487e7105e208c32e86a921b130a6229932308992e8e6148c190c3a2e8a5d3cc5f0c3a2e9a9e6cff11f7a0cc47ed53cb894605d422a53c98c2e186451053c78c3e28aa9e2c6190c2e2c6a5bfcf9d1f0e0cc47bd4b7d96fe0f1c5be53c38dae13ea9e0c4750a154efe0938258a77b06648dd534f89e24d3a9dbce67276e3d2a979cf2f1cbe087476d523b809648ec979806ea777085411b53b980aa0eda9dbc21d1dc1)))) (q (q (ReplayFast.packedGroup 6 0x200e69d8d370bb614d427384e11a4a0d3432883d30f521ebc403880320ee15e2661c68b0a1911b629a83432ac611b43d387a90dde1df46b3905d05ce42c43fe840f0072330a6b3c33724c932161ae84e309ca10f46d3837d1909358e020942a9a4333e420f8d768f57105c2128cf68f271eac3c5437780720ddc3c982ea99cb54ec1754cc399ce556c6728cc30a4633a466bc35d24c11f7e371864288e302340e943d99a761f7c2a0847107b2360c19b83511ace336c02a803f25f50f662a083d91a611e66371850287b30cac19b8351069a0f6466b83050976345c2fa84e309ca0dd43cc87b907d20fbc20980db1a564a1467745a38b2e0dd481d85a287b30d341a8833706560f6466bc5171992345469292611a411476190935919aa10f466943d98bb60d4419b832b0a3e147428b84e309ca17d418284bb2ad20e6c66b8d6300aa4d641ec83810f725584016556986560bea238c7df1a7611c4ab4557389ce13841ba83d32ae31ea43ca556f8bb6139c270868b07a61ea4403850caadb14442bc556181b60fbaaabd2650f161eac1e94ce180aa555a25ec01d022111c62a0851b09ce138c2708d3719c2176c1e987a70f5a1bbc82587d10fc249941bb8d151a2e11c45fd839b1a5612ec34584bd2aba34840a484172ac233ba238c4e509c20d54692865108e12fee27384e117f555ae01f8359234550461d79410aad31f7c2a08d30aacf004c03d47df8fbe3442ab2c40b084a355491a8cf2aac7139c27085db07a534362728c3688db1394270841b0ca20b9c8aa846c9a0311d4853437789ce138c1bb47df9a761f7c6808d0d19921df43d484e709c20f540668ce0aab7339c66e8ce5246a33a2686c5310ffa3322684c4891ad21ff43bd904b1a0b0dd46c14d019a761f7c6808055008a34dc27384e51a0a1dec377830d1a293416858803919c1340669b955b1a021dec858802f00f534063d98d01081e0fa2680d55b220634dcaad84e709c23484677905d0efa1ea41e98ce10ba21d4c82385171a0a4d3491e81d704fe07e48c0829f059a34048468d0d1a12087c070823b2615557627184e12ab944fe207913eaab7031428d84e709ca1384aad841b084e103c69b83d50f4e1ea4377877d216200041868d1519de3484ab0d2351a49556e06285312ab544fe176913f07d3138c27285f507d1556e27384e107aa54ec17347dfaab6344225dc4e309ca17d420584bb0fbe0fa225dc4e309c21a2c20584baaab70cac1a28341065a34dc692955b1991557e00e90e0aab7556c68a555d8d1612eaaadc51724be10f469084e309ca103c2fa83e90f721e048658ce0aab31ecc3e5437589ce138c2cb8374aaaf0d64040526589ce13949324377811e0dda1ecc4e709c21eb41ec80c500fd514616e82f128a15556372850297f7300c5fd8c012aa71b9485b55518b2e0dea037c03100dd50fe1ab839b1be913e636d84f8821702bc0855101833e440239fd43f18020f1c5fd40a5835202940e5873f106d553602f954caa9f1b942e0850902e20eeaaa6c55f0649552e3248452aa93396410e8ed6aa8f148428c858aaa8b18141074ba397464f1c5ce8619182d4f1e30b93c6aa87181c30186c8aa831914364860708a954fe21084271cc92e966208ba50c3230faa9ec555037954ee3d5877eaa7317f42fd86c8a897063436c944b05911a3633484ad0d1945d60c683c322e9445636884b30c3e19ac88a84f4a28b02bc8a255378b7606a441d514f831a453aa9ac313216a54ce0be83baa0af15fc82b83eca29f453c069552b8db654aaa98c31323f554be36a83d12a561fa43f5882f102e1964a96c6ad0bc954ae0c783d109f54e2e9c58ebc80eb0fdc251407380ea000403955298b6e02ac8a055278a8240faa92c5170a364f7c61483ff003a0c92a88d511168d548e19094192a43156c36453cfa68216125b4d3cf14562da430f8b76a89b15c458f51a7834607a240ac571102a469a8cfd19f04b122d645e88ab10b622ec456944d1169547e2668fe0aa3b145c81f405980b20c8aa3cc18d0595121e0c686dd090e0b2a8d3c6d528f1042e2dd91a7021607823a8c4e7057216ec3a881e0aa370634a2c5519831a379aa8bd51307694ffe29293feaa2b01fc0278055077503461e480d0aa270c9c02c8738aa232da42b88b66a95709bca55550f8b3e0e42a86c5b507821792a85c6bd0d6617b2a84c5810b0619c2a83c27d20c5469636c8191202611ac8d2410b8f461d3a082c10b000a0412a80c55306be16228b8c6db22e132be16f950097ef1b6c3688bf69613328c65784b116112dbe5b78b7509622b3aa3fcf7b068e3e725bfcb7f28fe3e0c1968f8c8f8b129c3e24f8b8dae3e2a5f7c6d517dd4e9e33a93a6a7b3191c9ec53e18c9a4f828c4c5bb2311443e01a910ea74719349d153818abe4e0290ec121243947fe33e91fe8867138c21952d585ae4b528a0c3cf228146ce16091b2a71301549c45483a9064ea2a82cf3d03863acaa81c26f153d54062ab852ea9ff27c4542826f14a953f682f82e6a5df4bbc1754eb583863ad2a7dc015003a0202a7cd021281e2a7aa7bc89529eb2234230888aa9e7073ca73c73b0ee13f767ee8fb506763efa7eec347065e3f7280cd4e720320efc61854f1802e007c04054ef865e0d1c1a08fdca9db0f1454454eb862647c2a74d06d223a) (ReplayFast.packedGroup 6 0xf6469d86171989335e3719074998b139c26f8a95110e46ec371867518f205cc75386c899770c341ec84e709c612ec639847519762a342c6858b0aa6553a65dc30d097631cc23a846d07b234ec2718c6b153132ce6ad8d7319f60bcc156942a994f35941968d5a994702dc1dd4c6b9afe10842128c479ab633ec621c041207d12ee27184e515450c3627184e5061a12ec55184e709ca138425f837d18d52ec66308c6f0c2e31c24dbc32b06aa0d741ad8cd91ab635cc01a853d227d1e4e27184e518851e3627284e1188912ee18683e189ca29f2186c46d07b2138c26f84e109760f843c689b7061a0e441cb801301261e4c17e8d5b19762ec41dd880309fe31325d8c4df0d6e1af42e093ce8f27138c2708c46861b1e3423684e709ca13841cd8d5b19c62ec4195835b06ce354466680cd00960f543c9830c97630e6c3c68bb108da16346ad4bb18f1a11b41cd8d5b07c212ec1ec8d3b09c631cc2658c1f0b16154c6a88339199a4dd40419025073126de3c683e1097611b41ec8177012a0e5c1cc839b1ab626dc5d885c107760c742c54bb1a7d216142a983ba936f338c27184e108ea0d9c6668827136d1e361f084bb08da0f6469d84e317621e340bb8095072e0e6465184750996307c1968ca7077631dc6b24ca789c634ec1f08ca308ea12ec5d8878d012a0e5c2658c1f068a133421e87b9194b109c2078cf528a6334a651c3e118e7138c2708aac98431b041d6845497630f8469d84e309c213fc6458ca50c2e187465382ab17611e361f084bb1a76139c27184df09c21e342208c21073231cc1c88c630026024c2668427285632d40c14c218f1a10f461081810d8e0eea610c3e10f1a110425d8d3b09c6137c270818309de024c1d880bf268e2ab421e84e309be11d427e84cb2a860ffc00a807d183e0cb41a28cce983f30446108617183d1e361f084bb1a76138c3c683911946103c61c4ca389c6137c2708cbd1006357c626832d08ea2ffa3c6c78d07c212ec170846d07b234ec27384e309be13843dc840f1ae632f46738ca3123a31cc63c838110061154814803d28c6334c4dbc0cd136d328e1708475099a3214688839918f2200c22a817d077631de2e093e8900711141d781828f73138c54c478d9a7614f43c6840f07d21ee43c0905d05de00e466e478d87c21e3469d83d909c6138467a8427191611d4608832d2286357a3c6c46d1a7635cc67d840f07d21ee43c0905c87c312ec2368d3b0912123c248878d198a200c1c58c7708ea13fc27e84c3196635cc20783e90f721e04651846d1ae6330417083d909be344466b902903060ebc1d884552a820f8266bcd3b0a7a11b4017803d227e0d1466c4cb385c20f6469d84df19ae344463c8d15005e00f465993cf0b821b22659c53d197a32cc1a2913e9a2b344463c90290222115407585531a29335e17083d91a76137c66b842720ba2ff447b877b065a31e43d983e9197a357c1d686c899af137c67a8cb5081e4f3c47b85c118f21b22651d05d19f531de401838b1a760f6423684bb0f1a3314247848918ee109c2078cf51ae60b8427088fd18f232f426f90c319ce0b8427088fd18f234dc66b831306ce328a66bc4e111fa335c600803d068a334a69bc4e1265a42bc600836719a531de69d8cc518ed200e69d8803198b139c2708cc49a2b1834297478d9a76139c270878d198b12fc262837d18ca31fc30b8c7c98eb4d04297478d891e122425d82e108da0f6469d84df18ea33146ad8cbb1aaa104c679878d08ea13f426193cf190a0e542e086c918f2344600b80290221321600994088f1b34ec4018c851a760f64236848918ea331425d82e10f1a11fa677d4a511dd335e1708c79205211542a98584998b44f492a8d73082633ea3c6c313065611b41ec8d3b09ce138c2728d5b1aaa35441b385f5199a012c186878d0f720fbc0728d45034a31e422a817d0a9e0eea651d46308a9321625d83d91a7611fc401848905c2138418990c702fa11543228649111a14ba63acc7518ed31e62a886450a5d31de2708c3a98eb123c23683d909be11d427e82f91ab632ec9a0858a897734ec25d83830712200e27384e1185e130461587e1986a185c61944bb9a76200c2ce859f0a420f6427184e109761f8417c8c4788ea3132401c4e709c613841bf8c730996318c3fdcc770c2e31e23f0c5d108da0f6469d84e309be1eb423a84fd0b0a33046ad86c9087e30e42078d728f5b138c2708c4c8977139c27184e1097631cc1bf8c4c897712ec23a9546897716742cf846d07b234ec27384e309be330425d847509fa17b43648c8d18ea10fc1bf8d7305f2103c6ad44bb8b3a139c27184e1194631cc2f686e106fe134a236c4bb1a7634dc2368d108b4707b49c044bb897634544018d3707b20d5493482f90736168c1a88cc88b47176cab98d16897712ec6958d1510060d5469b85db1a760f6427384e10b460d441e987ad0fc25574212903f008233ba2d1cd1510060d541ec8d3b0b461094934903f008233122d1cd3b1a6e176c345955d0fc21fea25dcd15100634ec69b846d0bb614d42b184e509c2356425d868b1aaa168c21e8d531ace0cac1a88ccd19ae52d42919565190a312c6228c470dc617b26b3cd3b2ade34da68ac8031a7634dc23683d91a2a0cdc1a88d512452333a68acd151a6e176c27384e12aad)) (q (ReplayFast.packedGroup 6 0x246e1a7834119991ee627284e1136e1e4c23683d91a76246c25181770e72170464393e90f71246e3c984e509c226dc48c891b08da0f6469d86bd19760ed42a987b9190d26de3c9830d0ff626dc3608c2d8d7a0eb490c8450936f26dc3c9817d0e720df460fc4e1150126de18687fb063a0b7c3c983d909c2114435d864511f61ce41c4837d0a5e005c17e88ef13720c343fd890d863a0f642c548fb82ee0ebc25147fb889e11340be86c107751e4e63984bb0f2623ec186846d07b234ec4868c2d05be1fec189831d1ace1ee42c2850b0dca17040b781950a061ce422884db06fe0e041cd86bb18f226dc00b8d14921b243460f8c4e8d231a441644c4f89c630e260fc30d11f611440b785a90dca1adc282817d089a1e4c1ec8d3b09c633cc189831d0e72161460f839b1371243618684e709c61ad436085a902e2243439c8c62921b0c3447d86b50b5205bc22782df0a06444c32486450f260f644868d3a951b46d4164490d89c633cc26d890d188d1e4e18688fb07b234ec37185030b52132c0b78793185a1144324902506260be45ff858b137123ee25d830d18e623ec69d84e709c630b41898a8c985b139c2718c2d02de05c422986c107762a32616c5a90d6a1adc37184532a6633ca4dcc30d08da323247dcc731ace0c3469d84e318d632ac4dc911311f6136c28148fb89c631ac69d830d18e6359c6558999137216a40b983d911f6139c2718c2c91f70b8c27184df0b82550c1dd83f9088e0c7447d8d5e97ff138c537499997fe26641e78c4e9957137c32181970d6e1ae4371850501e233cc26d83fb07fe0ee41dd8527089240740c14c6b98e6359c186846d07b234ec27184df18d6190c90d918d032e1adc35c850501e2307c67983ff0772148c1cd8585191b35e41a08d5a98d731cc1868d3b09c631ac28189b98dca1b8c60f89b9191a0f3c6554c8d99ba3042635cc73061a31ac2d481730996359c1ec8d3b09c6137c60f8cf313720f3c64685c11a113236171954307761ce41fc83ff063a0dfc014852e98d731cc2658d67061a11b41ec8d3b09c6137c35b86b90a021b9460f8cf3137203c41dd8739079e0fec18e8c8d0b0a31aa6b3c30d1a76138c0b885a90dca1b8c60f8cf3016e26e41e78d09991a32ae6548617195533ce27384e30ff6318a4dcc9ab1372185c4dd4c6b98d635e41cd8ca58836356a623c37f0a5d26de4db8d55084e33d24dbc40f19491ee66b9840f0826311a186c30d0f7231ca488c3b5076e1b0423bc17d08a90c36186846d1a76359c23b8911136e0ed41db86bd124b05dc25149119ace0c3448883b5061a359c488864105c61ee41ec84e1124a13142b683f111fa4c62488c477065624442368d3b06b60d541ae8d5b19b214f42108d091afd15b627284e10ada1902492cd6712221ee41ec8d3b09c22494552c4e1124f1394552492585c60fc498c89250c2e249a652c41319e515b62628c4488ef1ee423b830d20760f643dc8d6709c2338c16f856d111a35122b6c7b909c229c41ec87b91222359c69d846d061a40ec67186bd0ada42bc25185c1079e41d40b690a500c60bfc65295011ab542be2e084e1156941d62708946a0770f6418687b91ace13841718477087a0fc41da8df50b824c644778869079e248a64ec3b51bea17044da83cf193919061da83b70d7a476a24dc49b093a1af48f1413f827e19026b3c7b919af13842738a8e998b138c2708c8a92231ee427184e119161ee427384e118ca0f6418687b9198a138448883b505be243c6a249118b821af41ec830d0f72331466b84e1121e304c4888c8f26320f3c1f88c3b135a128c0b690a505fe0e7a66bc4e709c61384632890f191624441898d4527960fc498c4cc58f72312e27284e1190d2ec6638931718951ee63dc84e309ca2a8c3dc830d1a76139463a8bb1262e30da5d8c4e709ca2ec263ac6e31acd30de6248c4b0c2e30da3dcc46d07b234ec23a87b920ea31ac2c68d3b0f720f64236830d08ea31d466b903b20ea31ac85787fb09ce1b94284816d23da128433e8cc5152542be39c83b502e20c7428486e50b0941d669d83d908da0c3423a87b918ea335c25f907520ef138c558503b9a760f64236830d08ea1ee463a8cd709c640ec63584bf156241d669d84e30c2e2aca3fdc4e709c61fea81dc5e927d1335e26591bb18d605c466b902518ee1ce2812c4e71ae3138c5464d67898250e49d34d5f8ce21b226a2c3b50e7210f418e81771976128a69bcc050c2e301a67ccc0d0c2e303a671d3cb076933764d583cf191932fe4cb83cf187932ee33c867d0a5d1ee63dc84e714f64c5c5444cb38b821ce2186c30d18eb34ec53d8bab950a185c30e8a8705562872186ccbb06fa0c3457fc4e509ce2a2a186ccbb06fa0c3469d84e71756338c66b8c6919064f1c63a84b905522bfa63acbab09ce32ec1be8ce3121211d46348cb307060c341ec8d3b09be32fc66e8d7118ea1b942c64ce3975632ec1be84e709c231f266ec40f0826356489d8cf898eb0b8424a83f118e932ce5d58cbb06fa0c3423683d91a76139c2708c7d09ce11d46358c68975732ec1be830d08da0f6469d84e719ba2eac23a8c6b15112eae5d584e709c231ac6324bab9afe139c2708c650c2e1874210840b084a31fc6598baa99bb32ec1be84e709c22a3c65d837d07060b842738a89198b) (q (ReplayFast.packedGroup 6 0x4c6429f837707ee0fa42368c1c87b30c3418584df0e720eec1ec8313063a0c7c1c7851d0bf614fc5ff83f787ee355c1a68d5a8bf70b84271852f06fe1eb432189990b1617b228ec4e309c2005c476891d189e190c03e438f85c2150c81f82f9002e311a1bbcd5d1af610742018cfd21de35d2186c3770e720eec1be8313071e0be418643d9aa7217fc28e430d87760c7c18e83130e720e241be82e10616137c27083d9061a14bc3f0851d8bf605fc228430d89c2005c18688fd11d2486c03e8c4e87b30b842ff84890a5e140c47e438f8616150c29f85ed071e0f646ab8d5b069a176c53943d98616150c1c7853f09c20fdc5fd8c010bb6140c6bc8489080635ca1c7cd5d1af6100c20a8d75091236021bbc30b09c20f641c785430a7e0ddc1be8489075a140c60d8369180111b62ed8d5a871f0c2c1ec85ff0d824f742e285c9071e14ba1bbc30b0a8614fc1bb83e91aa6355c6ad834d0bb655ca1f4c3f707d20dd468b43f786860d046bc43e98f2a1ea4ab18d3086ef0c2c29f85430a6235ac6ae8d8306860ddc67543d98d8230b43fd438f8d7a13841c7817502de16a447e837d1b9e0eda1c7c5c10d82138485a838f06190e76246839c871f138498b888c861b23f447f88e90c860f3c431430b9a760f64236830d0f260c2c1f4838f0a0616a425f81710f7223dc28e83f70e720edc477831318ed23de3dc830b061a0e3c2d4817302e205bc3c98503097e0fa41ec84df11f223dc3c687e10d824c641f884508fc332ec36487390c8a0e2429747b986160c341c787930a061ed625f856d89ce29e21c7c3e906161e4c186846d07b234ec27386b50d664f742b687b50f723f84282816d02de128424f90f908a60fc418d87e1121a0e3c1ab8d1118c51f86480852f070630aa3dcc793061615b427384bf18561e4c18584bf0ada1b8c69d84e70fc11ed61868793061615b4371846d1a76139c3da87b9097e30ac67c88ef18364d8c62747b98f6a0c343c9830b0ada1b943598d3b09ce14140b68197094224346048c67079e268a3dac30d0f260c2c1f486b50ada11b41ec8d3b09ce0be481f84bf00220104282816f08a60c9440f87b918c630222b6c3e906161e4c18683d9262e1eac17c830d07d215b43d5c6b70d6a54d22b6c3d9061a1e4c1f486b527ba1e3418586e50b0a15b23c6c5230a4a0c74635456d87b20c2c3728793262e34ec236830d07d21adc2b689b917f915b628e83b506260c7417c858511dd0fa6185879309ce13941f48c6f262e31221fbd13d05f21eac6318357076d0fa61858793061a0f6469d84e709ca0fa41fb86170ada140c2d484c102e231c428e87388adb34ec1fb861706161e4c27384e50dc62ec228ec7ab12190fde27384e518c21e4c18593171a190fa61858793061a34ec27286b70a0612fc2608c368617147466b830b06262a92185ccd71a760c343c9830b07d2243428e84e509c20ed41db86c102fa42d42b68ca10c2e327a1f4ccd70a3a139427083e907ee335c18684e509c21ed21fbccd70f260c341ec84e509c20b8c3c68cd70a3a139427083e88617335c28e8793061a0f6427284e107ee0c2c1f482dd09ca13843c6cc8707e2243c635430b89ca13841868cd70a3a11b41fb8d3b06161e341ab87b58ff6321a3c6c4e509c20dbc1f4c313190d0c2e19584e709ca0d641b291fb1aca35cc1f487b50f120c2c83d8547230234fa1fbc51d061a11b469d83f7136a0d944db43f79a760f64186879319ae1eac605851d08da1e346318357076a0edc360817d017602fc85a8cd705ba14743c983d909ca138448c931907ee00b41798c4498c735e420f8cfa8f1b1eac16e84e509c2010407687870f1a19041898317123200b465d91ea8f1b01043c649b59a760f64186879319ae1eac28e846d09ca138463e849b227a318c64684051ae626d46694c8d99ae1474186846d09ca13846bc8cd5136b0d5ca1f80cd0ff626d23d5c37d0f0e01043d58d21091231f663e841f082635ba63eccf7080a33d2631cce7080a33a2605c2dd19ae14743c9830d07b2139427085230a4a0c542e48c6b18c60ed24dbcd79080a35ca48dc13900590e3e1f983f1091214bc1c7802d00821eac690490d921a106c20b84051ab212246aa490d9aae103c2108d6f091235da477cca51af11e36263942a8a3b0c341ec84e709c21e34605851d18360bfc4778335069e333a477cd610672335228ec4e109ce1e34605851d0f730c3423683d90aa635e44dc834f136d147627084e70f1a302c18683d91a760c94008851d18fa13842738c0b18ca40fc2348d6f081e355a28ec32500224d6418683d907ba40fc48d851d068a355a3c6c793061a0f6427087b905c61e341f8890d11de4c64635831d197614bc1c485a098d74c641da83bb071205f4aa5852e921b1ee43c9878d07e20b8c18683d9121a306c17c903f06fa005c98c83b49837306c6ab832d1ac1306e19a83411aa1243618683d9121a0bfc664834f1a4924364dc890d0f1b1e4c18684e509c2306c3c6837d193a31ac4dc855324be313a635c4e509c2306c3c9878d06fa3274186846d07b231ac6bc85531919327627284e1193931ae27284e118360f6419a834f18d60bfc6674c6b88da0f646358c8da5360c9a635c553136f0bfc66c47b98f26139427089b70f72318e1be8c44989f246c6ab834519a9) (ReplayFast.packedGroup 6 0x1b8c086830b0f7a18b2171c1970a090436271810d15620b8c18582330c02043437484bb09c60fa412d906307df29741328a3887d308cc171830b07d20434374845709c60fbc52e43e9821a0fa425d43f78d1e464c95d43ef8c1e1abc0b186a7257d0fa611982e30dca043418585ff0a36148c35b86b507b20c4c228858502de05f4282873917fe0fdc1cd825c85c731cc086c3e904661acc35b830b0bfe0e2c1be810d093e05d40bb83bb0d6a13942708c4505c611421f4c2330d661adc18585ff07160df4086933d093e05b437286e30dd214144e9830b07c218041f4906304b62a1422b830b0c1e1abc0b186a70cba20dc3bb8a83285a29521f4ca55150e28cc54284570d5e15bc53d410d84660c2c35986b70bfe0e2c1be810c87170ed447d8738821b0f84119830b0bfe14b4295851b0a461adc35986b507b20c4c47d873907160df41f48451205204343728585061609741fb8a66821b0c2c12e869909ba050c01785ff0c0217bc2728631184e085c0868d471ade355c67b80e108220fac390810887d313f417143d988ee0eea171c31308fd08ce18584e104661e4c3dc82e30a3617f42ff83e912220c4c66288fb0e7217046098c8f27d20f642ba8b6487d31e4c11984e309c21e5464542e38f721e4c11984e10fc20b8c26f890f0ad64c646a2838906fa14bc32483e907dd15ae270879304661f842b5837d187515ae185854309c20e7c61d44df8f721e4c119830b09c2137c2a1853f0f7a46fc60944df8f721f8417187930466137c270890f0ad50b8e17182e105be338a2b5d3190f1a31ac65d852f07121ce40c0856b0d911f863c9823319891ef618585430a7e0fda3cac37d0f291ee63c9823318951ede65d852f071212823d6c3130ff51e561198a7a8f2708cc2718a99262e29ea355c60f0d3e4aec281877108ae4c1a2b7c26527ed11b62b989f6861b17f42ff933c84670c342708233124d0ece423877705950ebe272931714f90c36186931704660f821c7c1730a110c3625d8233861a31cc1198171061616a423a8509071e0ebc2a1825d0736132c9298910875f0e3c11981710b5211d418680b717fe0ebc1d9832d0106333a1d9c08319990ebe1a283391aa10e3e11981710b52142423a830d016e060418584e309be0ecc1d784432a721b24349862d0a8614fc2f6839f13310c36119818102e20c2c30786af0d56137c353830d2a720e3c2b785a908ea14242608457094a18b429f85ed08da2a1237ec2c90c534b0c32d456f871e307a2b5c6bb088e23ea1f4c0b7030205f426f86c907d20b7c18e83130616138447e8cbb0a7e17b424dd32d18010fa622a849507690ec64029066871f0c341be83b5062608cc0bb916b262e060426f830b2a72309c316847f0a8614fc6ab83e91af50c36360823302fa0ecc22a830b0bfe0ec40bb830d22d618b42a1839e861b1b04119817d0766115418585ff05c6114c2e085c50b92307c23a941d0ad60dd4533423389c208cc1c7830d06260edc1be8a80861b0c341c7847e875b147c296862c871f0c34185856f071e11d4119931708ae183c35786ab0d4e0eb439c83b70b8210f424d84a508db299c5438a830ae243344168658875b0c342b7838f04664c5c23a915f08ae1abc26f83ad0776110c3148a8713a6295425c93f728e20afc2364629857620c424786c88bf708ac83143ad86164c5c12e83ac8adf0c2c1199317061a11d412e84c118ea14240b68113087a0eec1d6c3ad14cd0e3e1c7823288db137c364848f1a550e3e98b8a8484bb150c17c423387de0c3418584e30466097439c83b70b8a170416f843d06260e3c2b5846d073e31422b5c543207e005c297446d861650745ff84e308da15c4557446d89c6356c6b983450822102466c8cfb1afe00f427f8a7f22ce4f8a1c7c5c50616138c270891d195e150c1cf8c4c84bb0c3427184e108da0b8411983ef061a0c2c271838f04ba0ffc21e802907764c6429f837514dd0976185823307de0e3c271825d14dd147629f862c87df172418e83ba84bb0eb41dd831d04b90eb618585c1075a50741bacca706860cdc6a8428b85161a0a12ec25d0686158c27185ed1aba176c557425d861609748ab8d5a84bb0c341dd825d0616137c1a2837522ae35cc66c8411081233ec6bf803d09fe200c829815102210dd68ab8cc084bb11fc1864233861a138c270837508da138c55884e3061629bc2ff84df0a3a11fc11995390b820eb4610941d02de1424557857114fe0e6c65342338bfe18042f784e309ca0aec15f8cff197a32dc65a80e507de08cc3de8cb90eae097496e451d89c60c2c537860108ae11fc28e8a7f0a360c2c29186af09c6137c8b389db020228943148ab327ee297415d88312a720e6c2c589f9075a15dc653451d84b6418c51c826713f111b623a8aac86eb0c342718739076e17041898a6f0616146c9f483d90bde138c28e891f124232a41a183510ade15ac23685fb06ea354a2fdc5ef245633441bac5970dfa0dd2236c30b0a364fa423683d9861617fc30085ef07b1147618585ff0c0217bc1ec85db08db0d0c1a88d5d2456336a1ecc4e309ca35a46a48d7301ca0fbc3db87971a090c3618584e309c20c341ec86c108da17fc228816f0b522ab2236c6c127ba17141858c2906260c7c1d6846d0a8640fc00b8cae88db170418584e30a3a))))) (q (q (q (ReplayFast.packedGroup 6 0xffa559c21716d12ab622e8660954b170418f83ba946b515c83149b98a32149c31a49b78a4e0ffa4dac7750f460f242da80ad231e0e824ccc4ed2351249e3028214924317d40719242923f078c847491d816e518c2f3491b8daa1dc43b9882f102e54b43304919950224468ca8a788f7f1efc21284191e811efe7a3841f1e7510b627b842d0f7e1f9a068c0ad01a12436323825704b2081c13e4199953e27d40f98941054a0a7c1488aa1144229249e4826d0cd6243454d82cd033224440fa8a6b01061634035938c922309b4366891121b2210c417891908ae429a48cc65f238215cc54b93c1153924462528830921b07f451b86cd0546275c0f98941030e13c4991872b121a115ca0783c70c9a049c85a8a88921f0c4c6fa490d953e2a6c61393f08c5f145c31748fb84de404a47cc6db2a560f4483548f789160fe2477cd991ce923b6290852704264fca442d3c51641218e5d293c7174d211e8d79202906f0d8c8e347b9910a220c01647958ae6073a390d06308f51126542826b14390fbe326847a85df1b04a4a825684eb0fbc7f084cd032a16a435a82750e421ee435c90a7099e13a41778449024e0aa413b88390c6238a471987951c7111269ee845108a6015422480f5281a04c23f0c29b04191ef61a1878c8f2b106c5d247938a7614dc29e901085df0bbc29881ed07de3f8426681950b521ad413a87210f72486c26781430f2a1ef429d853d297a3d3431685230b0d0bbe3c9800303da0fbc7f084cd032a16a435a82750e421ee406281430f2a1ef40a180a10e2e1e1417787e105d51e4e0f683ef1fc213340ca85a90d6a09d439087b902861e4a416c1271071200ea488b590ae22d5a3f0c46915091e4e90d80c50f2a1ef43c9832b068e0d042c68f2a8f7b486c06284f11e123bfc050870d0e1e1bbc3d487bd0fc20cac1a6858d1e0d1f861ed83d50bb60e949b18f068f7b10bc2298c2923e23bec0928523037e0cd483d8eac8f73471c3c383590a3630a23cac0c509e23c9c79f80a10e1e1c5c3d487850f2a0f6c2ed8f3d24923c0c3dac03921611e5690d832b238e3c0c1a1858d1e791e4e01c92db01391e3696d80a08eb300e467283da8eab09bc53047219fc213343578fe1099a429ca7f86a71de11bf6550845d15551abe53d8a8508ba29f2355c5210a32161a2fec5250a3e161a224c0d503050ee615486308663416431b4275a436065403c803d007e005400985a90d6e1ad47f084cd214e0fbc26783310bfa0ee41cb85190a4e0ffc31682a908a2416413a8839089117f60ca84cf07de486c8538fe1099a16a435a8079007e00f419885fd002a54949ac852307fe18b4228905929fe09ec224c4491df117f62c691f1107209ec5bf8a668663486c0ca8079002600442d486b71fc2133485383ef08b617f419886a7855209f2198c03f00f21634a7f833114cd17f61918327077214841cb45fba3e24e049d144498b1a17ec5bf8449223a29ea2fdcd3717f9172e10282508b0b15042a983570b1515be2a5857a8adb038498592b10ea915ae0c689468a570b9c89292a889c746b491f44e1833e023437644df833a532a25dc4bb0efd130600d956689772024833447787a22d7a11fd1d70ff908861b0911083fb09840fe866b0c3208fc3ac822087170654285423f8eba1d9411f4375896e062c8f7430daa564224a16430b895a2102119c4af23b9058e16085cb0d91043627384bb071608cc08684e709ca11dc11984df097e20c408684e714ae08cc26f84bf0616058c267830d0c5a150c1d141638982043427381631526043427389d50716115c086830b09ce2a2431886af09ce2a549fb856f04b617ec51a416384660e2c26084df021a0c2c35784e702c61a9c3718675237605b4a028377087a0aac31991bd0a860dd4606941b0d5513060868afe8937154c190447788ea2a2a1c5c2330616126c2608477075e150c282816d24a60e2a26fc10d0ad9126e24d84c189ce12ee0868d7089370434273849b074629e224dc23308ef04343da43ef89863f821d7c6e30982140a1c5c49f0d66140a1bbc4c1022504f609e891a8467335c086c38b021a1ef411984770f560ebc1bb84e107de0df460043ef871604343de83af046611dc3d584e10616150c1cf8c00821b0e2c11986b508ee4f743d583af06ee043435b84e10f1a12ec1f78cef0a5e0e2439c80b709350fbe119810d07de0c2a25dc23306ee043435b830b06fa1ce41f780b709c20ebc1c5823308ee1eac5388ab5079e251a23bc3af15490fbe370862c87170ebc1bb82330d6e1acc1f7837d076a0e2c21e847887df13841d78a8087d311fc23c831307b10f862a1862c875f0ddc11983e109fa4c5c37186e5021a0c2c31685430a7e0ebc23a8a6706ea10f45428a830ae229ec6ad8d7f081235ca1f0c377262e0f84185810d04661b8c1bb862d0f7a4c5c3d58a6686ef08cc63986e90dc60ddc12d90770616138c31884bb0bf60fba1bbc4e309c22ab483b84e504661b94271837719361ba45f184df061611dc29f8d830ae62db21bbc37704661b942718aae86ef08cc37490770616183c35784e30d4e0ddc22b865d106e1ddc52e81630d4e0b221bbc2330dd241dc086830b09c61eac1f48bc508ee150c26f83771821137e185860f0d5e058c35385db0df911de11986e3021a18b418543e98466) (ReplayFast.packedGroup 6 0xb7446c889f11be0f1c2da898710c242cc8b887eb0ac61c6c42e4861896a237216ec63510ea343436e947910c2228416e84a51369218627380cf10ea3434430890510ca12d448048618dba51e43ba871d031a068c1e485b52156522c818463589ce033c43a8d0d0a5a147c0128529055e0aa44308399074212940ad863510da21ac483892311c20f1c8ad486d90ea34340d2886d10ca217c46083d125e521b606788751a1a069448288c311e221a2430c4e705520abc06788751a1a131c430886d11be241443486dd136a51e2436c51f0a5a18d444c889b10de2394436890a913712cc432885f11820f4430f8ff891332374433890110db26d46114865a30a456c1e2886490c3033c43a8d0d10d6241c49188e112560f1c8ad84b31225139e0f6887485bb033c43a8d0d1142228c45283c522b5033e43a81ed019d0ade0c6942c850b2f1423d40cf819e068c43a86b703d21ee414284cd1a110a160d280cf0d66068c43a86b703d205dc1468d250dd21b8c36581ef1a1a0eb416e84e7050a244c48088cf1166245c46382b71229139e45088a51152227c44c889d114e226c27385b507920acc2b98860850b21d40f78d0d030e0a14495890b11ca22f449685b507921776137857319d50a16292851f10ea1ee40f785871a1a12e414285dd11b222b447188c5119a0ade27385b5079215cc15b88618c7e19ac82645dd8972061c0d191630eea1dbc38e88230bba242445d83c910bb523485545dda7a6185c7a3868f097e234216ec86b10be215c437886710da21748b184b923264f4a067c7b910ea14b428f80cf099646ec0b891a705561af4a1440cf90ea1ee44698d1722ce34440d281a3075a033c418850902de05c48cf827b298208dc44c88b3117a47a445540cf90ea07ac067817d11a621d43dc88611a2e343447584a508ae459c0f781a5034621cca4d94c11a2a043412d827b04fa096414b8639050a17542ee85db05ba217c1e488d885bb4c741658de70eda24b490f88d4819f21d43dc886111a6345c47584ff1a1a11d425f84a5075a115c8b38d1103de13a40d281a3234e1af445a811b02ea0a340f5828510e6526c6988855021a033c1e480c911b2228448582dd120522d668682c1034a00a401281a30306467c0a088b5059a0a3ca6088ab117222c442d88f187924bca45ac1a304f60a5ca6088b491d734342968029003e149428185a906de12fc0b7817106520ffc8d386c108a1234e4758874850b21d40f788e1114a24ac14288d291d707bc2fe486183de147c292858910c122be25f839890c334349ff81ef0a3e068c00b903f1a2e377c47588af10c223c41e4949a9a63068c695d4c91b0934960d281a30d6a1adc12c8d2182fa07a268bc01f002e01ea68ac51f034614942c394c49a1b03042e691a68f730094014801f002e1ee2684c17102ee00a400b815d05520452682c3cd23490a16335812b0da606248bd91b7232e1db43b7876510460a1484183b187624d322e3c5c703d133f6104828c99f706441e285b519d532e60b8817706020572170d11d20da0b8465c407f807e01fa67cc6d31e1a0b1a67bd42119eb33dc67a8341065e376226fc54d09bd33de67a8dcb066a373267ac33d069e0d247da4987831606240c3898699e71eac85b4b6b96ca2b3459b93ad16d533be98e82c499d71b7484e4cc18a7a0bb216ec2b3025a4b2a015c6d109ed009e30e826b2895008601a8cc0803300ac010802700320b743dc4ce987be059621b81652251185630a86112211339e025806c99cb18fc132865c99c71acc28443e58ae6379a183c30707ca43c23edc53525161f6a66ec26b2025312e13793ac8807312c20d84031f450fae869843101ca17e4aac83ea99b711cc66cd15505d1335e1a68fb899ab1b742f24433856610cc3ba917a82970624096814a8d1f19a4369868e99a71d9c9084cd1889e1ad49ce417b82f61b22667c6f905cd202ea58880a8763411c1d84ccda79a0cb41a18fe2999307147594cc58a76169c82f87fc9983427c0384cbd8a9a515265ccea10822400a170c45729d10b7616e82e1073d32de12481bc996b3d1c76f821b1de532be2e083b499571d9c84348498cd2453436686170fae2122653c60707f12b265648b54994b09bc5324ca1802a004c0a98140993f1b2424a8b6896b754ec1eb4ac995924eb45ad4c9d840609f209dc13b012d326e7de8ff5084e3a4264bce9708223fb2646d5491e15253e9d6894e9917119c4fa4c7d93be04045144c7796062f7c64793ad192d1efe3df8e6298eb122426b4331a0a20cc25b0cb61078e2dc222cc45927f131ce2ff83fe98e3024c2d0438d81760e32637d4bd1e1214cc7834c6b9e7a194c7a04c6387a21caa627c12108a1312e7be84051f09105e74584171d0d312601c82ea988f432c01c91d6988b0ca4290839889b3122426c4c3780760baa16fc2df0632048422883f50a5d30b601c85370a964d5a60fcef50ca23be260ec6e30996140a52cc19914b10e361c68738983700ec211912c981b1d4c9854c0b878e2a425ffc5c128450c1617d830505f12ff626883a297f7063c9e14be3a17e04125e2c64d277d2ec624491ae902b11a41e78814974f0c4c6514ba58cfe0a325bfc04916fd0cc619880bc96ff07040384b6d8b3e123c1cb4b69aa860ffa5acc48f2a1d2c862ff8aff8912)) (q (ReplayFast.packedGroup 6 0xdc72b40df81be05140844af98a46180c8c0825895a7176c8334aa5807242e2269cc33133e0f1c62b42ad89a60ab426a473f83ee1cfa537c5230a3616224c3c2a909ad24b628d8586922b14f448a492b878e2cd2494d10704b1248e8be81ef220d246e2918632922f251c4a18461129513b610b863089d343a469384e909da53e248ac21d2245244e2a98328920310c44809275245d242e5378a71095229da484c9ef04d2294a483c28d056124160a48c1a920700ec5f14901886241ea47fc43125d523f6066823e91ef166483748f38ae215d456948f1a0ba00ec8e748eb83de06e2474c36b2221235e46b8c6488771f2421d48e5930a238e1e38bd291c332ac16248df87923192224c44914a923769848a7e908b211425a9480908b2be42538af6908721143b588430f8e33a2232c4651501236646c83c526f52366a708a8891af0f1c1e48c8e91ab28242338a1091a727ec64589fe91a34e048f848cf95261184545422d81d608b408a488b9116048422748cda0fe04fa465c675270d232636d85e4825b12c409648b3819e22ca439c0cf10e5231e3749166917f131c09a902a80bb017499848bb8db64592312c62502b9229e098815c912f02fc0164895831e5172096c12d22524e649cd4891a7024144aa6488d87924e4a445c44d23e2191410840018002002c083430fa51a0c3a444cdf71f9e0d147f948878a7a4adc311487f808248b2038c03300e1155e2ab95208f6f117431e84a707be4814428401980321eda43dc019197521e600c8c78827b006409e4131803204c243bc019231521c600c95088d8b0064362462b803218aa42bc0192631215600c9212909b0064905467180324352312c019239514be00c910c8a27006433842818032409a0f8c019205100b600c802c83b70064297410d8b5a1a2c38987171022203c31285131099033e0678239050200a6166827a802f00a400b8114819f225414082cd021a068c0678277055608c44658ebb0c2e231a067c281059a043406781d7003e005c0f881f90ba22154118807b03b621dc438885690ef068c705487183463aa475d8d9b0b3214e442fd0ad235a169a42bc10d03463ac242ad041050107c60fb8281059a096c08680cf04fa0aac154887f03e21b6416387710eda1cec3a59145110e538c03181cf0ae62242140c10d03463aac75c828103ee07cc2fe8eb710be176c3aa8928850304340d18eab0502215c44a826f10fe0a7c42a88be90af04340d18eab0502085c136885511910a0612f826704c628ac14f88e283b7068c75c41d986fa219a086c877052e21dc08682ab112d043608681f510fe225443b810d03ee0aa442b876d034a068c45d8bc510e21b4c3b280cf057214b428f85290a4a222c43d84e50c7a19ac0ed919c821b21dc15582a9053e0a5c086825b04f6225c44e81a3034a2f1443f86d3058e1db4140863904b2046c0ec863d111107663b280cf05722354453945f025607648ce42818da6224406785b7243e21ea0f8c1f110fe225444b887118962232086c51f0a4a161c43b829f052e217c08680cf035221e406781d7034a14949f98639112a21fc1378280918b4c9c6d84877a08221da461c573123522ee06781a910f121de06781a910f2033c0eb81a50a4a4fcc45d863910aa07dc0f985fd10be043443b82818bfa033c15c81a510fe225443d88910dba416c2db85730eda1fd47b482811eed21560d1801f0a3e149400b807b2982161c0fa885510ef21fc134887690ab225428f81a3034a149400b801f00f653042c38563019e075c9f9863904a205bc5e288c310fe546442a48c38a5a147c294852508ae142ca7a48bb819e075c0d281a30a4a22ea460d48f1b3922f60e18ece917709449f981750d760a32434c869073d22e65e2827a916f00e4174417b82f205ea45ac47906dd22c62db8cd4861b0644186473fa65e1cfa456c0ad22e904de09b8cfc915708d489b48a98c0e23da452c0bf154915ae0c8856a8b97047c2e54075827201d2451c6df17ed0e362e2838c914304346b6489f821a353244ec10d1a3902e600c81d7019e02e244dc33f247522669a8932490eb1b349d0486f8dae481a436c41f200921ae36c93d690d30e8c263839890cf02dc39c486583ea09ea255c4ab0fc5215e369947922f6215a0edc1db0fe907660ec86fe8f2f1e5c93c485baa0a3bc2243c1c11d650b765e2847883e306940d18bc50a5a147c294852529ed033e43a82dd019e121c0f88867078e216a0f8cd0d03e222c41e288b8890f0b7443a848703da216a243c48705ba21d40f588ac890f033c0c780c505ba21d468686df10d22194611946708ae121c458486983de22e2433cd0d1161121e3b988170eea1e8c38e84a50b6a121c4da90ab0756179403183030ac60dbc47440cf85ba033c45b42dd90ea07bc16e486188ce4ec231ac6e10bd90b7616e8635019e21d468688fd11e60f1447f463590ea07b400f81a3002e18d403d94a090bf3cac0d18eed03863ac242ec0ad229d18d612d887505ba007c0d1801700f6526c2b181eb1122033c43a8d0d11fa23cc67d88d685bb21d40f582dc89cf3b6c77682191cbd0b7627380cf10ea343431a82dd10d6241c49188e1114a0f1c8ad84b512250b7631a84e7019e21d468682dd10d2217c42b8865096a219a16ec4e70c6a033c43a8d0d0346) (q (ReplayFast.packedGroup 6 0x155c826519da702483c19051978bda42dc99a48d191a22f128cac0950059464e529826f14e9463e7a981c51b75429619f8da89af3423c00d8d78896f2d3c5a484b7158d41d60cb80d8893b04f424e4acda41a2b32835d1b908f1301e0ba809705012efe83a84d695d330045df8c07275a2ba2815c3fd05c11d4615f8281005a060c0798258815f02bc3a84c61896e2baa5c1cb83228a31827f6c82720553f364139093214a41aa626d11f15352bee60d811095ab12d42598ad4908b21146268c3b095e2bea6adc45706de3fb266bc01b06513336675862c976f356c5db8ccd1f6e0cdc7e64bb7a9de0cd466b4b7996862edc5bc518b909e38428bac537252a0b9a8b8c03b1c01453e8a7826904da298a8a7d14f14552c165828be099c300fc6705061868241828b2c6490ac13b7e3248edea2ab070c756514f84de2862667c793199d3dce2e1949495932b245994af798822dac5e78af7187e312c61d4f6f8d721b1c2f64e6f9cde3dcc2128f6ea29b525c8a68351068a3e0a3a4c6b50e9137661a28dd8a29b36ec1a18dc4993b095c64e8258a287091c13d5141850209ea6cdc1c51b3544fe28b85230c5944be1cc8491074544b604a813d073144961a88da4a21b0cdc19c8db09bff527413e433da21a3c3c793833d1b5137c66ea8dff081e37c25adcb5b2161448e13d907720393c767598f1101223c72821c1f10502193a2cdcf5d1f1e3e54048c59b01220e9c82192e4a23b20e49d1847a976f06a45db510da8660d3c19a8da4a10b421419a83411df544269b68efe8c0b0afc0ed8e870c0a4fca26fc2d709bd43ce2fb8f2ea1e33c7470d8f1121d30e9c1f6957107ad4396a728a5ea1b35534190933b241d435e5e2954d23e143564f389ed219709ac4ff4b779e7a071c6d64b2996522d041328b768c9f154432750c38036207a51dc1fd147542fe74382549f773f0c7dd8e80a16b3a1c12c48f1884e23c2857c4470d9142ae2d081da85bf4d1416f921ca13f1b543304b0d938e0404501467f8a7a118c7a6467b851a19ec33f4b07844a08bc07c44a9961a12dc2548b069f03154caa54c33857a1b246198f80a13b1b0c0bf84529bd7168443c4889911242746ea83411bd542761a4834f1f8142268448dbb068236fa844c349069e3dea83bc6bb20ed4216781832d1e21420e361817f28e6348a83bc5a11d0d41d63409382913322649d793b51e2941b61cf83a30706135a835c05d0651415667e90e0a0a70e0439c4c7d98fa2a72826c05d064d1a766a881b68d2f1a5c34e503b9d0e1b22817c6bb05120952814c0570379409e77c8ed5043a395a812c05d0645407612b82592023089413e5005925625827f6c457283d3f8e62b81bc9fbb09243644fd5833609ec12381829f9f109c733488ba0fe222a7dec04b0a9243c2782cfb91e0a10947854fb98846109c7a34fb5884610227d1c409084e43fa7c0c67b03b53dde4cc864903b53c364aa8985135a4eb44d94edf86321582752c3c7179922560c788950d5223d2582cb0519224eb464c467f8cfe076a750c9a3078a26b2725c411084e392a704ccfd1c0f03c48704e059c0a38242078e068d3b1a743644e9d89ba31d41cf4e039c72380c2128e349d2f3a5c21184251f093a5e7c084271f5939e62108e788833107420f84191fa93a2e6df8f9d067e3e1a743c64b0c8e076a741c59f0d9139f64f18ddc9ceb36b479e834b1e0511161b6844506e132de2ae8cb69bef3ecc7d584251cf9376629d8b5b0ff9260e99583bf130535c66b88e5e933f267c4cb86171341373e486827a9b9714dc9ab484f8a6e213c6244d9b8092152c9514d99809e4ee26c1c941126604044974d819c4214cc70f4d7fa1ae15f26bdce171d8e00dc2be45138a261a826bcc87b09310ea62dd83a89aef02540c14d75827a127a6b9c21f1e8135c610f8f2e9adf07c42274d6d8afa138438642118c0a08426b5c19d1d6112662cf839882f712640bd4d6984623aba6b3c3830b4131fea7982c89783258c1e38b44924b098c0d48924937f2f044bf49a7934e31fc1e189be934f0f344d34d6590f61282405c5390d16202c6614d61874e415a42ac855005a10046afc13d070a025a6aecf290292385a5afce111de6052472b4aed896e12a4576496792ce0f0c1e68b5e9ab73f749e64d59823e03e26abc85501b135561a290a2924b073ca7390128cfb328ca8a43bd871219f449283bc97ef12e45fb4d53817207a26a8c05b00ae060a6a6c3c5128d352607b860b259d23f601a88fc9a8f14d48174d45a7460ff269fc53d225d34ee10e93549a6f008c08a4d3188a2048408a4d27807a3352204cd2708123a742108e82881310242058e8a9a4f51dc7524d25845244da1bac66b06e913a605685b522810176274805c9a3b13a48e4455789d2155a312c4e90c49345e2749544993f13a464f4b6989d22da268ac4e92389249e274892682c713a40b14d1189d251f2686c4e92a813426274931e99fb13a4aa14ceb89d254e2674c4e92a4533562749054997713a49904cab89d24d02647c4e9218518162748604991713a48fc40f189d203c263cc4e92365319627490f283cf13a40f3483f89d220fa62bc4e921c930ce2749084983713a482946c989d21b220c1c4e903052fde36693d0951b0624546911897c709bc233911e800b0034002809e8213) (ReplayFast.packedGroup 6 0x21746158997079230f210ec05500f600bc88190eb03f221cc6708c6f04fa085c13d823904b64c0c154822505560a5c7418545196e091c2af81bb03c60cc41cf83a3097e129465081830a02327c364859d05c219940ed89d70bde2a7410e841722ea2f8464c85db0d21105e2b989f4866315144398331082e426e61f8c411e9223967a5868b1e8508767338f4b1dc2087478343318abe136c43d86c90a02060c24684910661155e13e82ab083223940f686eb04fa09ec1af835d19c20154154822511a205641cf83a309ae0e141be855691cb10641af88e504fa09ec02a81f91d0708945e28e8303d205f4907909a9d071734a1148e584fa338402a81a3196e4e042af81bb03da078c26090eb26060aa415582970a8a3f543758e83028110661af835d19c207dc26092690832555437288e4883310641af835d03de4e043a48f271bfe53e2934c27b06be0d74934850b02de07bc9c08c4d8e924072472c4bf232e0e7a20cc41906ba142c0b7827d04f60d7c11281ef27021d2412c441984fa49a4118827d06be542c1558ce10a8a01540fb83a3094a1d240f79381220621cc1ae825b055208946ff94f91d3a1064170831511ca313293cc31506fe076a467c3c7119d31366268bdca4eb24e41e38a56a4d307bc1ae815984fa09ec12d82a90556089446894f91f91054e0ac815303053a967528a80a4cb04f42514c0b9a9a0f4460552618c8653e290cc9fb13fa0f144f9433186624e02807c6c120ed3f4e515900f13cd3ed642384789f47084c9fa8d0881e732dc8c09495217a1b22077c0ef01e53b7e82c835d24053a8e76f8e8996d23a0e43d86c8980b16fc2b044099f4610242128fb48e571cac4fd4b3fa7163b4a395c72b13892cf659f8b3c8e57279c4f5872b14012e869a3852715fd2c5e0bd9218947f28ac51f8b170ae62e8251fc5772899200e4018c0484bf097c51f4b57a67a0ac242ec997187a2f3c61586dd10b92d567448ea31fa52a4652b8a61078a297a4dbd3f519d516762ce8e82933b26dc1cc499b933a266a534cb4316ae0f2c5aa43bfa9aa29a454883bf15694956a4a8ca2a12f215c651410d884a043280ccbad223e2e426bfc48907f531162cc8d7e8aaf0da462292cd091e155a7ddd499168530c68938fba933b425c4ce83c7186126b680c89ac963f2c7458c83c5163d24264848a1a9b4f369c92f85c910cd058e0b1936f03cd43568a790d48bc316dc2f04d4d9292353449f51759cbe3cbca228efea01f099c50a4b3f8aee2cfc5fa4b3d967e2cf2751ce891d46108c8075171a13a3dda81dc2bf20753ee661494f898ab11e48318bb124051d564fe8755157530be29085190b113006479851c8a2314448ba4af5896a12cc57a4b61807245c2568cf091dc63d3448a8e689337266c61783c918a9137e2cc84de935b51d4600492d915e0e8a479c5231259098e4fa826314b1105e20b953f1f7239aa46fd30111e60f4446f48f3930a447c4d6488d91e62c2c2bb8ad088ef4e545b09395111a11da924c857077530165a18c050ae6300a921c03925dd48ee8c989ee8fb318f43ec4fd7840a096259fc5750ae22cfa7e9cfd7084a3f4a914c4bf09fa482e85e856c987f30fc5a985731879456682c91af11a143ae00a90ea95c715cc571503d8d8209623f7c7ef207a4972254c4f10951213e1a1884e91fb0d1447e4ad38a662b4a013c45d004d210e256884281bf00dc06f4af98c162be2672c6d919c942a605880d89fa31b747e8481980722062304c609241517160c590a8877b17141de46798792456203ac67900e9473e244839b0a320e5c0118c578a360ffa2b6c1a718ad087610e856c886712c4219452b8a7a14aa11fc035047d029613380a4998b16646624921882624828a5c6d52295212625788488f7b14dc3de510185b244027e8c5752a1921369f7884c9f9741449c048e5a1ee2392752c93d078e29e25e8c9811d4a2f42742d34f16a930ee61d8c2b078e265a20cce9d09ba183483681da882f3a1420c841685d300ec8e782e89d0b3f2c7e884251d0922be457839e9e3b3b2c78e8f26a43b3bf47568efb1dfe02447604fc790e63f1a90dcd711dd944be897839ea21344247934bf9a6e61d42368cf8b0da22fe28aec25527de0a02872d0e513f542fe85f81a304a13f265408c81223e29527dac40d1f6a3f2287fc2e113e92b26a7f8ac89f0f006c8474b7384de2842599c26f15250fde36683f690ef4fbc43b4a4d99fa114251dca27156e293451d8ab8965f4c3c52f4b2d88ae51ca595cb5526ca2cca079c0f3030528de2bf91ad20d111962328a7a84c7098c51b4335866a3dec1978f8696474574164426596562c8c1328b2e964f2c9c5ba8b1d16e607f4596469183121b4c34850ab83e211427e3c52f21552ab631e8aac9f4743fc7d18fc7081148660788b68a42711fc6914f779eee1b22906c5c329bd0a6611b82990429482e144820ea40f354484752058b06076a8fcc289044a34228f7cceb237947b69c0836ca3d336b46648f3ca3c70cdc6f051dd832603628edc63d0db20b1c9618aac8f7b00e43de51cb8db20b1a6f5c6bb1bd5472667f8d0b0382331a8e2c3391df546fe29d94fd0b4d46de3ab880ea36b20343c187fd1b4146ce8518dba866b0d0419a8f78a353069c0dc8c5799fe315a8d3d2270745467699d919ca09b)))) (q (q (ReplayFast.packedGroup 6 0x13721fdc87b130d0cc605c80f3043a09ec198803f00f6014c260887305023132198c36908ae1514a8582ab04f61d24875887304b620cc37285ed1ee614bc103860d121a0fec0b782a90a1212fc53d8a8514aa29f44e99417150d0a360f780b8848f49d452f4163a1da0a348e640b981e6087412d80b90ac60d941b386ab11e607e48fd8163127a29e454190db14a9058e87584c110d20e8c87690e1094a22bc17094f911be3c9a05cc0f303f209ec87584c110e6058c01f807b050202e4029827b048e07e2173c405083e3982123c225233d058e10e80f303f247ec87584c104b6018c3df816305ce0e5429390e10c2a091a173c16301e61efc10e81f923f6075c875825b00c6091c30a83fb09022a0c2808b130f71058e07987bf043a0da447181f923f609ec0b1839f18de08741b480f303f247ec0eb827b21d6130419583a3115e35fc27e85910b3a091430a859f05ce0cc4568459f98de217456841638982014c12483a3073e01ec14b84ff115e13f425f859f1942058a471c0f3043a25d4471836303f247eca7c899b1e4d1efe0fc87bf04f525d607981f904f643ac260887311c600fc178807b050202e4029890d0ce207a2471c21d10650cc68df877b208e0cc242ecf071dae384c7568f011d823c2c2a585f705b641ca419c47906d11efe87584c110e600f48828227050202e48cf47b993020f245e6473d96fa25d230ad127295d10664c288e317b90a3601e815702a23472079c0f304f904de1468137232903ce079807900ee035c06a827b0832049c76f8873030603c48ca4419845e03cc30a873d0832035c06a81f701e20d9c1b189f115062a142b98d7f16aa29ea20cc73d06ce0d8c30a822f03ee031419589f115062a1420c8573224e3c1a39ec21d03ee0354079822f0c2a1cf417186430d6e0eec3dc92270f7e27c45418a850ae63cf23dfc6150d5d1ee61b486ab072212241708a7a8e7b18540f681588c2b08bc11280d701aa07dc062832b0c2a0d8c1b38c6f07461cf427884bf1a221e5461891271e0e1ee41ed87a9100e3b248338ad08f73176c568479588322a7239ec4790c2b08bc07980d701aa07dc10e825b0c2a0b8c25f839b1a220da41708563153a2964031905b0ee21cec0e889f48c2b0aa4155822f01e601e403b80d701aa07dc12d88730c2a469ca7c8f3d0f7e2c1463b857316d518561cd82a9055621744cb8ac481e703cc13e4409827600b2079c2a904f608bc11280d5043a0edc03c807701ae07dc12d81ed052e0aac419873d08ae0d8c1b3839f0c2a15143dc8a8303061e5409e81a7230203cc29186cb0dd613f4204473d843a035406b822504f60aac419829703da1cf41db8f2704f601e403b80d701aa07dc12d8873180e060c09e8b3b034e52e407986cb0dd60b8c5c08a5516820b1a5c0c4a504f6035403c8873180e07dc5f04b418ee6205c3b6874b14f227c4541914b228a2e0259dc27b04b21ad49304b13950a29ec53e89f10ae6476a562d14103051cf613d822f044a035410e83b700f201dc06b81f704b607b414b82ab10661cf425283a10f72301c0c1813d158a115c1b183670a8a2a0c3ca81a7230203cc29186cb08130fe45898409179d1e563ca827a958b0e8410e807703ee0cac17186eb24ee03cc78e483380ee07dc8f884750c9a049c76f8bc50dd6060ca5c8b168e7b0aac14b81ed04f6089406a807900ee035c0fb825b00c61cf41b18367073e15143dc8a8313e218540c1813d187e03cc3cad03d22451cf610e81ed052e0aac61580d5076e01e403b80d703ee0cac12d8f1d0346069c8a19183030604f439e86cb01e51cf639e8a9d14c20b1c3b8876d105e1d2c5c28abb157a18f49f3473d80c62c4c5f28a630c7a1cf45a08ac5166e212459d473d8f2a15cc39e8833213d2f965f38b3917b22f9430b857320152c4e03182c70ee21db439d882f0e962c4c62887952382280430b89f498a32a4c8a28a1096271db43a587710e76018c554879513e645145894c3f8d961ad412c81a714aa0b1c3b8873b0f2a073ca2f8c5118be176c69e4c2b84f6035403c807701ae07dc22b91f129f2190c36586b710e6301c0c1813d05c609ec22b91f110e6301c1db94f909b62f8612d8c3d058e1db43a5877510e60e7c17884bf2246069c5f08a9d170a11746154c3d94b6298c22e8a5897c3018c16387710eea1cec5f08c2b08ba1e544fa4c2b8ed62a7c558884114a12f863b8873b00c62aa43ca89f6970b31b48a28b84977f3cc473184131e81265e15584d7116721cc09e4887a1e63b6a42ec3a31abe135a3a8cf25081e3cba3a2c10113a51a465ff85ec8c2b1ee46034557977e0ac2238c5db1e0d105e936874526990cc61988471082d140678d87ef066110666378331082e023434885011e0d105e20b8e1e8663521c768421d8aae0d7410e82e3066212fc32186b503da4e0403c80d701aa0314670835f18de106413e821704f601541959303045e37fc80e8d1102ea0b844598a9d0ea2021c8b492cd0a8e1a4479a8ecf1cce3d2c7838f4905b617d40cf8599110e18546674691882e140477f85db1e1114065b091d705cd105ea428e208663155c1ae821d0c861ad40f6938105c601e406a835f083209f413d8ce1260608bc6ff901d023e1abc4f880cf180e35fc1708c3f1e7908762ab841906be0d74195821c848f) (ReplayFast.packedGroup 6 0x2e9684489ee96db309c59dcef1270a48ea243c48709e607d42c28c271de20cf491d448789e617a42f581f503de17446138d23167620e491d85fb19ee154c19393810b16007429f9055090e43fa59dcf7f1b823e9c7cc8e770a760d1461b877f1012419c7b2449baa26126a51dcbcf236652841a08bd88f2b1604439858321be18146198794919f16042c1887310e221ec26b44f38b02160c2f485eb03ea07bc0fb8873119e13cc87288390bf6181451d92fd16762db4a7f837f070627d45d28fef094e27e25d2c931078e27ca59dc1f516760e6ca7f4b3b894a0d5c79385e9076a07d40fb8bf8947707bc2f585e90b02160c0fa84f3107217eca7c8a3b16da07bc0fb887303ea20e430282bf21aa53fc1c18b3a9017102c4054b3b979e423c1548297003a066c59d4b6d83ea0e84a7f4a3b919e13cc0f781f5107217eca7c858314760e6c5b64a3b89e607bc0fa88390bf653e479385e9119e0d5c1da81f509e643940fb8a3b078e2ccc1234a3b919e07d427981ef107217eca7c8357065617448788f3e89e707dc51d84f3174a37047cc8965019a38ca5d2c8d309e728ec467858303de13cc5b6c787002245f45e744f3947607bc5b694f90a8a13cc5404b6d9476233c1ab85830bd217ac0f781f7174a1e1ca7c8013002a47242a28b6d294226647528aff0ff52e964678a3b06ae17a40f781f7076a53e42a28ea5294128ee7788a3b11a5217e2cc885e9477233c0f794f90a8a17ec6a294f905e60d5c2c085830bd217ac0fa81ef03ee21cc8e484f3196e0e841bf8383070e35bc0f8899d235e007407a8ba50186060c0cd82a9055e28ea6a2c39b29f20d5c2c085830bd217ac43991c9196e149c2d08deb10f63ee269eca2b08ce289a65bc1db10f233f42264bad878e2eb2467c1f5119e53fc65b48cf874607bc1b593810b02160c2f485eb03ea07dc43984a5196e439441c85fb0c0a0e7c1bf88cf25fa2fe479348cf83ea20e40f785fb21ca07dc5e794a1119e245a65bccb711a63bc268ecef7237e3b9a65bc1ef06d64e0419585d1196e1a14667d4dd2366143429d91b4996f07bc1b59381196e333a66cc0c31835333e19585d129ba38448d9846318921dfc40490671d7d32de2c185e90bd632da666cd0f1a86353c6628cca996f47246664cad803a2cea201c4031de13286541893d079229e264cc267146531de2b692068897112c7034c6d889a1aba05ac1970169156eaa6855a98bf27d44fb845d13fd3146372917e989b08d43184c3f8dce42da615c54324a52f065e08b4897f343dc8024bef863601822e2cef9080a3bba2dcc5b90b892c5e58b818297cf0eec05f917c97cb2b44738841f1f092f86a6e8bd917b7166475f4bd9a9ba46fc8d94bcf890e3bc25e6c541220d2f2e74382568ab74e8c190933b0ab6095a5c2c5cd17092f266e08fa51efe0d2c6e08f571f4a38cc7bf81c518592ede066896296ef2ddc7784b85818207a24bac9751b0e071c0e08e26970353044694b7d888e16725abc0cd1b412d568c78f8296831144a7c4b3b803605046a844bd802212f2595ce8704a52c4e66c846e85d3002c1744b05a7e6437a57cc03500d92b9629b853b1f5d2b4620d841d1cfd2b165398a498ae629d24cdd38106dd265e29f8586930f351492549819ed236e40e28f5092eb38dc6c481c51c4923b69c0836a91c70104a9348dfa856044407484a289e752842798ef291b70bcc02148af9f9602f242ec46714b120ce4ff826113d11efe42b88668f7335448be4795a2fa0074476467d93de29d41368a1a8b3f416431b844d089e15749c845458bf606dc9c081b9024a552a280c57113f9121e2438dac842703bc109425f84da097a1fdc85707690fbea1682c917de32b204dc09b057e09ea198d21516ad0a361d1839f091e12620accbcb0ae62f2204dd30304fa08bc808827b0136020c0fb80d701aa4dd4a78815919c200fc9568bf9178a1ad436083ef08b6190c33e83bf1e4d0566808827b0136020c0fb858d018a53ec1988bc508f6116c0ac82e3051a35fc1cf88031e790a361708a9f153a1e542b88f3c82b3020c13e827b178a11ec22d82ab055207dc2c681ed04b605641d1839f094a3a7426b837d051a46745db433184fa0aac154827b052e026c04181f70b1a07b406b80d529f64dd41249381228652548c08183194614840a0912f10060fec28083312135140624986c909fa2edc53343fb88fe309c79e43318b1a200c5aa428d94e2185488f8bc2843b0f7c0964163983a147204dd303013609f2079ce851655026e079821d04b6026c13d91f12756049c76f845706c6058c87581ef05562be41ff828d09120aa41d18fc8851b0e7c1548fc882c709ec8f8811906c6151476f93ab21d621cc0fc816305561baa0b1c1270c9a058c12c81e503663a220b1c64d0486081ca018ea28173109c797409b81720cc42f485eb0b0616041b383650ac603cc10e832b051a460c1fd85a90a06444c0c2816f02e21294863816304f6243487590e105c20a5c43981db0ba2096c80e90770c720dcc04d86af187a0e0c67787750ed629240978a9881370b842c88a9f14f63cfc6f3838308c646fc2d38ae511b62f6c5e98bd9130a3edc71e8fc5100a026404d92d487f721cc05c8331051a0aac2c1858106ce0d9413d83fb074605621fdc5e90bd60fec81d82a920da)) (q (ReplayFast.packedGroup 6 0x2e8c1d4440381e60e8c25f8ab92566516c28e80af08f617a40fa85630dca13c443985d112da2b4414b90bb191e18e49c780af08ae07dc2e8840313160ea45a68617169d2b46aa3858b1eee0a5c85e4ab981e60cac27885d1080627c405784752372516c1d18a01097e2ae44fa4ac9887e327a4c5cbc31316546460b4ab993fe27144fc884913ed293600e80c301dd26fe87088ee9333303c4c983c718492606092898092db343c6a58ccb068a33324b0cd95084e37e24a7c96112da253c4b84981817e50d24b3ce971ce239e473f40f381e611fc0574965807233c2474c59919e1121e4df8bc6886707dc2e8914d12c6121c21948cf92ce2f0225dd05f05d5111e223897516aa260429d84bb189103ce0fa899921aa03cc19588e9298225949cb88ce92cb53040fb85d10866121c4b2499981e653040fa832b11d20aac1548ac90746129446790e512bf43dc4f648cf83ee1744219848712c2447c4b644d182fa301a243c4d1090e03346dd8c2d1b6d121e6c48e29006a121c71244d19b8a033471b44878a9638dc6e58e288867527c7ce8f7b1eaa30b471743bd93e228741368a8481e70cac2e880af03ea11e49d1883901e60ef415482af0c62218c1d443bd81e607d40578479274620e419588e90ba20e8c25284d1055218c41d4829b08660ef45934433999e4f1c5f043bd9072447c4f643a99f663db42438f8481e707d40578479274620e41ad85830bd617a419588e903ee21cc2e883a90866021466691ef119e1a1443886a10d2e333c7bb84d5087e0ef407948cfa3de257c57b8e9710c639fa219c3a903ea02bc23c93a3107223a41558fc8875307d40578479274620e40f785830bd617a419588e903ee21cc2e88a4d010a0e8c80b839f199a4304467837312be26646478f770d0a0a7421f859106fe333c10788ef086632341d44a4d83ea02bc23c93a3107217ac2f4832b0ba20e8c1558ccd12bd20ce0c7818b125d097e419825f1fa528ee8518da292bf160c43988cf09ba41b47bb43a994562c645878b1d12be1b5c1d440919dd23afc7768eab01223baa474c457015d17165558ab908c22afa2d2ca7b1502119c54240af8b4a02bc2e245a59de216940f7854509e6116a3cac1ef2701085610a924b189d169605785d106e216942e2c37103ea07bc41c923b0bf6116c73a45a597923f64a6089ee89e702bc1b84487998a3722223cdc71eba07147d744338b4a3bda0c2c1ef211d02be24386e503de07d42f485a9222605cc0578085030a1504020913d022250ac60e801d196e45f42e588390b8a3bc20c2c1ef03ea121c0c288390bf61b9405785a902de140c219858308b62cea219c4331a4a09420c2c48703de13c42e8818509e63bc422385450d5d111e4f88403a3665374a508e110a762d5c3ac4185830a100c2c18ad08807121c37285e90b5205cc60e8cb70a0612fc0c28b7d080607bc51d8433a70223a20c2c4870dca17a42d48173183a32dc28184bf03ee02bc0fa81ef0ba217ec0c2851b0b063bc4877908908062f0c4f78ef71a3a2ee45bd898b0b2606a49944185890e1b942d4816f1f0217a40b98c1d196e140c25f80af10e617442c5832b02c6164429390ef080634720b1cf8103b621e452640af890e1b942d4817302e205bc0c291130a0617a40fa81ef03ee111c2a08585077602bc86a8839174a4f642fd87950aaa423c008801d0f0e415460e84bf02c62efc61e8c5f166630cc13780ad157e2aa44f0843315611e5641c854110e6095ca7f839b20ed02be2f484870dca16a40b884470b0a0eec281854102e6444c0f7887316a615542a2908f21be004400e86050f0e0c0482a85271de2058c6f381f5222207bc86f85e903ee21cc05790770f2902be61e81a7046e093c364866519de1db43a58b83153e18f436c8a89015e28225a9cb531a8a121c37285e90b5205cc5a98d4f196e140c77884bf16fa17162e28d869bcf0b9c77c4d8783ee25044fa8e1116ae52826a7cc1d1a8b1abc7784b53890e1b9428184470a8216142d4816f222617a4439844f08a62d4c6a284db091237aa6a2c6e50bd215042d4816f08a6140c4398d4496a716a40b98c1d16a535161cd8dea96a70ebc3c3801516d1111e0fa81ef088e2d4c9c0836b19ee48ea5a9c1f5090e111c5d281ef107217ec37285a902de09445a9902a974b27d4a818a5896a7121c0fa844721aa20e437285a902de4f6428e8c1d29fd111e0f784470a8a4e041b58ad188b63bc2223c487088e307427986850ba2333c4f84447890e1b942d4817302de140c2f48cb715a2111c53d82e1205633f445482510c9e323a223c4870dca16a40b78f810a06444c56884db09e617a40b98cb710e61744533858306d621ec647844711de35145a94ad1890e1b942f485a902e632dc28184bf15a22df44778a3b947627d25beccfd07f12b4624386e50bd216a40b98cb715a227d41708b7d0b062e947784b7d8bd2121c37285a902e633f40b78f8110e6162c0ed836b16fa0e7a568c4870dca16a42f48173196e46cc5e78ad11477174451d4d4591de28ea65bcceb0a3913ce195908909e530ce49c826f12952fe65998a5697b73b5c10d8f0a97b336d410d8d9e906720cc7e945a58a7616941764b6d80220c9a591c593164528ee51d8bdb29b913ce7bf8dc11f320d14533448789e607d424388e316d9) (q (ReplayFast.packedGroup 6 0x3bc27f3c1f30135334e669917a90af215c68e48b19162454c61141919502064452a4df3a49a37ca7efc1f7077d2b3690083b69087210c5664fdd81e22c827ecc61727da4ec2592c04f018512860b684a0887310e45924ccba702332a6fec04900dd37b66f6835123c537b67f383391bf90cfe6f68ffd067e3f7a6cdc5db1b353f4e23c942508fd381e2208e06835f152c0d74fcb91e646f27dfcf3d0bb63cfa7c8cbc5241e0ca25f8c0491f7d2f5e5eb8bf09f13442c84f4e739ce63e442098f8895e70c8c19080112a392bc60479550911b22345638af30ae62bc27e0c5991f81305e1fe82368a3f149428f858897bf5444a698c16908f211c8314bdd97be2f7233fc67f21412dee9828b7a97eb150c6214bd797ae0f145fa4bdf97a60f145ef4fc983ee163274bce971de5246e28b891a976707947ee4b97972e43dc5d94fc5964e11527e0c539256933de0ab923119ed2be601a921715f13efe57c803525213ee64f181e9170a506237cc53d0df13ede0a48e7a9f673e147a485391e953e1629a85331e99056659e8158821b14e40864ba98ad62ea2476d18311d921c6438950a87ef1aa41fb459d8bd616727bdc56b1752297a7bbc7152159222e8f8888a9e0b0c4c1fd4bad9e0a39625d4c18f127126563a58211a28a20ec4ca420d841a08424bccba9175a25e2087c14f021d24ae88f892a9ebb4c744e74d4ba912295a5bad15d0d764992505cb271a9645c2421ca0b10862dd27abc2a30d4d3d562b681be92b312b44ac4f1d836a2132559d13f24a62aca789c27b015d3c066408a809c7f04549168e3e9d93244c1b54ead880e27d2051c0a318913a960e18f2a9d471af42504ea19dda071e6d481c71e553a5e55c8dae9d1307bc7414315862a4922741c36d270202ba66cca89153a0f244a049bd990a3364088443388664da2324c6b313790c66324831896231724588430785b60c1a73fc6cd28750b7e28d82de861f0b5c1874deb8d8237aa6bcc1a31af139e620e90fa95ab421488449bd8d7a47e246bc9bd15aa4c0446b8ea09a4313445e54671840e3a1c12b86711a4139de18b8d3697ff05d40be8bfe9ceb34741944e71811a48fc86881d291af0f4446b4477a98211da725c31306d938fe07384549c7b418c23c4e3b89a20952714d1af07f20ffc5e281e301e1389e69e8a209c4b148c32393f2964f1ad459340a38072028a702d1ed298137c6a238df1289137e60f294c09be3195432b8ffc86330c642264dd398ba0f2461a42e785ce3ce42038e6a9b9b0c542e483b480ff014c03f40bfa0a24e0405f4dcb90ae1ce24d7d37702b9268e4d783c1134520969db92f306a220926e4c3dd02593346668844c9b6f397c01b8e1698a712bc6294d959d3e402420990009a6319146984d8781da35ba6a7c155029e31923c9c7931e1614d47834d299a5205246764b17888210fc58b4d4d82ee0eec8964d4b8c0e11326a2c24505121b2269bc0bb0775083615e820c9a4b04f45594d1d805a02ec8294c17982a15cc60b4cd782e216a2277c4ef2049333e3719150859f0b3c3754b8d8c7e2e32666ccad211d332e5e2919c990732c41e48c82994f11744a14461941a118450848cd919a083a56ac467112d282e56a8acc88c31184505465d8dae1972603ccfd180d26de01a803b1b1d0d1e1a38dae9137054425e43b7936e18ca1a3cf1311363d0a05fc3b7076a02fca5d41579cea055c653834706a63732653c1571f7e0d246f44b4992c62d2c1e88b4892df0f341e5896e912f353454783c91569173e2e786c8817702ec44b4c4f88be47a2619d27723d130b60778926983b07cc13e4b11863a45921a0c5b70b6a2c4203ac0750419055e1a78341069a374a0a8c15702a2060a607c0131a6d173e2b685ce980f43bc24590af175d2ffe04b81f0850b0a1413d4be1819a331a5e4c28104b12f1e21e8b7c978319d46534b0396060f3c4aa4bb9a416423a5d7ccfd21c524a67438928959b2b345b24b578d6a2d5a5c1d05929f1178e2b985e285bb0b7413d4b7b96ca4d9459b4b578d761b047bb4b5581ea524a5a9cdb51e96071475d4b4d87f24fd45be4b3ba28e026a59cc08f1d892cce01c8e16964f1aec36086c31eed2c6e58d8573175d2bde139809a95a336140e38e1e959f09bc4f044bb8976169a55cc1c71e852ace43d84a2910b2acc4428a2a947738147258e3b1c7d210e25c8ace8d1b210c346498ba2f62cd24b6d1ff266e076a340d24b0d0246ba21cc439167110ce21991c51b4510ce19683451b490ea60758d0881e72a7c52c826b144102be1d480af086603cc372898b147607d441c93a312d928ee0fa923a93171b9423a836d0bda42dc0fa869129fe16f4231496d8656542c85b8f6f19d2377a1c6c38d19ad18164aa89ab096226ca219c4330752111ea6089f088670ea42e8914d0c0a111c2194605875203cc37285ed0b7a42dc1b8836d08ea2ffc231c01b12590ea60fa83a929fe07d41d4883901e61b942f480af274611ec2c181f710e616040f786050b2243542e582bf20aa100c1ad832b04722e942e891b928b632dc4b684631be203343a88fc088c7118c2d38805101a1cd43c18615022200bc1758a3b1d5a32f477d496d9c42118c2d3880d0f06384c3fe8d84880730cc49843a995720ea49c78a6687532ae495980f30ba2516c28e8403271e) (ReplayFast.packedGroup 6 0x7b4910918100f201dc06a92230a46102483181311a4f53e47784aa981ae07b491091810aba01e403b80d52446148c204915d010e418ca5c813102760cac157869719aa333c3b383631de207dca138a439dee212e8988ef48ecf31bc7738b5f1a4d10260d180ef0c961024109464b834603bc1268d77005913967808ef286173bdc7088ee91dd6176c874413183e63d4c0fb87550262298c2b980d50616069c43990d51072096c03181ed1d6a28148c08517062a2fe48a2874d0e760732098cf5304de04c44f084ab85524352098cf5304de01e403b80d501ae096c93d883903ee1d5486a88730616290c0988aa909ca1b7415a91630eea1db43b58767005a0a0442691e70c721ad43258ab1230219bc3fa85b5152647ec828835d06e616a425590e48ecf07dc3aa807900ee035406b830b1486458c3ba876b0eda3d4c137825b24f620e486a887302622aa436e87671eea2ac23b3c76509ca0ad441c866f210e07ec3b384d106e6408c5d24767907249ec12d818304aa025431c80bf0fea16d45fc41318c9a418c093884d03f6060c425812902622ac43b389e09ea701e403b80d501ae290c43990d503ee1d5441c927b04b627b47a989f70c9a418c093884d03f6060c4258129026227e44e287678cde458c3b382829ea707b44ff863d09ca07dc3aa86d513da035418581a710e6435441c825b1d6a27948c08517062a27cc7a99145055e1d2c4e2876d22c5290e7b28a4313d53d964508a43852e4352185d0d5052e3d9418588a194a209bc521430b9eca096c41c8ec9274607dc3aa813b056a0c2c36a857304de32944508a5b0cd618f47be8ba5187a185c9384f7d84de16d42db8bf9170a2812185cec9157e0c2c5314f759abe53fa185c1f70eaa01e412d883921aa172c03b8873005a0354a7f8ba50616458c15489e086174e8c55487750ed60c2c6af8ab09ecb27fc4f681f70eaa1b5412d88391d924e8c4fb84e50c7a3d4e50090d503ee1d540f6829713ca27ac2db921f0eda458c15489c49d930aac86a4a9183ee2a42362c8e70d893ad61038e24976f0d445db42458d6a09141064e3f8bea4be2120c3cd048137a636c826f26f911ae1e78de884831b5c235806b205a09025abcb5708991e6e07581a51aae05543cd4e0789a2403c12b4d3f884e34fa478c21f11e1366e2a083571885345e09d835f23450d261a48b7e8667012c199806e98930d146244cd783d6026a45ace3f116931b62f48d36985f0334856914900dd046609d811895f303346cd42e985d22be22bdc5330af646448334a35a7464e0451a456b8ad60b2260fc083015d2db6a7c84791de129b617c82fb0a2e2db2221c443209923fe7038182916f48fc8d692c490ab059c064814c8d8b3bcc75a8f428caf307c32b86551e95112e117815c866b176c1a184ba85330a6419a439183ee020a19ac47506261eac66b83ba85330c4c131c6b70d8211d49cf42159d920dc209dc13b06be3f2209dc1f70b1a0cac19a8299244e03140f9809b02763e9c7198f7f0a7600e462487850e2e15f47b2413b84c616940fb813b0b0e23cc06a85fd01ae163403c86ab0532098c2a892490a0a0e443578bff21f104ee0f9809b03ee163403c85fd066a0a641318ef10d8a04ec35186ae8277098c14c81f70d5607cc04d83351de217f42c6807900ee035c29f86c501aa112c24785050c861adc65183910d6609d4479802302761abc08884db23e2085409e8c2887230e442448c6c8d8b1ad432185a4889707cc04d83350532098c913844a891f1694778444b8fbe1a1406285a51f4e38cc7bf853b007229b47b2433584c607cca7f42c7937e29ea14cc1f70531098e0fb826305330d9c2c64263a44e0e7c362848f053201dc19a8079234e112c45b92270ac6018c0fb826311e61aac1cc802310aa22fc47f84d70a3a429c32182e1174a1b2c7788c3d18be0b1c0e8c7710e76074247fd18d0d3e53e443cc2e110f122fe166809a90f32e9477843358a5200941cc429983ee30ba131c6c5091e07dc47986ab0732008c1ff86c5091e07dc3558399004617f447991f121ce469c22588ff116e489c668844d0d6a1b0443c853f05c2135c0f9809b04c60a6414e8d170669123e8d3848f1ea60e14244844f117e11327a9d227073d123e913839f03e6123a45fc1f70b1a23cc2fe88be891f469c26281f718023d4c06b809b11fe03548d38491030612241c2848f098a12fc22588b70d8a489c0fb8ef105c230a413181a5050201e47938ad529593d4e8d384bf29f130a611b8906917f01e4821448fa34e489c247839e889707cc45b88ff244e035c06a809b0552112c0f69182889722fc0fb82af05360e8c0a9912b1ea643541098c2908963dd2614c213185234447bac2e106693d4e0fb88f29a4f028c70848ff8d7223fa480d09d29f2348a45bcd2720161ae445b88ff9a46427493048b7807a0d9ca7d9008866b0cd456a8ef11dd238447558eef11fe22da19acf7f1eea3d4c7bc8f7d066a2402805c0d701aa306c693803d20130aa40884c2fa6ea30bc1cc4d27a44e035c06a90091a4e056c1d1500985760afc9129005a19e342a800c8ab07451b1606a81f707764d0c7e48fe70d8a14fc2a74fef90e600b2362d1fb230603541dd86c100f221dc06b80770d8a1adc1b386430d8e07dc2fe86a3005a306c11b94f904be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c69a87578b3212ea197c7b92556341c66f8d0f042e08d41178d391a1617dc19791c906650cbe01e81191a2e348c6898655065d0cce3dc8d0f19be2ea46638d030666023429e88fd1a350cce01c8cff057a0afc6638d031a720124046857d1ad24a24386870f1a16341c382875706920ccc68f8d231a2617fc91a47b99a1e2d845ad87b9254e17446878d1b1a0634d42cc84bb06560cb48ab85531a252d6e6878b6116b604ec95385d119da340c69a8d39176f16642138cf096b72c145ad4ba997c2346a5adccff034e02bc94c4b05857e0aec13d47b98276424a34cd26b0f711a4e34986990ad91d662aa8b048813068c29785c31c4a48321a1cee71dda38445d483430a6e00e40628ef708122d6c3ac83a509e21c7a5d4c13b1de92e8636e93fc97334e0492a4b7180a64b44001910296b319fc1b08fb296933a340a48e4095c72c9c8554aa5829237ea038c04900e21944552407186a601c2552ce4915492b860fa827c9587299c035893c954b07146a348cd8902136a37cc03b084e1be203bc0e100ed21b654e8a8914b233ec54d440d919a21b4212840d200501ee001807a8df31be466049bb95862b8c570432f88360cbc552495d885e4a02036c0cd00621c2c38b806d001241c2257c60512ba12bc4dd430f874e165c1874b3fa70245f41b6475d9cbe00cc6d441698e961d740b4481b8b6e078211fc08d0a7623f416a8599028e0514018906509761ff411f86cf0ef6031c823934d0b6e179440d816b01ba011c2704ae7a39e1e1c00980151741132626491ae95b703dc121860b25ad00960128ae685bf149c16f475785b61d5a1a4c0350691191e323942e803f007c56d4b1f8006369a48ec003123925be371896e848b1b04122491f80ae247a35fc4f11751192635f86488613000c854430786120c1a46cc4f111b119c60d2867087df404c1f74b1b857e38a2584d3ef1c752b265649054897714ec25d4ae78036357a16fc52d05bd2b6e0088e768937154c24d4ab995723bca123ca91048d278e2659228937f076c1c18fc692df19d4a214189830e062449c433f9bda0cfa462c8c512de4434892496fa14a3c3a19bc3371f1a0ce46e24337866e0d446de493b9e6624ec735840d1e7124ee20584251cc1232646494a903ee2dc2464c1f707964bda38fc0031fbd01f601f836300f91726069871f119114064fb89f513f228044e2821d13d90ed6538893b07a229ca18ec9e30b921ce40b883b5063a154c2af88671b9a414428091e9137e117a280c50104b6172439c817110ce373482889bf25d225bc4f789ff13f646940fa89ec92df27bc49883cd13f514064f185c90e7205c40be83b5063a154c2af88671b9a414429285210a2e53045e5896f137e117c7cc8ff1107227bc4ff81f50a0125bea60896f15b627bc1a7834d1b892b6ea60896f1b823e945db8e3292df20e40fa90a712de27ea554cf2b0a6e3bfa4f1c5c910ce373404146918dca1a424dfc50b214e07e24b7c96f169123364368d94913f07d404d459d8b3a1aaa0ffc1ff001d213e10b827c80eb137426b839b20fe233409f80748f7b03349b0479b82e616a484147679cf600dc71b405993c62e1402c8fb883e307c47e244a989522c223abc1a12505166e7cf859b1ed5192e09182508b2b38c42058e3884eb09d45cc82af15b509d615582a9053e2b9a0d5c03923a904f619c8e72826341a40479240821f455477340ef81d2043a045c2290f35000e7f3800281130e6c79d4079827a0ffa001c1311dee000c670836304ea04c409d832b1dda03147748ebf1d563bd42ed853315a63bc42a58805101a201c37787af0de641ec96c83da800704c40018e1080ef17dc0d081ab0e661d5c9854003826203bc13a80d701aa01dc03c813b06560314325889f03ee03140018087011e022c044808d1a863d8c7b48f511a823b147af8f6b0a6e152c17587bd0bb60cd4427877d0eb22d6c2c885950b26033c379818b074a44b4016857903061e8436b811b03e22eec86e464b98de38448ec8ee681df04c40778eec8813176c77b42c79dea3afc77b927d1dd103be062813b026201e40d2807701aa035c68580ef005a021c77b82c704520452185c0eb04524b4c8f942c79dea3844084809f1d7e1c5c4078ad284eb04c406b80d500ee01e409d80c50656488c0f69221270209d43258ef506163bb213ac2750552035c06a922300f20b1c57d8236858f09d415581ed227e460213ac0d703da46042ae85230a424e0491080772972488c0d180d500f2102471d8d4d04ea18bc34a869b18ed09d606b81ed2442460428b852100f201dc06a92230a46102485f811f270252e40d1855d1c763534831813115521d9c13a8363137e0e8c68a82c684eb07cc06b80d50c8609d43598cd5185126fe06b81ed2442460403c807701aa488c29184090a2e148485f811f20c604c409d81f706c644dc4df8eed167e28ac58d8ef48ecf2aa406b81ed244246042ae807900ee035491185230812068c71d94b927020eec0f98131027607dc375856d0ece12945ac839b06d2115c89b8eed167e28ac77a8b970ae62c7a59fcc6f191a3bdc77a8b3f16c2166419a476781ae07b491091810aba01e403b80d52446148c204915d010e52e49c083bb026204ec0fb832b1aee0d8c1d18c6f0ece3b9c66a81431232028c7174d7781ae) (ReplayFast.packedGroup 6 0x42545d042c7a3fa324213ac95515fa0f1c58040f38dc21ae203fc6e3099603cc03f80f90dc6455c34a8b0480ff0aac03f411396923f9203fc0f300fe198c26586e30a06142483e816f0c662ea4089919908f60e84008845518424cca089c4cb01e61b8c03f85030a1205bc0b684cf0cc6044c8c693bd03120b1c14e84f10d0a11d483e827d0c66180422b860f04aa433c1bb8a2b171a4b045c88275171e2e4c98d872917290dde19586330c022ea4042922b1dee139c77a85db0a1a20343d783d3074a2b346fc85db13f90b1e079807f10e6133c26593bd0dc618d41bb850305564dfc29783552456021430090d5081253044f382c709cd0dde07986e30996466400983a10a1205b403f88730c6a465c315866306ed03ce15580f284f32d9c2068e9b1cd503ce26586e30932140c23a80f317821a82079c4cf01e6132c13c44998996133c079808500fe40fc00a896f12761b8c7538b6884f3021449d40f986c2140a079c2ab09964ef437186a101f2182424c80f304f2409c5104499899e021207cc0f909961b8c03f88730a2615549de90fd0a1205bc80e40f989961b8c03f918d10e6144c98990fd0d424ef4a8580f90a060d54283856081f329ac03f918d10e6132c9de86e3065603e481f80150d424c4c28986730cee2f8424c950b237605bc9078507836607e224cc555216a2f140b7847b0a0d0c96105867a863f365c5528d8c85ff04ac14142bf86560afc4d140f980fe21cc26586e30d42144c30480f9244e154c510850322763b62107c5391df103e651084cb0dc61a84304832b00fe133c04282ff104901fe26593bd0dc6146c2a0854305e21a8433b8b3701f2542c155807f041e0c7c192809b104a2882192c2ab219e2f7c77a431f8a8601fc59b853109960aac9de8eaf0d0a433c6fb831f1c0604245af88b6863f3d9c7b684251cd901fe155807f277a09f2160c149138901fe26585430556150407c8b3721fa0bdc178918d058201fc72242c18dc6132c350950b0cee43f426793bd231a46ec86a816f04aa423449d8bdf1f3a371471b835105823edc7d440f985562cdc26586e30a861a8433b931321fa232c17b82f10a2e463443984cf277a140c28483a1031205b40b78171063e03e448481fb211a24ec5e18c1111c22ef218fcb7d198d03e619283bb178e0c7c07c8d1c864b126400d8023064a2da422a4cc7927629aa5b3c40d1b2a39ac2058e98966f133c155808481a32d745b38b3701a225a2660ccc11dd932de65b8e10821f043c7834cc19d4a3ac265dcf4903863ae265bce1f0386382a656ce6700763c1a57dd3bd0c6100860108afa8b3b00842ce4cab8042353a221c02108852d5e0108b56993f00847ee4acd80422b321dbc021076d2d360108b4c976700845d94c9580423512647c021240d26f601089bc89df00842774b1780422c5a646c02119992ebe0108bae9137008444d45cf8042173a5e3c021178d301e0108c0682a300840a84c2d804230b2564c02115910ea601083a882c700840b14b7d80422df2645c021196d31de0108c7698d7008482a42138042084a633c0211959054e01081528d2f008434b4c6580423f52617c0211fc51a76010869c985300846a8405d80420172312c0210c49306e0108c9e96d300845b44c1580423452493c021124d30260108d1097cf00846864be1804234225ddc02119f92ea60108cea96b700846744b3d8042479a598c02119752c160108caa960700846474ae78042322a078c02101e12b560108c64907f008441f4a4d8042306a364c0210d91060e010818293630794a4a49ad804238224c1c3d128d10cde19b8e8a91ff008447f4487935a260c24349ad890e0f34995451da5661472210c423084125f601093f519f925ce0108fa30046293247ec55d1e3905660ac8b3d16611cfe39f89ac90c7050c042874510c618c47354745828629ec3a28a1c84130054104915c88cb11945334859936232541e88c908f3749e46e546c78836107473546c38b8247ec5f346b9804247ba210c4211cd516262a0855306ae162224dc5410f0d0afe15f8c67079e302215fc3c9057d0e3e2e0849b195d0b065818aea857f0f0c60a42bd8006518a15dc65718d63bc20c0d1b106d905fe2c981de82f306644e281738202279a010c6b90d8e05cc94e88fd00420bfc28b81810d8e0afc8e3839b0e724d6491b8b050d861ae401f817902fe0af415d82c10f36132c23d84551be60ac2160c8fd05810afe47e82bf0583309c90942bf8d720e3a0bccb05057e0aec154900481330264376417382f2424c0bc81731a3505e6913802082e7060436382c10e7200842a088fd19fe05cc0bc8c43249e337c5d48cc71a0633b480b839b00924a4c0ae8d2910b235b2160c0210a8223f467f82bf0582489c81f8cdf1752331c0088049103e344c19c897312fa06a46178d029203352c54948fd80421b1c35c88fd06ae0d6494e48fd8d8e008435c8ad511fa0d8494e48fd91fa240256ac02106ca3dbc00192a691fb1ae401081730b520d8436385ed06c64a620c4c1891eb91ee61cd8ae68c7f18fc32e402180420aec3dc809b198d1ee693d8d0a865f14dc8e840219a1e0cbc9438d2f19fe07141a5804900410cce0708102865f0afc19787b906663abc8e447b99a1e1ee466f803905820aec09d803d023207e468b8ad50ba2)) (q (ReplayFast.packedGroup 6 0x17b42df874505f62d0c008908f29811d160fa848e80430104010448f804e2952131cc5b18ba150424786e5214e16a488994ff24ce05bc4e98ef11cae493c24d86af0e8a00548f8826317ce4eec155862c98bb1d2462d848f0dca429c2d494ff02de3bc422986ae98b727c42c281f70f2a55aca60448f891e07d4a7f467b8e9221cc260807b0d460144029927704ae19ec7784c598e8a395a302c605019a390a61cc1d723011076778841d1cad30be0eb917c9767087c7344b15859645842504b0f897212c461c46958d2a1a6c6178bb30ad922c658a88b1161d30d628b852103662caa612c21b1c1d307e35d902f04aa08a41d44be58b0248125e1cbe51de1206e2f4881a96672ccc77f4a8da67a12f46ba4739951a368c0188e12817702ec0168bc30e71306604282af137104260848e109827328c38f46018a8618042974c119c2600dc72c4c0b8a920cba601c5c30b7e17047c39414865b36240578dbb0ba21e546df8dbd065a36e401c87571b8d2f868be94bb0bd92f1e0c683b2978702540c14bc188be11f4778497d92fa0ffa3fac7f50fc92ef600a8b6887671b4c1d9868e8bff4e04a6f83ba83030dbc1b68181206e18c42ff807f1ec12c268078b0896ff00fc03d489b80a601ea13bc1f504ed0fee1bf83fa8ec7226c03d400b8ea61cd411d81c32616002c0d743498692443a038c35300e11c2601886ed0e1a491a003c1c10caa08ec13887610ec61d4c384800716fd2e2621e835b2466007495990e086931e1438583488d271a4c89f407b80f60202582c84711224e8a57ccaf9156a0f344a44af9879e0f2c4a34ac3810a395c4d0c90114d51b3623f8c271de1199e042931b1cad0d36778947f20c20d347c1463b8c624f1c7354351806214cc1a88af88c2318ec33386110d9a1fd49a9499f9246004424d48979816225a4c8c87b16f925be4a08a9d14b2436c54442218a82088239fd4db1dd9053e0a7815503051b6601d93668aa72b0c4f844dfa17a2c12250c6d90da632c21cac5f701c2137a07ec1f70b11026601b80fd01310cfe075822723ed0afe4cf8c3b0c2e30d41e38c5884bb20dc92883050656097417d855305f20cfc00a85190a360ffc15f83952aa611fa1cad32d12de0e5465f8617133e0f3c62d4395933e0f3c62e42bf802a0ffc009832b0e7e0e544b784a1057e264430b89a0894300541ff950b18a2504c25084ff0dc51286250919a94db370c6c4814913a5262663d9145171125661218d5885131b241448be08c0b378c1d38de0864f1cbc3ee43058c0a0c9c79b8355060918161aa843d14d90c9e1aa8605060a0be428b82fb00220c9c21e8f248c0b0d5417c82fb060a494441b851700220c9c21e86051c3236ac79a80cd0bb6300c0fb89888c0b0d5417d801105f2145c193843d106e49441828dab06a23cd2257c605095e12e44ac4027804e2a124d0cdd3134117260c785c889c7138c8334afd8be22bf23cbcb0311e51e2e70a83a70f2e1e2a5cac93b0c5d2ab62338fd8951b00e401a8d84943b36846f78d8e92032e544e8483b878e240237fcca514011aa60fb85830a82307a32dcfe91fea104c7484465855207d486a42ff896629ea08dc45724ee53ac23240278db207dc49e818d05861b94a7f92bb0ee220bc01389d3099e06548898a87278229ec22b93d514f9009e0f78a07004e07dc0f78a07127a063416194ff25761db43a58771105e1cec36c8a1d1076291409582c30ac607dc49e818d29fe4aec3b687650ee21cec4f882b301561bfc08d81cb035228cc32d86390d5209640fd82fe8cb7158c0fb893d031a4aec3b8882f0db20b0c5de865b08ae55542528a8d083e29ea50eca07034e4e04361914514f120ee2b194ff13e220ec51981a9039520ee2b194ff1076327431c864d0d5e2ef241dc12714fa2ab453d402783ee24f4055818d058653fc95d876d0e961dd44f882b30dca17b43a490b70b5e29e441d9537034e28cc80e811b024e05ac53e812b14f6009c522829714392ef62b194ff0cc12ebe58a911f16392e860e18eba972b040450d4071838a01c25c9c0bd00be0f4a44dc04f00a2226a5c8c04b1ad92e3e732821f1e8d2e360628677013d05ce4e2817313e922e6166822511712e0e2a294c096cf398c2138f40811302247814b4990e6347259ccf8b0cc1282e2938a0a82f72b246358b691aca10fc0bd43f1841a32545f0401990f6127c1f8801881e703cc318453d8a7a535a59bc601045618ca580c22b0c0246c22b6c56d211d249e22b8b82913b093c2ae81bd003a249a297c8730a5d04ce0098132847f227411f4afd913a437257ac89d1cfd2bbe44e9270959b22749f54aa5913a487a4d1c89d23bd1fde44e87f682d722740b546ff913a1bfa397c89d0e5d1ac644e86b08ff322743fc47f5913a1fd249dc69b0d2a1b220f3c1e718ed23fe7cd8fab0bb63ea2470cbb304f520964128c2515de12e4609482595ea318460c481b8a7e2ea40ed47af86aa4662394c4c3026a06540ae46e3891a23fa35ccbbb175e43bc21f848b0d911a8615181f88cf73264542444985521122315c1f30c5519de0468b388ce70b5c9ad462b8552453a304d36b1e151586a8590788aa7377c1828dda8a0f06346f442b7856e50041d544e786b60d843618367015d12660f68a08881b000c46d43d3805a0fcc6ba43779036) (q (ReplayFast.packedGroup 6 0x96490786b51f9a190c0c994f923d2528c001836f03da069446882bd241e3f340b881f3121a0dc4178879b09a9069615e800303e62434194827d06e20bcc178836f034a081426a831710ad14a67df8f2689ab000c0f982bd06e20bcc194827d09aa190c0cb86b51fae355a26ac32926060af400181f3121a0ca41b881ed104e0bcc178825b06de07dc26a88d104b23e44a7c801d166247a408890e116f609e4180900e89ab07cc8088328871b168c1b7432980060dc41b781f70b465304194838d28c6094412b89ff034a1ad474386430a860bc45a88df0871b000c1b785a3065253040f685fb03e6000c1b8946329c6094412b92fd034a3a1c77882f129fd0ca600181ed0bf60dbc2d181f306e2148428c85270a520e3442a8011002a0104179832928c64384a7193110f7e094449383891de2135486a8ba5045609e21c6c52107192156294800306de168ca6081ed0bf607cc0fb887705021ad4128864325fa3bc486a90e50eaa0814016831713e60f14793483b8562537475f827f1889207635589288fc7403c5e4477983c64e02011c0231b0d1d36439858110f618aa36fcdf113fd1b4636f86d08483063c120400b8436002a3a2c5c116911cf635a889c8e3b04945f744438d76110a18ac51706290096009802485bf191416f467b96c23042292c5251869128636e84a08413008c10446758a86198a00fc01d003d18ae43989be87df12f44de43e584de0f92019c03312410cd629b8334875b0eb455942c385860fba28dccbb1ded110e35a84428a27061c42a44e9865633da18ac5230629134e58b89ac899349bc41d8b2e891f435441c820304a1112617f82bf084e043a106c20d049e0a221f1c21b043e39521d7ccab09790c1e1be80be85ff3be45d08f4a857f395c73381c31ca1098e7358ee50432409a109c16f02fa084a12ec2cd042338446128e22839f01fca2d413793fa27fc2b889ee825f534456240d985461caa013c9d3161e314c6204019804e2a0409780d9190204dc52a8a8713a643dc00c8a83230e24f48ad891108ae0f2c533891d24ed03660e7813714aa009c5408019150646148ad893d1222064c05b80d8839f04bc543802705fe2a020e6cad500f503660138a8100322a0c1e580d90006299a09bc1f313e204bc54380271502006449e8a8303d6281c8d58a7a804f009c09b94ff004f009c4e9812f10c60a7c01389d3025e29ec4318a87150a185c25c8a5519f219ac14b8a44826b0f8c183402794f62eac0978135004e0ee4154827d1df104d62248027804e006454185b7057204d453386e914f627c40978a870d9e429c680915f150a115c53e8a7f0ae6185c31e866915dd04d600c8a83039a27c40f68a070b6e04d452a832b039e29e4a71809b238e53fc1a141cf8aea0f047e89031103a274c3bb862b20b5073609a8a5506560064541812f150e1b3c49e818d13e2154c0fc857509d229e4a3c87710e762e140d381cc826b07cc151893d13a6061c09a4137853e0ef209ac019150604bc54386cf03d627c4a948a06825f0aac15294ff04fa0abc08dc9d3010a3162013c1eb140d00660fa94ff14aa009c54086df003207dc49e90130eea1fb409793fb14f2170431a802715022954097811b223d04be01385a482370bfc5434027803207dc49e8a55031a2a144f894ff25761dd438e848f14ce22b41084019804e295454086df13e207dc49e8a8529fe23ec3ba87ed1a0a299c00c8a790b4a4fea00cca5513e207dc49e8a81150a23ec3b8882f29fe158c44185810b0604bc08d951b223e006430784a50a25046e54089f10ac6295493b811b2a6209ec51990df140e02ec0578063124904be54286e10032115c3d5927680332a0452a88831672447c31e84a51902237453e81350031009e52a802714aa53fc15f8a7f03ee24f40c68a8525761dd43b5871d0ee21cec4f885630dca220c53380830aa6551c13188ad039e281c53c81a70ef206a42e08a3304ba16a4aaa911302e212944e98cb307760dcc1cb8585025e1f8c009801b015e29143328c95026d09760fb893d14aa063454289f10ac6115c12e8de9015e18e431e8dff14f90afe0fb893d031a2a1495d87750e3a1dc4417873b13e2158c372802714ce154c45681cf14f2069c2e0933f13a60afc22b8de910d618e431e8a330d92420453e8bc50cea29140fd8cd3150d0afe1d78a8710ea29ea131c7750e3a1dc439d89f103ee24f45338553115a073c53c81a717090846aa98a78817727c4108922703ce1b9405d85ed22fe52546604211817608420f3c0bb13e2079c108cea1294215044cf41e793e2316c0fb9227007e20dc33d419183de151205dcc5b03ee0b941319251106e1d24a85874501761adc2df85c10b863a14a60856d241a00449f990370f0e146c0fb85af0b82170c39e81a704221d343e08c03241a30ec269950b08ae11e47da920307ba064415f8429094a45e478041918b861adca85856d00b600743a481f7262613249d9848d0336079a05dc74504c6494441b845703ee17b431a86cb0dce0644a7f80bb1d0a134c5e882bf298215ac96081a703de1db435689950e7902ee13192510bda1b9ca7f863518b61d1423f8749106e21cc4d28caf218e0fa40bb817102fa1ee405d8e5702ba27c47808ab914d902ee02080ed01751d16131883724a207dc12e86e518a2) (ReplayFast.packedGroup 6 0x3bb47588edb067a001a008c541208a44ec89b8563008203cc02281ef03d62e144fe854f0022354c07590d507c627b458c8cfb16390116079913b244e44dc2b18041008a07dc0f9808b05c627f41f188b11639011643f9137010a03cc350829b0ba217ac2f4846507523e7c7cb8fa11f360f8c405401181de2a142818fe10f320c2c3598906801f3bfc008800e8067181c5814011a08a0042012c14f0109004600888ad1d410046020801110fe03b48044011a44e44ec14480f3004a075c0f785891dda00440ad8856804b489c89d94a10aaa247c144917d2702016c0a78eed002301047938f251e1e0cf432a840507d651bc76d400f9dfe004401f889b001d0006218840721a61f2c3ea86ef0e4e0004188400f9dfe003c008922719ae3302008c00f1dfe00440f78ea1179a5282008c00f1dfe41040088e5f0eba089476d80e10342385c7968da903ae161478782d700962ce476340119b521d740eb949b1e560094763819f1e5a397c70b8011269a02343a387bb0e2a00cc79282db01c61bec02280650096027478781430202357484c8edb25e61a5446692c68067085c6a4867525e50096a4d8ec7033e3cac6d48f2d1cbe1d740eb8e17269a02343a387250022009479280770066038456d8eda80671c5439280330df501dea4d82d705b23c3c78d90990f723b6c6ae83328067385c03281030afe35743dc8f1a804b1c946d482db01c61bec02580011e1e101c1828f268023385c9a69047100a1d1c38a808d033e14cc68c9067013e48fc2b480cb00ca031c0a281491aba0e6c78d82d90fde440437d866d01ba038c1938484801f3bfc0079227169222fc660400f9dfe009472f875d1b523b1c0078ea105123bb4079854122fa437c10f8f2d00220074122853901f2413c2a28f270caa00cc4418f24801f4e04787804b05ae067c0d380771e5a385c76d808d01c21bdc378800f0dea2ce439187890e220bf479580f304424bcc79788531e4d0bf6407879d0b320b5c0cf8ec30a6615248a2810b0e661d3c92e925b0bf21daca3092c485133a840798f2e848b4e040d380cf1d421d6411b854122fa437c360900f0022007469b83731406042c50f40f9849e150488385e90bd60a2203bc2cd044a406a012ceff004a005407c8e5f29423cb4a4d854101e61d747638f2f1c2e3ac42cc808d0a7216145a58f0f0bd217ac16b854d00ee3b6c11283f081f33bfc01280152942526c2a080f3042e4bcc122864916062d2a012ceff2942526c2a08b4b293617aca5082cd0a82033c014827d052e089445c82ab004a162c1b08f2705fa403c3c3839b01f253e217ec5410b160d84166827d117240740b7850b29f100962a085510b02483c26f8bc905fa05f40124b4b859a4ba42c3946304f6154480e4b49807e226a5a2c03d00f52d0e8e58771105e339259cc08d23a64d3259ac755163f43941e5923a962f140c28286b5280d2c3e3638e59083e3c2a586cc57207d1a3e8b6868e86430d541904ad195a2384256acde71de12b3e01e84bd00f52b2e64d89d31f86107c7404ac9a99a3be2562cc0904f126fe04289be95733b7410d8f409567329c4a54ab1951611745494a878036004c03d4a858a06141435a943090ef08d443b4a8399a21aba2e4c5b701560f442e4483b9076384240dc5e90a9d18ce0f788ec8a7f149c1bf8f048a5b14fc7e5891b0c66470c296881a95033f1423c493b82ee05c4671849e8bcb16d42f24813815a16d440991768db31b6472c40f38a7e03cc49d491192222f4a079c5e90bd6322c15580f2932f23a46ce45e58daa179249dc9970a9e154449d8c0094ff0e8c00c4a7d80360a3253dc32b072129e686a8bc094db08bc13e4a67a2ce006252acd3b236e419a522c4c70c8128ce0428c7d1cad281e23a82e28c830c4c1be8640920307e48be94bb0c6910f64808ba31cd50c8621e83208343068476d49d38d8e326a038cf271b52397c7978f2b00e23ac24e7c32b08f6116c6ee49bf910a05e473549bd98ce2ee24d6c8b904f92696564849525fd12de25b83cb16dd18ee342863a903717ac40d499f810a360c72b49958712136a4c5c29b14691ac62ea86870d61258e53589f500d625024afcb4512c60f245a545ff836e015c2ff493d90e62f92494c39f0031249e2458b02924b075c2fd4921939e2b3c4e2464f9bd6403c327491196ba09bc63448dd89aa2ac2456cb711981227625f850291074a5c60b4877807a01ec655811680f3060c0788078906f363c2138db4888f07b492882f905f620dc28b8011211e111a43aca6929c63eea191c2f305be5142190c3210646148caaf486b84c6389a431c0eb23ed1e6e3cd924890af3cb470b8ec71e523cbc9a6903925490f8e9b88eec84c7409c1f1826290ab319c2b647f7961a2822314c26f0ae6177416486ad0c5113568bd939922dd10e60fb89fd094a1b6c1e583c5087213544f781f30fee115c48e89f28fef277427b87f10eee0aac60e90d50592199a3dfd11b1669135697e81f312bd10e625284d7087227bc4f9837d121d10e636d81f313ba4bf427b87e90fe21f1c3bb84d506fa10e226acb6313162b2a21cc1f3060e37d40ec8303163e1b0435e882728c6128c1fe825922c210e2194c35505e230140ed43178c623b9215ec82f0fed081641c827b1de10696001836f057a07cc0f681a511a2)))) (q (q (ReplayFast.packedGroup 6 0x17fa173c12b02d50b061738bbe8513109c2078e8e84e317ac58185831321054e34b815309ad07160e28dd71b22107c6e841cd86e60e7a0e2c6c712c102e60d38615048a0a2445f81cd038a09c419582c106160bf405c8e5e86173f3c5a942fd917e26dc18590b10ef61bbc5c482fc861739a42138f4c85fb0bf41858427296e396a185cf1925ca3c8a17ec42106163d1c17e8f188617109ca9f8e5b05fb12242a69239085e0fe445486030f2d0b06138832b048a22fc0e681c5009219fc30a819d1e0e3c2c5d68f091712033c77d8eff0a9a0b0447982fd085e48e43c887171c2642b476042c19df6153477f8f09065606740d385e90bd62eec5f282c1087e0bf61fe92811dae3bf42fb830e8583167490e4271848a22fc0e681c50cfe18540ce82711e0e3c2c5d68f091712163477d843305ae153423d842f087e48e4581878f091646bc76b85f70e6216647604271848a22fc0e68615034e10844db827116a63d347a38b890c123c649598f2f216215343bd86ef25ca48e44ae8f2284e3091445f89b7039a0714024867f0c2a0674213953f1cce39a45c4858d1cb609c495984331cbe153407b90b11caa1dec2fb86ef061e48e44ae8e5c851344d472b427188420a241388f46851354fc138c5e90bd631ac5b4843f124d09165878b671e05073641b8da2821b112430a858d11e60734122810d08922f0c1b391b2848b18540e6810d2266395a0e6d3a307fa1e84870410d84be08dc14b898680e700fc0e6404b83ee012c2c6810d1dfe01cc795834b15520912086cf2b1e5a385c02582e5001e27bc299810d00e6018c0fb82e5001e27f4003875d018a159c1a988c51e4e168c1828d6b1d620e6c0248f1b05b2415c2cb808f0afe0e94386832120961fcc3768f2507ce5542086c2e5000e01cc0318fed001e04347238e9505823fda086c2e50096003c0fb813680e736a4796813b1e5600640398eff021a0e6c02580071b6e03142998e171e3628dc0f98b3b1dda009c91d410d9e52012c03980071dfe00fc0628e171cbe07cc59d8eed21aa085c08691991e5d01ce6d4813b05ca012c0628073167633045548b710b46397c44c8271186d01ce6d480730276012c59d82e5166608b402a8081007a03147978e5f20ba09c63c287171af508b617288991e5e3cac7768f0f0ca6302a039cda905ca006480080d701aa0b941d1839f1cbe327c0628e171e5a3b1c792808d0822311a025c271000608b43ae80c51c2e36a472f80730e061c1c388857f0b5a3c6c794839b0f723c9416d80e305123c3c02584e11d8d0a2672f82e5001e0c147568f2680e7000c6d482e5001e0cac0628072845b08b4138c0251dfe0cac122c0c51c2e490c763422d85ca001a0dfc2e51ffe14ec29b80f31ff506869d182251789060630b89c082b7056caa68197104e518c4d684ee82b7026ca71414f8a4615548b94115810a395ca058a9a82231ed43fe8d88821718e455240f98e723b9c3c68ad081df27f42548e9681cb44847a6409da9f22e0c469407f8dc60ffa013c5710aea27fa012c67f01e631ba00bc35b08ea1a42008c73723e9001e77f800f000e00445fa8025002e238c36f40259886145c00b8041123e009ca3784bd0049009e020815505523052012c7210379005e1178085188647dc28b891f15cd004677f800f000e039400b8b7100220dbc2af822f123e4dbc012401181ca0044117808525c22dc479781431b52385c0188b591e5a3ca434588b71d8d005e77f8007001e005c072807f01de08a410b835506c60cac0d3804105520a5c155942b004e0dcc04e8f291e5e3c944438f0f1e5636a442b8f2d0816012c085868b0fb5009e020811101ce321425e942b06aa068c013811505e22c240a784d709fe278c07c8a4c829f12fc692852103e211e208ac1a30f0e137426d851709fe2cf45ba80f983c606fa013c3a11e52127401340ef81ca01fc1aa804110c621fc04291f7181e49fc89b815501ce2b9c07784791062133c28486b522ba433c4428fa081df480c22a86b50d76078c7aa407f846a150c83e913906aa0d8c0208c4d00fe22d200bceff001e001c00b8f2680bf014c02f836e81cb005c89d8f26802f115c0208017046a22ac31891b1245a1e6469894f8802f005c4ff84571be2150488381ef0a8a317a045c541222101de114904880b715042c54017808208bc22b81a325be045400b8ae70ef2115c01192fc802f056c7f0400b829e12f2003c00f1dfe002c758801708ae001c02d822f0dbd016e02d80171f0a152c0ce887f00ee19447928f2d05b610142fa808b1a8e1454400859710223c6c3108f29013b0e6c00c408b80b60cec1a98f0f19c236a203bc0171e5d016e0038f2a808b14cc7964017846a21fc2a1804108ae02144558c19002e303c7f08ae325f9002e77f800b1d6201145fa8f2e808b3c9c020836306aa3cbc6d48543046a198c1168f251db6039478782d70092067470b8709011a3b1a008c8bf059a08bc0208bf504f61ebc0c0400b9dfe003c005822f10fe183c003833f03424b844438f2b1d623c947968fb31e52152c16d868b11ee3b1a005ceff001608a4431400b9dfe003c0058edb1dda001c795821b0ca628aa005ceff001e001c10b8eed1e563ac476d8653001608ec3b08270800f44ec0088217045e08d41148f272276489c7978d9b1b52) (ReplayFast.packedGroup 6 0x3c403f40c7818e09a414481f3000627fc41c94630032463415a845713da28044f4861716850ad68c68ef105c6190ca8f8c5f097e1ad44f68a0113f227146e48450851327c40fb89fd051227fc36a86b522a212949d1863903e6000c8c681ed27ca12fca71946314020d0428089ff0c2e123c56689ea84d327d4063c1f70006530413486ab24b2538c83a80b1018d0a26001946304ad09a600194c103ee163419586430d6a07cc1718bcf04d2538c83a94630166407410a891310721abc1cd8090850f1bf455f42698c861ad400181f303da17ec41c823b298207dc2c694dd0a720cac06294631c223afc22992430b0a46ca11fc2b505cd08eea6080f3159236d20eac231166e241a0e8cab3128106be2a1925325722a02041c003010505ae11d804d035d004e01c801282a703cc3a44145a69206da09dc87310e104de13490ca826b07bc8ac413186fa3a8c0ec40998096000c0fb887480e73aac3de8ee680ab000c02581f70eaa43941e2946304b64f6449080551ab6425c5fc87bf1221015602581f729fe1d5487283c504b6168c0d28e0706aa49e41d18bf90871004e2cc8334800707dc09d800301323f9c03981311132015403d803d00260062098c0031fce01cc8a3923b0685035e02581f7166901ce00191471fce035c0258ce100e605d4098871f18261b041778b2d08fe20e47784131826a04dc1cd80d700e6000c670803f00f62a1c171850902621ad4651803f207e11ec28c9389092e0e6209bc13501ae01cc0018fe7007e01ec97a94fb150e451c04c804b03ee36641d0871f099a12fc5678141050e192c11b8263219e28cc72b89a10782287a09ac003238d026609b8003228e02647f381350b46447209ac1350006451c09b813b113248ea09bcfe7026a0d0a04cc1351fce012c001813b03ee026438f87df05c6190c0f686b529f604dc1a681450bf615140a984bf227e31cc9ef415396f2200c7ad4145826e3bc4001845a826f07cc001813b247620e42ad88988133000c0f69147026a3f9c09b85fb013104de0f68b990006451c09a8fe7026e497c0a287df227d05167f3804b000604ec0fb845f1782216c0478754826f000c8a380d702762264651923b0d6e16a45e04135800648da098c0d7007e01ec00194fb0d821adc28485a905f611ec25f8b0d271104be0978136821b023429d823f0145035606a82a900ce07dc0fa82af25c618c487590d503de3bc4a7c8e270bf61f8413140d587220aa403381f710e6115c1b1836706ba1d240fa82af03de43ac26080d50b820eec6578d3721aa05dc0b8803d0c4a129431883e918aa41fc2ff8263175e112480c40d583ee0e44260836703de2c9487582af03ea1d2401a835d06c60aa4033801910d20e8c1cf92e30a4e16f44dc838315fe054c86a8c5511de4d74131897881031b844654067872207d406a94ff03ea020403380d503ee46e487684c121d61b94496839f039e0e8c28c85270b7a2bfc31685ed10722e9486a823702323b7c81540d580ce07dc26080d526c60464aaa8ef1021a04c41c98489150504c606a81f70982019c08681191de21b9488993630ac643ac0fa8063113a26746688c5f187a07dc0e88cee821b020449440d58dca17b42de81f70982019c04080c7925a0062040c1f50dca21cc05d839105e20d8c1ac83650a1655542f6816f073616f44d88bcb10720cac04840678dca42dc273835f0a1605c48634013880a019c04180530102004c06a94b903da168c1dd908f182614844964067810607cc033847b2746026641c834280cf10142c681f300ce026459a86cc81330b8c25f91af05c22e941a1408f9bca2c7c7784067846e098c51f867b13ce1e4c08682bf05fe3bd49228ee0808f0a2464b404583de23b48884035808a174401a8e17081603cc7968f291b523cbc81a8cc3101a1c543c1853d008e052491f8ec6808f001c72f40358816011c72f800705ca01140798da9006a3cb42e88ec7198a23a42f485eb0866301c3a8404788163cb400c9015008a03cc25280671dfe0e6c7978539202a385c2e88d191b523c6c16c8597146e41a4098808f0196031c4028145208e412c3d983ed2aa23b1c0cf81d303aa19bc023872f02d61f743d28769090a46248438413026a48ba023c04701ba1bb2033c04501e617447638bb71e5d01167958f2d06a63c6c2cb8e17011e0b642058da908620d2c0038e5f006207bc02285d11d8e41a451b8131033e201403380cb028a0264823904b09c22824864837b06f2037407092730ed2421a1a9c563081610c4462834b1dfe36a41a98f27060a001c72f8e1700623cb402285d1073635742718ec688630d2c00781ef1e5a01142e8843d08621ffa1a5c40b1b523cb42e8834b198a3b1a21ed29f0ade3c3c9c08eb0881707dc957840b244e3bfc0798fff0ba2385c79687b50efe10c640490671d8d102e53d81ef0ba2385c20580390861102e2058431801e3b1c7958f2d0af6151c2a591811d61102ea5e82eb0efe202476390671e59101e9a68ec6880b012c04143f1807a1d8a1f5c63108790f9e3358bf687c712fc1d043b58b0a5302177c5cd05dd0ea6361858c867f48ec778433d9b26033451d433b801e27fa199cb6516ba0f1c4b4432795f20ed2190c9a713310c4656c8b8709aa2e2a187c95312fe264c26a898e86171ddc35842fda3f6)) (q (ReplayFast.packedGroup 6 0x6408a80c700aa000c112827b026213f414b9075016202cc4139463016a538c117819703ee12fc206811b1772356401685fd1f22000c1b6839b05e221cc3f14131800641d40599463016a538c0fb864311a21ad410a813104b1045608a80030132538c05a815b00aa000c7e4827d04f6089466588d1139d056e00190750166209c05a94e3022a012c04c83c1032e015427e92e12592006425f815b02c6064c34e824317723b6414b8a1e832701544d6847a82c7065c02a8af32a9a110c6ff415b9f920154001815b1131045608a801882632f344cd4115800641d4059882728c602d4a71819700aa07dc25f92e1153a045406381ad04f627f4067802d160e046c32191590d6a04c41228bcd203904c6001837106de06941cd88ae823713f423a8b4c822b12fc00180b529c6065c02a81f714e63f2413e827b044a0a5c66589cf117223444f18c8c818f09f402a4099818e026453b40d7a5be015204cc003013200640f6907500aa07cc13d827d05520a5c11280d70342234448f89e3022a07dc2c68f491e8a2f7c25c888c822b026402a8003003207cc13e827b052e08940f680d711a2068483a891f13c608c40fb858d0096176c47240d783ee1634025847b08b63efa063c099231a006204cc04b03ee0efc5388055183a015400182ab044a07b40f99311104e096c014809915d2294c02a825b14ee447c252813115d9026622b88d108bd023e0fb80550b1a000c45c847d189d01ce445886a805b0c24206802c80af012c0fb80c729b10156047800303e6015402b804b03ee02642d18589298201ca063c8c90095026604c808f000607cc02a832b00ae012c0fb83370a82147c53780b7a12e0efa04cc1f300aa0cac02b80d6811f07cc02a832b00ae035c0f980550096015c04780991aaa0d1419c85a31ef102660018da0811f012c0fb807393fa0f2c4fd405580aa000c03990d500ae012c0fb811b26222462039c05521aa02dc00181ed00aa031c0478057009607dc06280730132277415880850cce0454519942d04fe405c72b876d0fee05cc3a585b71076069c0ee816306c223647784163800603145688c451ded02660478055000601cc17882f303da209ca3180c700ae07dc0a181931662477414d80990b46423c8be869d0a42148c317836f217e4a8422b89af197212941048a9d1df22e5c30f8abc8133000c0628e1101421c3c38b8705101e026475f94c129ba08ec2cc83570a720a242d54099800603146d08dfd1d5501ce00181ed104e518c047807316622cfc04c4073811e0e8c252800300aa015c03985a306d603be22b8667223e045205bc055018e02dc04740738006015406380c5004a1ce441d8072816f080c00181ed104e015c87a808505e2405c86a82030562021405b8003018a395c0b980cf10760c543cd83250bfd01560fb80ef00ae012c48c8055011e000c0b1826906da168c04c4269811e058c1cf83a303da015402b809921be168c62a88ec82c7015c063800328c6023c178826906c207dc2a780551de2234c06781f70dd61aac0b194f88513000c11d94dd0d163bcc180809084d3015477b8ef50096000c0fb85db13fa2b4475f804b00062b4c4068f771b4108260258003041209a46e38faf1ed61e2c7c74269809603142ed8e371f1a1d9c6b042099f26176c7ca40ef80aa031c0478057000607dc05b82030412518c134891d06262e9c4878c2128ca31d487a88e724b223fc077426980ae11e4134409981323842134c0571a4d082604780c700aa015c10182091a4e023c06380550406082402b84788413000ca318057174e243c61084d909c9080e001931081f3275454a8cd3148d0156063808f29fe015c87280f90552080c02a80cf294d080e00181ed00ae012c1d18e0508710156154883905e20bcc02a40f980ae000c872804b03ee1d541e2883928c60aa407c82f1074610e487a8bf881f317f435591071795031e76482af011e031c155866700ae2db415781f71466015c08a820308ae247407c4203855e000c0f6808503ee28cc02b811528c63bc488f84a507460e841788355053a28d41018ba7184219d4989420380960f140fb8a1f04061a6c1db4203a1fa50dc13140f980960f14a7094ec818f0abc155811a811f48ec0f681f700ae29cc5e0847f03ee163402b804b00062e0c04740998006031401280731d7e490c8d94057840607b406381970006209c34c85a303e6538c04c80f9066e015c282869d08f6262c5614203813207dc0f680c7032e000c41386990b4607cca7180f9066e29cc02b8ccf20ea247c290851728c61a7485f82a9166e08a472b88ff04062b440a48aeb111a10947d84203969e2b1c25c8b4681f3012c0fb923b0eaa0f04078cbf913e5026602b80c7000641d448f85210a2e518c0cb81ed104e1a7485f80b129c6168c9d583fd12760e641d0801880af031c0019075123e065c0f688270d3a015c34c85a301322cfc1b780190aba068c0cb800305e6278c1048d568133031c0019075123e145c0f68197104e1a640f985a301e2435448d83370406026400180c505f22b0c3c9814301f1080e2668ac281e3031c0019075123e148428b9463032e07b4413869d217e157434c80b100ae07cc2d18203109a08a402180f10a8a116c4e7833e81e3278c22340738096000c6d080731c2101fe5e1896711de) (q (ReplayFast.packedGroup 6 0xc187427190e609c2193c003064d0c8600183208887000c23b433380060cca21fc00311ad10f6439853e887321cc327443180064ba220cc00312bd1036001899e8817000c480440380061322011c87300450c8e439832280f321cc03c432990e60ca21fdc87315190fbe001858e87db21cc73a43d590e60fea1e9c00312dd0f2e0018cd8878b21cc50540d1800603420bdc87302f50f064398b92877f000c35043b790e60f4a1c9c00319410b1e00182c684eb000c13a43918006258a1c6c00310b10dee00189728313000c0c443798006121a03ec00300f907c643981f086ef21cc5e4436b90e631b21b2c87316ad0d4e001856a869b000c592434b80063dea1a3c0030d7d0d160018c3a8687000c1f7434190e62ffa19fc8731a410ce64398b2a866f21cc932433590e635d2192c8731a6d0c7e0018896862b21cc59343118006253a185c00310650c26439896c8603000c25742ff8006233a17dc0030aa5074600181d085f3000c20142ef80061062174c8731add0b9e439903a85c721cc6f542d9800643aa162c873201d0ad643984d0853b21cc453428980063192140c0031e1909fe0018d8284d3000c677424990e621ea121c0032881082643986a2840721cc14040c38006030a0fcc00303f1066e001819a83ef000c4a041f3800625220f6c00312ed0786001897a83bb000c49941db800625aa0ecc003126d069643981da8347000c49f4197800625320c9c00312fd059e001899282c7000c4c7415b80062632098c00312a9046e0018968822b000c4d94113800626aa081c003130903f6001891681af000c4d440cf800624c2062c00312a102de0018946816b000c4a140b3800624d2058c0031295029e00189708133000c4e1408f800624ba02bc00312b5015600189528097000c49c402d8006255a012c9450007015460e82a9000607cc02b81f7004a17f40538541016a0e8a012c9f1000700b402a81f700ae49642c6835b06564c0c0f98c1d04f608e402a822f044a000c7098e231c1e24547004003842e023c0018055044a009439c804b00aa096c06290331d823b5c77d80e105ae2e42025c04b018a31248ec92430ef6003475e8c0d1da5023e0018025018a023c04c92431b3902660018da2811f000c6c2402d8006033c04781f30132015406b8225005a27741958057260602c4a3180c504f6029c298854106d607b42d188d1203a18e40598d9d24863612059c003016e375204cc057019e02642a080a780aa000ca3181f704fa09ec112881c813300b44ee808f00aa000c02b856304b607dc1b5809903da168c79f8c1d04f60684a3594270bc2118204cc00300aa015c981808f06d6029c04c8245005a277419580b128c602cc18981ed00aa091401280c5183a09ec80e82170c7202dc5f882e91ca102de02a825b009607dc7858f0308c21714a359427057220a4369830a816701542b1825b03ee21b204cc055013209f2053c08f0006168c1b54099845e0152047c099011e000c9c2408f80ae07dc53780cf005a012c07e8541016d015e02b80b1035a015202bc003005a015c047838d005a000c02a80d700ae029c04782cd04f609240d380b103ee0b3c117901713ba096c025845706aa3d840f680b3094a1ee426b8df50902122c2e78591020638840898115058a1db43a589890bb6387a08acdf5009607dc5eb8bdd17aa2fcc30b8e428227015412d804b223e2a42081c677171a1c3438b904b101e0dec790804b24c63c7a059c0b1005a07dc02a82cf00ae0b3413d8249014e023c1aa8f6108f207b4059801903ee19041d08383092a173a059c0550006035c166827b045e015c053802d011e0cac14b81ed08f210bc1aa8f6107ba115c0d380b103ee0b3c80b80c511ce2ee400e80b316d225f435285af074a0dcc081834700aa000c1179017005a0b344ee825b0096031470e8113058a447c3b683d50e961ec497681dc822729640168055059a27740588a5f00aa096c0fb88a309ee1f943a587d703c2059c2418be917da2fac2b98aac820702c4016805504b6281488f8310811f0154166827b08fe023a053c5a3014d023e04785a323e1023e04c800308be39f202bc0550006035c166827b044a02c4a31802d009607dc45c82590d82040c04c808f08be11f402b89fd14d2055c43381d9004e0e6c25b90068207000c02a80d7059a0894016810305ba0dba081c05501ae22e4166827b005a040c1aa81a513e2000c619410380aa000c06b82cd044a00b416e837081af410402a40b5805a012c21c89fa805b00b4058c05505563072053c00311320db404c402d83e600b204cc1f7013100b60cb8003016a02c48a886b528c60154014901d20ea307411280b3014e0b8c06b845704b607dc08a8a07005a2a7455389df14c22af4a0b8aba805b000c413869900aa30749c081a70346085c981832b003200b406d811b0006405c0628103101a1c540ad880d0e2a000c80b804b018a176c737857d1c3d040e02581310206176c7378f43254a3d2a081c70f0e0a1c4c3918003202e03147348103063e339c08941318006405c062813102b7388473480a10afa05247b841318006405c02580c51f66176c737857d258a39343458e4e8237015412d89d709320ddc52c4115800602d4a7181f71996045404cc09914e504567e480031189031e1e089f28163) (ReplayFast.packedGroup 6 0xf0c0584325a1ae4362188c3550c6e02ba187c01f01e30be487283c701e10bf687283cd05f10ba6366802f16d90b8e5d483e080f303dc30593db1fde14bc6388078855b185ca2c429d9dee00e48c5850f097500e601c8e10822f085c08b42099dce013e6d0829d009e3bb2028c6571de1013e1718ce11de200fc0418b4916fe2a1c16c8051009e082417490a703f247ec2e382ad0732227435b81e885d353e42f3843e8413489c10442e396920b8a104c0670e920822171c08306563384048420999c200fc543820929f10ab648c94151aa6429c0fc429d86c6020a138c149006e48fa129c66b0e31093698182e083230644057422791f24ea43568f8883cf01ac0f941c3839e006204ccc83013105ae0e1816a82f71acc0bd41df803e0e3a098c519026106f6360873c8367092431541858ce20ce20bdc6bd183d054e5ec8da08263149c1ea41258aee546a061c1ef01850486121840c82330b440aa819a81c72ae477840c9836607e205dc63705f901fe1ae91fa80fb021413f863a80f703cc45f8119244e3bfc4e98eed1fd6486c7978e5f1e4e23c403d865501b6038c85c8b131e4a17bc947407b86561012009c02f006a3b9c77b8e111dea004c75f406d806a007c01781f51de201cc0368363298101ce4218311125627ea036c02f03ea07bc00f80350ba202bc567807300da3b9a039c6d11f162ada036ce57069619ec036841108463bcc74e8eee80db2dac14082ef141232dc087851b019225944748b22806700bc06a8e88805f1604017836106ce02bc475835b0b061604423864d026100be2c181ef0a8a00bc01980af0b0a01b4039955527821ee40b782e308a501ce0f785fb003e00d403981f5080501ce0f78545006602bc03982f303cd01ce017803303de15140578ef10b0601b492985850b0201ec03981ef0bf617ac2f483c5046e1a0431591ae80f707bc2a2849b015d01b60f78545015e16142fd8583003e00d46688365089e1134092812102a607d42018ad500da3fbc1718387017501b61798344806700bc0f785fb0b06160400f803500ce2a1c913835f01aa17ac2f480f303ea0d340cd83c5080601fc019844d068a1aec1d1862b09ad00ce017806705b2489c2f5835f0b0617a41e2801f03de2a1c1a680350bf607d420180f301aa066c03f8583003e00d41ff874d068900be2c18581005e2d1406a84bc805f07bc2a280af00821614017836505d21134171838724cd00be0f78545015e010424d942b061243bc3228032804747a470d807d0621007e2e0801f00da008caa98c3f19e605ec0178b7f06de1e54a7c8ef1040a53fc86a85cb05e61d12017c02303de05ec2e085ed0d9601b46798c3f2aa618d400f85d1030a0da406a807b0f2a00bc0de902128d603f42e292fd08c2043c65b851b015623a44b2859303be1d2c3b6835322f624820ded5530b8218d477890f529fd05ee0368023187e026c1b7955319e600d4a7c879501db47a470d80cf00fb03346d64023804607d413e82ab0b0601b42e0801f00fa55541c5850b02de05c465980ed1246373a076c93d02f6265203ec02303ea09f4155807d1eae43d400c407d80da008c0fa827b29d609f42c290c70d8632bc0bb817102fa2434285893d02f60e24a7c82ad0896211479d402383ea01b401195550b06170403e94f90f5a1eac5dd893d087a169203ec06d0046160c2e08ef1040a4354a7f83a3003e161417989230b960c92011c06d004616148638caf03ea05c43dc839b0a161feca7f8d268047170400f806d0b0601f41af8caf01e617ac03382d9004603b43fd83c515fd03b6a7c8c6b10f101f649180ae80db01b408a84e680db1704aa987490c6a008c00f83a5006a174419580ed06aa01f48638caf07d205c43dc801906fa0bcc14e88e71b5e3874066806d0f620f5a076cc3f2aa61d242e0863508f20fa41898fd3195e026c06a8c7514fd03ae3ca8256804706f407580230dce1b9435a85c1003e2d140c285eb01da0dbc3ca94c1044d03b61aa832501da0fa2113ccf325fa08147788253045243520c2c5c1003e06120dec0eb0b82007c01e8041030b02bc0f78b3e81d7008c3738a6c804717042f68151004600f4020904509e5008e82285c10bda007c2c1892303ea05445a284f30b0a431c1b5817102fa03ac011850b04a253e4102417b8b0624f41ea837f0b0a0e7a098c2491605045600c81ef15c20a5c11282a90bd20b3408a83610b06160409886e508ea2eec13883f9127a0e0c21c413185ba066c6478c8d16aa0e7208acae101e60d8408c81510ba20c3c08a8d93025b368c4cb8db2822b21940a8836106b603cc7b082730cfe085c195825b006a00641cf83a3039e46e425f83730227185408980cd1c26380454c8a591542275ca61812c822704c408a810309aa044a0a8c1f514da17ac00585810b06046489d80af037a05440c2835b02f6089a0dec1bd0a5d05ee07686b902f5089e90188ea830b11e48dc801882a3002c08c913b015e160425e8184801707d4005827d044e09ec23d847f050a049c2aa891f049a05448e6424d801609f411382850bd612f40f78be0837b48342e18409049a4f6493f908e8017046489d80af0aaa551c23d847f00161b94607808524fe457c8dc81bd072e2c12005c5550452418ca9e93912052002a187c9b70db106be43981ae8007))))) (q (q (q (ReplayFast.packedGroup 6 0x16e00c800307460e7c057809523524e0462a40458032000c1cf8583002a00d400f8067065a011420680cd1c2100ce00c8003005e0e7c2c18035003e43540788067008900be0018583003200d400f82e506c20d5c91381ef0066073caaa802f0736016c86a883905f22e9475a862d011227fc50089f30c2e1812044c019000600cc37282e506c20d5c0e7802f2aaa0e6c02d883903de435475a893d002a160c28582970c5a22741fc852f174a0be4490816f0312007c5fc88a1015a02245df817b0b4102260958287187a1b4c8bd866b16e61db44d185bb0215016e0018035003e082477881d1019a38ac71683a715622a22019c00306c207bc01a801f01e23bc4a7c88d30a8a489c04440158032000c01a801f237200cc00a81f5055e03c4174401583de016c00c803301aa46e40fa8015013a081200ac0192372000c23c842f002a0d541728033006a007c0fa80f104120abc045805b02860cac7088ef9019a028438686ef014e52fc0dc8547017f48e477440a7803246e40018035003e0ccc4ff8617014d022e15783b880b70064001950b006646e401a801f00b607d40f780f1010317ec693405b80660064001801505e20bcc8dc835508f24e8c9018847098e0c248f583f3036a3fba019c1f50d4d00560fa86a70032000c5fe801f01aa02bc00a836d006602f200ac00300320354057809517fa00bc835400380b6005400186cc80b707d491d800305fa00d202ac081003100564329303003200541d18055026a0e44001847f045e0aa41558e9d05c1005602a800308fe309c01a8af7027a02fc045801523d2057417f4015803202fc1cd81350722000c23f930300b6238ca9385eb0bd209e42a880151835057609e805515ee04d405f808b178a00641cd8391000611fc1be815d25664c0c47183f904f1057605f801906fa0e0409e805515ee04d40458bc507360e44001847f04e61d24a8582ab04b20ddc0ba816f02fa010417b815d03aa2b12045c0190736000c23f8c2700aa022c15581630f2a0c1c6ee890b1e75058e02a82ab00060c946ee8f3b0552209205fc055026a0e44001847f184e00d457b827300320e8425281631122022c05f8ddd05fe0fbc1bc8be314e1058e09e8055026a0e44001847f184e00d4139834b04b62f140b182ff07de0de466482ab28b2185c19041638b820c74a8b413d844a015209ac05515ee000c09a847f1b5904d60018c2680ab41040f7800308fe0154001854503ea29e2092cbb31e9901560fa8055000643543664089815e0b9410485d129ba3844079820f006a217c75f405584ee000c0fa827d274629e2005c4d70d89000e0fa800b0322002c00180830dca006409293170b822e941c88b7d1b4204d413d400b8006020c3728125216e002c0b1839108b636b2005c6e5024a42dcaa3800b02ce11ea005c0190dca049485b800b0006020c9599547262e17040e78ba5072211ec6d088a504f609f4326804311721b243a2828b12b1000e04186e5024a42dcaa380f3006a000c02a8089001611ec0b3833c8113015404186e50032049485b80f3237255542d4816302e2077c863839b027a48c202ac6e50032049485b92b301e64c5c2e090ef16d2064400a95270489000e04186e50032049485b92b301e64c5c2e083a5006a46e40e785d1060201548778b69002a549c1cf83730006064444481c51bb20d3c04441918dca006409290b7262e17045b480152a4e46bc0418b8907520a14057405580aa049404186e5216e551c0798163001618540b3c5c1044216140c983d882c71fec2c2834c80ab0be404186e50032049485b92b301e64c5c8dc81cf03be11ec1fc80552aaa0e6c274813d897a0b82092c1f5027a0d4c0418125032200d4372820502c61aec2a8864d16b6016c99c416380321b942d4816f2aaa12fc0c8820506a6020c09292b32a8e00d40e78b0302c61a0c99c808b193904f623d821d027a20b40b3421d824a551c00c85510c9a064c02d84632a7904f600c8125001611ec0e7851d06a6020c01a8b0302ce058c093844104f6368409e83908327193418a827b0d51059e09285e92a8e00643728b0302c611544d2839f07c62ef4a9341638032161453e881e82b7096ca594055832601540b38163043a056a092c353003246e40fa8189010631440c88035039e04945d283911b4209ec13e822519962312092c2ad07860ce41778a5713e609bc30b8124855b0be419c80cf05de012c2bb82ac86a700648dc89d103ea00648dc81890322073c535923b14a629dc53a93f70c2e12e41fb42ef952a0f0c0cb4191832227bc4ff846913e9064622b8083214e116c0c882ef20b2167c668827b07690bbe22b82ef0032116c0c890a72476555425f91b9039e46bc61590d704f62b0c6b1823683230064853955501060e7c1a68bb121ae09ec0c8434da0b2167c78942ef80321b9422b85a902de020c22d82ef2a8e3e0402d8cf5218624b2177c0192aaa12fc04190a70dca31442f69159241a533a0a6c2690eea1cb40a691a12411025631983708127024c04a8288853b07d415481ef0336323a127c5d1053a3bd20a8c55d2301011607981ef015e155486f8d79160601141278151046d0b1e2e88209050233c477b4281883a082213ac2c7066609d417782810a0e18f46448c4b190d0d168dc86e5233612fc42a43399526) (ReplayFast.packedGroup 6 0xd400f80f10032007400180050c6a0024370917f1d060bc415580150016180404284091cae53040b9400b803a0064001800503ea1b84004917f1d0618d417881cf2a160154005840b081246a40dd8fb500bd002e00e801900060014370800922fe3a0c2b0839b05e20bcc3a4883f0656530419f89ff01220c440284009803a002444f8003000a018c1048ae50c6a3dcc342832b0ba200e4175877f1012093c286851a80130064001800503ea073c010400583ea0064001801d2a16005401a832b0ba2002c27886e518a217b42df85bd000a019c74182e505e206940098017041238440048031019a05bc09083db052e466c1a287b10f520e6c38b88070b36362c2be92631ed1005e41c8eb521a9002600c8003003a002c37285ed0b7e16f40028c5100ce3a0c17881a509e2542c00a80350656174401880cd02420f6c9ec87b123521c2c38b809f001252fc0374013800a0074001800b18a2019c74182e50e9200d41aa93810a1605bc0ad82091de2004c62f81d1019a25d2009c00b0006142c0b8816f02da0064002801d18a2019c741955507361b942f685bd012e0c8a002c0190006007400586e50bda16f400f809b000a0dc4496836d0036005a002c003001609ec11c827d042e1b9400c809b003a17b42de85bf09e2542c00a80350656174417982f1034a17bc10393030c8e50ac80b8013004603341ed87a70f621d4c38b80050afa080475e4023803a17446c08e231c0238347108a551c1d004e00e80351b1e36d46d88db31b3e367469d91b715a5002e00a819b0032000c00583a3073e135c248801d0026026c1b6805d06e20e1400f8479088a030c0c140138016000c011801316d9008e0018021861e00d2005c01900060bc400a800b09ae0e6c01083ad02ea494c00e87490046115c5a040238032000c17880150016135c1cd8021075a05d498a801d0e9206b412a820506aa06ba010c0150032000c00e800b004200bc12d84d70736129417882f3013609ec019848d0046069c14481e30f2a356c027911f0089013e0018035003e091a022c003002a007c134876d0e9628348a28a8e804709ec00e809b04b6005401a82dd178a53e4011403380320074a85874909460cdc306817504b206d40d9402f802a0064001801d001600842ab84d707360bcca8588df046d008600c800305e601dc00a8021044a002c26b839b05e200d400f80f1021207bc14b803308ae11e4017806d068206cc9ec81b88067013c0318081006500be2a385230a42013c001801905e600743a4803506560d5423c83291c2210bc0a288fd019a021c04f870d0dde02fa010c0150006006400584d70736129417882f3003a542c01a801f00ea0ac415a813f04163f1c1fe90f901e209f4077400b83de008400c800305e20b9400e950b0e9244fc98a92530c5a06b471281b90016127c017817500c6056c104400b8042000c00c913f03de0bc498a862d035a38940dc801d0c620a5c3078015006a007c473800b066601140278f591f5238d41a88faa808b27fc00a8b2f274a2ca4132846706e900be00c800305e60074a858749093e0cd40ba817700c21c740ad83551a4d0086001801905e60074a858015006a007c017802101e250ac02783fb11ce007401a85d11f5238d47d58fad1ece14d442f4021805e00540cd800300320bcc00e8749002a007c13d8c85068651bc01081e306ed00be0018035003e03c4017847900060114017801d006a007c1b780bd29f203b2022c2e500c6026c104402f805e000c022836319c247c2022c02f024e000c00e8749008a0dbc075802f0006011400e836f00060c6c09390f920b200641d082f105e60074a858015003e066c03c8bc511a2024c1e082df16350116017801900060bc4179801d0e9200541aa819b00b6011416e8c0527c206cc7da404580060064179802f06aa00540cd805b04fa480c1d0801d2a16007c04980450732267429080f50539016e901812700320e8400e950b0e92095c42391eb008b125c61483b6805f000c00e8015006a007c017827b009e395c019845700e62b4474b8ef9019a10940fb4033803a000c1b78ef10c6e2e02017c2e500c609ec104401d83ea000c00c8033005e4c0c08a801d2aaa12fc372827b03de45642f48b7d0b0609f4285829702de1294155809b04b6005416292df203a14040d3805b0582011202dc0150312158c6d68287187a1b4c63f4045802a06242b18035153e011470d80cd01ae51ec0814045802a062401a81d1187a275c066814c8067000c00c802f2606045400e9555097e1b9413d81ef22b217a45be827d0556085c04d825b002a00d419585d106e60e6c39c867f25be0934089812c803b000c2c0802f04fa0aac00c811504f60054019801d123e373c49e805b0706068426b804480b7000c2c085830556005400c83a10366135a00ec02f04fa0aac01980150336060c117802f000616042c1827d055607bc2f485eb013609ec00a801911b60a5c02d801b003a05041248d6705cd016e001811504f6005445984d722b2011647394f91e7500ce00a819b00064c0c04d811504f6096c2c085830ac600d400f817d0496048c0938b03042a53e4124802104ea135c562402f805e00cc00c800307460e7c00a801f008a0ba4370813b03de131402d806306ce2b3c54382091cae0e6401d8591058d)) (q (ReplayFast.packedGroup 6 0x1fe1e781c314ee011456e84b117462f1a03dc5db0baa2bd2022c6dd05660f2451580450032547c03d845708ea176c2ea8a230c7a070c5168a1f27924c5c5778669144901ee51586dd0386547c22b8475145a287c9e48a2114464c5c31e868d144901161e78a1a8077021431d827f278e1a1436a803b03d6096c3fb82b90b6e20541f580191062340425f89c914461f64512403b810a18ec13f93c70d0a1b544e484b9030e26fc14881eb142e1fdc33583e7025616dc055883d159a05a431c89a3142900de05e863b0089004e2bb8108800300340298001048a00dc01d812500fe004a01dc00100a600dc1b48303048a0aec006832b007604d406b403b80f6091401d8e6b1cd2176c288852a807701ec1228fb300763d3403fc5db01ad00ee01d82ed0efa1bcc3c087d1102238fc31181230be217cc7df85db0bae177c73c8d330ff2037421d846e80f709147d98f3d1e0e399c7a58cad1cf25114a618b1301b617bc9478f34806f3cac0068d7100a6000412282bb1f660cac77f8e5f1e5a3c9c68c8f2f00f600ec31394450ba6176434586870be2240c66d87f51175000602982bb05ca0cec1ac8053001a000410b8263024a222c00985db01ae0ff416040139cce087c7a5400180fe014c15d8fb3065600047a48e671a5a3d2c20f809d09e211cc7678e1f0f961f543e787cd0b32023401b90470e4e1c5c40488210b56074c083810501be027c2d386230d121a1c2db80ab01ba051c57e4001945608dc1ac80530656004c78b8e690a92000479b829701ee492c8f88882802708dc1ac80530bb6035c16080f70c16004c1fe407f86b2014c15d8fb3001a0cac79f8f411cc635cc79e8f111e4e28ac2ed85490af220044088e3f1e6208dc30580f706b2014c4418013a3e24eea006ce1100c6082403f812f1cae014c77b803b065614ec176877f0ef6411c3c287171de20034043860f01e63bd475f88090a7600ec2cc90c520ce09c440c857d15a616ac2ec81470026094a043ce5700763bdc29d82ed0efe20243c087d10f0a1c5c77c8ebf218a419c40c857d1f82318c30c8472801b018c10482e5025e01fc1958ef7001a29fc031820905b2395c29d803b05da1deca618eef209602b457f808707fd02b67778ef91cae17bc30594450df208dc9e4400d80c6082416c812f1cae00ec03f832b1dee14ec176877b2096003405694c31ddd02b6590808718e5003672b8ef70a763bcc5af8905001a06aa043c48115e23baa03fc0630412014c77882810836105403f83f11f5901fe031805310ee0a02029c08700a60d8c00c83a307e219ec1b38c6f065602b477f82eb0ef6411c03f813b003a04b40db413b9c2e075c2038f2c825b00645438363051a014c1d1839f117e0d740f5856d0dd2315203fc363010e26c400c83a3073e0b6445f835d00fd02b604389b106c600641d1839f05b222fc1ae80ad00ff04c403f837d01760eec00e918102a2211c0be85170a46100485f83e909fa0a7c10640ad86c600641d183f1073e0b64543809308ea132c4968d7f2572185405640878656021c1b1836718de00641d183f10cf622fc08782eb0efe20243bd86ef1982146c543835d027604b41d184cb198224b495c8449015904ee0438367117e3304049832b010e0d8c1b38c6f00320e8c1f8867b117e043c175877f10121dec3778cc10a360d74096c3a5025a2b4c75b92571e2904b675488bd1d7d021e1b180871dfe06fc45f801906ba0d9c195813b1e5a0e8c70b8b330f6a08b4096877b0d26411c8c081d7080d04ee06888bf06ce290a043c363003222fc09d80870746132c2668a87125a4ae40688367148604f414f89be827b03444f983c905f104ee03f801d00320d8c1d1839f06fa029c14f82a509ae2bec4df413588e23c22097c3af168904b61168f0f1d6203cc7958549065e0bac3bd86ef0e6a41ec0b58cbd085e3b6c11c8261203e397ca618f2501ee4a5a03dce5f084e01ec29b8d3f0f021df440886f3024622fc7764123843e4aa4329956c80f701ec06b8ffd084e3a5206ac489250235fc29392fe818f034406380d48243289c0ee83d100a90456908911703f650f2089c1d70039042e00f819707922a52084c02701a1040e6d885db1b65000e00181e68193000c06440f5800629ca078c003064d03be001844281db000c21f40eb80060b3a06bc00315390356001841881a3000c4fe40cb800604ba061c003162902fe00184a0817b000c63e40af80060f4a056c003079502a600180d0814f000c1df40a180060e4a04ec0030719026e001837a8133000c4dd40978006056204ac0030131024e001831e8123000c161408b800623ca044c0031925021e00192188103000c355407980064dea03bc003284d01d6001910680e7000c2c3406f80061632036c0030dd5019e00181f280c3000c527405f8006283a02ec0031575016e0018ab480ab000c514405180062a9a027c0031479011e00189de808b000c5da403980062aba01ac003111d00ce0018ca8805f000c449402380062982010c0031615007e0018abc803b000c0fc401b8f6a1dfc40487850e2e1dec823853925e2490c91e923f258a032c8f04017800610c200ac20304a1004e05580a92695002e001875480133bfc7e98046800b32d44318b8f1de5000e001800503ea0aac13e40038032000c00281f5039e) (q (ReplayFast.packedGroup 6 0x1b3c00c80250ae60f24007881305ca0732062c1c314c902de26181c322ce0e8c39486b3055221fc19840b5855200da059c297006d02c6118822f044a3d2c73389151dc102b601b8085020218ea047c313268604c44c08b1106da0bc417981a503e20fd47f7408797b63b9a03ec5590aba2e52033c23704c600da022cabf03862ada015c2ab006d00960128067032e00ac03e81f680570a7c0228067032e0094047804b22f600ac058407b853e00da033c1c3016e0a940fb804b0162009404784672235011614b81d8807713140e1809323ca02b2015c76f1046009404783e703ed009615781970546009401581f6804b009441884cd003100960fb81c3032e0aa401b804b008a187c01d8025095a090c67c403b8386065c154803a808b070c0cb866b0536076201dc0b100760a6c0ec803703fa02cc00c93370e524a84a83403b85360764335804b0566019c36780b5003202c430b863d0076009498b82a90346090c2da82bd00a900ee256868f108100ae02580b7096643dc23380b0801318742338087001200ac01d83dd07fa01ec02280cf00a254ac3f4882f0189033e30e8009005600ec1ee808707fa01ec022818f0c7a21bc47a83d1055e007a022c045016901ee10b8219055e0c5a022c63d08ce197441a87c9086e0abc0b088f5032d00ee01584670dae00ec022818f020e54ac27b84eb094e00e2022c009016a00ec01584f108f2021c07d84670dae187410b8045238220d43e487b7004a0abc318810504f1011613680ce807700ac278800908f2021c233861d042e1fa43f2882f01b600ec05a863d261a0abc1218631032e01148068d7d00f5036e004861d00a203dc986403b805613c40048479010e03ec233821707a20abc01d40c588da197a022c47901f6085c153803b8c62196a015c009010e011430e8217011e0c2c02389d907a24d7c13681728013011423384f10c3a00ac004808f008e54ac3f487e5105e1e7c01d89cb0c9a049c9019059060611fc1d5944f13a900261578008805700241578009010e0114233861d042e023c023952b018a1fa498d882f0076272c14a908d20c6096c06d865e8013021c10b80090056041c3f8877701ba423406f8cdd05224c6a06fc00901ba085c846829301bd0416263801881bf037c30e8467010e085c31880090056041c3f480dd235e1f041ee8105085212cc084801e820b13c404980fb084200642638ff881bf18742788467042e18c408283130246037a06ec61d08ce00ac08387e9105e085c31880871dca086406e40df8c3a119c01581070fd220bc01d80df108e096c06ec8950cbe037400f410588fe03c47fa402b80120f7410b8631010e03ec022846709e218740cb808f096600ac3f487e70fe21f04411877708523374172804b02420414092847f01e22b2a082c4f1012644540824125808a023c091ca45003104860338181004900ae0cb84b3008a023c033800907ba119c36b84f1005613d40af809301e200645228025225245b40c04009842e18c404380fb008a119c278861d0012037c130863f106a1fb40838197011e07f49bc81d905260d2a083c467031e54ac430801e81bf011423380b31396013c52083d1018a44545188293145d0026901905908fe014c189835506b6024c004408788ce187406f8107068e21443f487e50fe21f04417879f0eee10ac01d83dd010e048466e804a824313c466e8a3100461934093920320b20c0c23f83ab289e295a084c0c514c9021e04381070212119c27884790c3a085c31880df068e21443f8877719ba008c1e88ff48213085c0cb804b0486116405a4107842e187404386311cd60a8c04241058526076207bc26d01a1037e30e808708ce12cc0cb801f2a5e03762b98a00818b09ac1864087808a119c30e82af008e023ca9785731389011623386d709e2187410b81430202062c25a80851cd610b431882e5008a024c078869f1d3e11e402980f31c95011610b86310202050c042869f1d2500ee130863e806f00dc02282a3143100de04381c3144200dc04381c3008a2864318803b1455015631e845d27cd01160ee818d010e070c51580bf018a01549e480450c52279a062c087038628b2043ca21010e28640628055008a456c513408781ba021c15181eb15ad03160438a270966031415280de818b34f451384b3010e015450c80f71306031207bca2700aa2864157898303c1037608982a50226289c06e84b3010e037e1518ade81bb075c00e808701ba0a8c06240dd80aa289c36d8045031e42cc84582a31581021e51384b501be0a9406e8a2700aa021c02280f7096a062c27c86db2116050c395408781ee289c25a818b00aa011427c87e72122050c04381ec81ef289c25a829101bf289c02a804522b6286206eca0301ba07ac50c8a270316015402284b509f21fc43bb9185143245ec0f040dd854a289c0c58055008a12d427c87f10eee308c50c40db8ae605e205ec053010501fe1ef807e806f021401b40ad86fa45ac46584c50e0204e43209296813b00346d04045808a28aa043c27f222d011602281dc80ff1f0c3eb8164808b048400c809d008a021c98b807f0386288451289c914462124516409d83862864463863114b200ee0e1803b1459021e1e48a1e80ff0f2450f81c3079e0a645cd8a77262e2e7c03f8a19118e02144d0863b1739) (ReplayFast.packedGroup 6 0x11e404785ff002e00d201dc07f006601142db802d0ae6520c2ee885c807307ac022402d80be008c0688025005a27ec1e888d328d100b602f80d10386280436780250046063400c94790072271401d89f9005a27d201dc0d1004a12fc98b89b513e500e6011802501a2070c50086cf28f21dbc41180b713fe27d40c089f8806b4e8c1898307108d00be00c83d1006a00bc10b807700a216e400f803b00721f140cc4073806e017c136805d07a22ada02fc2a501a2009402f89fb07a20a4414f80d880bf006437481c322ce27145008199053e02b2022c04513c9015e33581150c1e433202acef10026395a022ca11008a283446a805f004a0f440198573003a089c136807a808b0104022801d0dd2299c4e380ad141101160e18a1280830a7c00e4033831e0092018c08b0656001c296867f006e050c151829b21aa4a8410880870146023475f402994c6278455f8cd314a1001e2a0807300ea022c40d802900de0d841ab922705ca03cc0038037015200c40198291004e019c0a9821101c621fc066831901f900ce913806f06ae0d840148541103601d4079800700620b9401b80a90046007409b91fb01da3bc2018c2e5006e02a4853801d21aa47ec0f48da102e2141470891370142033472b951f04fd001e079854100ea0204039881b005201bc1b083570ac60a5c14f82a90556008c00e91fb03d206140b8817d1072081487c94f90a0a001c11b81fb2496009407c8ad521b6035a003c83905ca001c018828680530b34014801d0a8201d440d81e88063008c0c486d305921dd43b584a5015e028425f8031139a276442089da8063009436982c90eea1cb43b8875f005a144c5258a391546334c11f823d023900a613e801d03c605f42a0822500e6483c014402da2f61dd43b5872d097219a41d9814b082608ca013c5510426053a010c0d100ba099c0274013a26e29fc009830506aa310c28b9137004202148fb83a1032a50445264021a26e004c1aa8c430a2e0c1402083a12822046460a4013810a004c05381eb04f9004e009808500a644dc0aa80a7000a29fc17283610082001c60a91fb03c603ba009c0850106004c1728c43227647dc28b80e901ce11fc0ca82a303060074060891f04fa53040638006802700dc0418143226e004c010806f1bbe03d433f825b01f60a8c15780a7004629dc0eb905b0ee21d6c11180830e72009c70e868b1c41009e0138ed10d163b32013c08d1ce2028c2cc8f088043004c89b8083004e10cc95982af0cfe050c01b8a7700420a6c9508087196a08440518ef7011a1a2c7b6402781060abc00980371bbe29dc0108da11df2187c1c8402185462422009d137010603cc98182a31bbe24240418da107460bea001c02500260cac0378003004e0f3c795401380260cac041806f01960094235805c80270cac041806f002636c2001c00301a1001623a805308ae01ac0028021004a07ac1b683030066008c278805d008a0adc549905106e600640189317005a2782022c1c713fd00ce77f81c3004602fc0128033095624845d286ff04de12e430b8019178e0e8c25f89f88067063416487710f8e00cca258435081e035c46189f4806727dc4618050804300140f58021038611d422b8033004600641cf83a306e612fc02289210dfe09bc26a89f8808b01140c48023017e14041648771105e52ac2b986610c7a2a5c30b8aaa808b062401180bf00164af402a4021804a00140108033803200c626683a2804300140f580230386278400c818d09e2030c3ba876b004241441b99317005b237402240218386025400c8a93073e0e8c1e48373097e00848b78032800b07ac23a81c303ae115c172835523f60014016825b035a00c402b802515260f2402e40578312008c0618771105e015402b802480ab035c00f805500a1015e02b818900460f941e4863d1515015e06880db13e500c60c4802301861dcc40b87750f460acc00789ff01a228044f985e50b6a3e142b28611004a19e48808ec6805b070c22b805308ea01ac0f5835523f60014172802d006202a405980968063062401180c30ee220bc05f80310412015c4ff80d1140227cc06286170792046a02bcad1019a0092016c1eb000a06240e1802308ae014c23a806b06aa47ec0618771105e0b9405f860f0c62313414b80970062082472b80c515a2530406681e505c613f40858e970292275c016805500ad031601889ff01a227cc8e083c903b5025e0c4802301861dbc411800f14023bb44ff8921174a0f9c4f5403180160be409e83c917f1001623a806b03d60d548fd801900a6070c0ca84cd016e0e840f584ab02860b940eb8f570552082401b8631026600141cc85910a4e0fe404b80311ce202a47b68f6b0d16042a054c0072435025e5688595015101ae1ad91fb0ac601ac5d280ae80d70d6c8fd808106c203cc00c847500a60e7c1d1892d099a03546428c31067a0092025c0cd0205008e0258a5f004601ac02589ed28da298c012887d11022964a9585730fd623e4a9788170b6216cc30986170c3641bc2f1406b804601ac03fc3d1004901ae52f804b812e01fc52989ed00d6012a04bc07f010601fc04b806f0046294c235802480ff008c4f680c5019e0a6400c931714b2298c61e8a5b0c2e15cc367863d0cb2297441584ad00fd036e1e48024819f298c52b80c513da)))) (q (q (ReplayFast.packedGroup 5 0x217a008c0110039006658090c1162d004600781d7004604dc6d08ef71d7e1cfc7084005806e0aa400e800f002208d4115901700320014036802d0336530456881e503c6134c71e802d298220e431b8da11dea3bdc75f8ed51cae3bbc7748533033e166404680e105b617e47de4019a02e00740078025005a530456881e5003214940d89063005a2ddc1b88543257242fc08f801f05e61aba00fd063206e0fb41b74019805a53040eb88390c6e368477b8ebf1daa395c7748065033e00a2008c023017e0aa414b801d001e006422b800513ba0b2c3b68765005a530456881e503c6007c1148e3d0021007e01694c1033601b4011806703f630b40de8c790d9204a4332828311423bd4019809909262d7a00cc00f057627fc56880211d4100467d981d7107218dc77a8ef71d7e3be476a8ee90bee19ca007c2cd109e003c05e82cd005a00dc00c825b0552008c13487710e7608bc80b8231044a00740eb800304f608e401a81a7298a34ac46088b9269a01643a1802f0022007a01ac0f51492072a00cc0370556003c00e800501d60aa4117822508ae0b7413d825b004609a43b8873b003a069c0f180190512238406481cb006622cc12482f5008500ce473911f00b615cc55b400f801e00b2010c02500960172007c8bf006e0894117823100820a7c7d981d70046405c01d8021001e055c12280350066011c04683b10b324d3473885730e8e411c38a87830fa6201404f87b5258a461c2398f02801f00dc112822f046201040eb803b04b60aa414f802304d21dc439d800e807736146da8dad1b6636c46cf8d8f082e3672007c02104b60b9401d8033008e536c00740479d963b4c72991211d7900ee7a481cb1d9e069ca6d8070806b02c478340339e7e3b8c0728e68803f3ecc7a48ecf011a007a017d0171b0a07246d98d9f1b1e36746d2819d009a00a607082d7167100867008e231c1e387c8908e1a803f072c7a58ee11cce3b3c1ca8f148033531c00e401784de00a2004c05d006600b436b803b002e006422b84fb0fe21ddc47d802301ae002403d4019807613c403c803b004a00b402280ab0482005c0198bfb0fca1fac3a5871b01a601a40078ff309761d5c0bf4017802e13c4049803b008a006403c801f0042002406b4021806e09cc00e401f805a013c05d81a91d65006600b802509e2024c078803b00f23bc4005802100e653ac1478061005e0a8c0234017803213c404980f100761b5c022802d08ae014c00b801f08f23f6c01a8563014a013a00fc01709e203c4029803b003a096c278809301e200cc06b8fdb0012158c01b8aad0542007a00bc4f101e2014c00c8093000e) (ReplayFast.packedGroup 4 0x277404887710e7600b40e580b901120042002c001260600b400382450226008c12d856304d21dc439d81cb034e011c0574001800a0a8c00092e700a1000600082a3000900060028037001e007c000800d00a60144195805f04da00fc01289e100ba249401e885b057e040407f8291054a00645288abf021e318c66d403d809630e200fc00f005a530400282a500a213b4002803905220b4415282d3009e003c02880670086007c183803c80a301ec00240098012016a01bc0390009006610b80188017002c01b400983ae0022027c1d7137900c610b8030804f085c013404580d60112009c2170025013610b80548097085c03e4047970a0112021c1d7042e026a020c1d7191d00fe10b825e807b085c1de403b842e19f201ac21726ed00ce10b92a0805f47ec0224011805a4d9455b88c300b50016002800f001a004486a40198002014c294801929f1005609b802280230014007800d002a00f45b8822900210056002800f000208ac14b82a90556003400a800b8312008c016800b1242030c450826f0eea1db43b78abf0e5a1d94411805700534e5ca7f4015801a00fc5a48011950e005441c4005800a0aac0088036800b0044002401d8046007409b81d700433bdc75f8e111dce4d343a08110803f368477a8ef71d7e38444258eed0a66)) (q (ReplayFast.packedGroup 3 0x3aea008c00b00720ae40028001000e158c008401580f6002e0008005002e00342558015000e02cc015800a802f00040798019002d007639c867f065602740268ef71dce3be47088ebf02223aac20d82d5033e431400d808d0f0a01240ff40178002001c33f801701f6001405a80b30056062419580230226030c3ba872d004200b40118921114200a488c4017802e00660008005000e0cac00a8ef701e6083c00e4017800203cc01182b3005602cc05a8001000a001c2b1806703f600b400b80118656027472b8ef71dce3afc0868e10800b0b347ab92df1eae008c000930304b6001c2b18113000a115c022835b005e) (q (ReplayFast.packedGroup 2 0x429c002800d00c6158c01c802d0012005413680250b922ada003c00101e6002c01c8011002a001400080130062022c07d800706560a44019873904ba038c0a98087005a045c617823b29ba007410d834900363d3a008c005002a0004008802d00ce002c01c808b143a0a4416880350382009c0208e51043e) (ReplayFast.packedGroup 1 0x140008009000600ec0034009805a00040028003000e01ec8c9400781ea01bc0168a491de90016007806f0003002c000800706ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33264 : (runProg 6 (evenMask 217) (s33264,get4 s33264 0) p33264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,Z7833,(R u1 Z3 1)⟩,⟨Z1259,(R (R (R Z4936 u12 12) u76 76) u84 84),Z1259,Z1259⟩,⟨Z2135,(R Z5757 u38 38),Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4079 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1465,(R (R (R Z5025 u12 12) u38 38) u76 76),Z1465,Z1465⟩,⟨Z2295,(R Z5835 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7130 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,(R Z4622 u106 106),Z478,Z478⟩,⟨(R Z1763 u106 106),(R Z5174 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2496,(R (R Z6171 u18 18) u82 82),Z2496,Z2496⟩,⟨Z3328,(R (R Z7251 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),(R Z4850 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,(R (R Z5479 u38 38) u124 124),Z1901,Z1901⟩,⟨Z2679,(R Z6695 u118 118),Z2679,Z2679⟩,⟨Z3637,Z7648,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R (R Z4972 u12 12) u76 76) u106 106),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2153,Z5782,Z2153,Z2153⟩,⟨Z2986,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4158,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 Z1539 94),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨(R Z3224 u118 118),Z7166,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4699,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1812,(R Z5234 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2530 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4875 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5548,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6752 u18 18) u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3684,(R Z7672 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1366,(R (R Z4990 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2219,(R (R Z5801 u38 38) u106 106),Z2219,Z2219⟩,⟨(R u63 Z3036 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4378,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5059 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2377,Z5943,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R (R Z7192 u18 18) u82 82) u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R (R Z4744 u12 12) u76 76) u106 106),Z669,Z669⟩,⟨Z1829,(R Z5267 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2570 113),(R Z6301 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,(R (R Z7286 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z978,(R Z4901 u124 124),Z978,Z978⟩,⟨Z2036,Z5709,Z2036,Z2036⟩,⟨(R u127 Z2840 127),Z6824,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3710,(R (R Z7752 u104 104) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,⟨Z1398,(R (R Z5009 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2248,(R Z5817 u106 106),Z2248,Z2248⟩,⟨Z3096,(R (R Z7047 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),Z4542,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5135,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4773 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1858,(R Z5289 u84 84),Z1858,Z1858⟩,⟨Z2645,Z6583,Z2645,Z2645⟩,⟨Z3581,(R Z7426 u85 85),Z3581,Z3581⟩⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z4919 u12 12) u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2090,(R (R Z5736 u106 106) u124 124),Z2090,Z2090⟩,⟨(R Z2881 u24 24),Z6855,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3746,Z7784,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3813,Z7845,(R u1 Z8 1)⟩,⟨Z1273,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1273,Z1273⟩,⟨Z2141,(R Z5761 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R Z6900 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4098 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1480 94),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2326,(R Z5842 u106 106),Z2326,Z2326⟩,⟨Z3188,Z7134,Z3188,Z3188⟩⟩,⟨⟨Z484,(R Z4642 u124 124),Z484,Z484⟩,⟨Z1783,Z5187,Z1783,Z1783⟩,⟨(R Z2504 u104 104),(R (R Z6183 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),(R Z4859 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R Z2696 u84 84),(R Z6719 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3644,Z7654,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1320 94),(R (R Z4976 u12 12) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2157,(R Z5788 u124 124),Z2157,Z2157⟩,⟨Z2998,(R Z6972 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z302 15),Z4186,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R (R Z5045 u12 12) u76 76) u124 124),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2351,(R Z5866 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R (R (R Z7173 u18 18) u82 82) u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4722 u124 124),Z618,Z618⟩,⟨Z1817,(R Z5246 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2536 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z4883 u106 106),Z922,Z922⟩,⟨Z2001,(R Z5559 u106 106),Z2001,Z2001⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6757 u18 18) u82 82) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3690,Z7682,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1376,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1376,Z1376⟩,⟨Z2230,(R (R Z5805 u38 38) u124 124),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z357,(R Z4462 u124 124),Z357,Z357⟩,⟨(R Z1629 u30 30),(R (R Z5064 u38 38) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2384,(R (R Z5963 u18 18) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R (R Z7196 u18 18) u82 82) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,(R (R Z4748 u12 12) u76 76),Z689,Z689⟩,⟨Z1833,(R Z5273 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2597 49),Z6439,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z4907 u12 12) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2040,Z5714,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6828,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,Z7758,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z153,Z4034,Z153,Z153⟩,⟨Z1405,(R (R Z5013 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2256,(R (R Z5821 u106 106) u124 124),Z2256,Z2256⟩,⟨(R u63 Z3127 63),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4554 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1734 u38 38),(R Z5148 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6083 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4777 u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1865 u104 104),(R (R (R Z5296 u84 84) u106 106) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2654,Z6619,Z2654,Z2654⟩,⟨Z3595,(R Z7431 u85 85),Z3595,Z3595⟩⟩,⟨⟨(R Z1181 u85 85),(R (R (R Z4924 u12 12) u76 76) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2104,Z5744,Z2104,Z2104⟩,⟨(R u88 Z2892 88),(R Z6866 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3760,(R Z7818 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7852 u118 118),(R u65 Z19 65)⟩,⟨Z1285,(R (R (R Z4964 u12 12) u76 76) u124 124),Z1285,Z1285⟩,⟨Z2145,(R Z5769 u106 106),Z2145,Z2145⟩,⟨Z2966,(R (R (R Z6905 u18 18) u70 70) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4110 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5033 u12 12) u76 76),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2330,(R (R Z5848 u106 106) u124 124),Z2330,Z2330⟩,⟨(R Z3201 u30 30),(R Z7153 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4660 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1789,(R Z5214 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R (R Z7260 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z768 15),(R Z4866 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R Z5535 u106 106),Z1918,Z1918⟩,⟨Z2700,Z6738,Z2700,Z2700⟩,⟨Z3651,Z7659,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1327 94),(R (R Z4980 u12 12) u76 76),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2191,(R Z5793 u38 38),Z2191,Z2191⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6976 u70 70),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4222 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1549 94),(R (R (R Z5049 u12 12) u76 76) u124 124),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2358,(R Z5872 u124 124),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,(R Z5258 u84 84),Z1821,Z1821⟩,⟨Z2541,(R (R Z6223 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3465,(R (R Z7278 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z960,(R (R Z4887 u106 106) u124 124),Z960,Z960⟩,⟨Z2019,Z5577,Z2019,Z2019⟩,⟨(R u63 Z2808 63),(R (R Z6761 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3696,Z7686,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1388,(R (R (R Z5000 u12 12) u76 76) u124 124),Z1388,Z1388⟩,⟨Z2238,(R (R Z5809 u38 38) u124 124),Z2238,Z2238⟩,⟨Z3085,(R (R Z7037 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z377 u24 24),Z4494,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5070 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2394,Z5999,Z2394,Z2394⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,Z4754,Z704,Z704⟩,⟨Z1837,(R (R Z5277 u38 38) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2622 113),Z6535,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R Z7295 u85 85),Z3543,Z3543⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R (R Z4911 u12 12) u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2050,(R Z5721 u38 38),Z2050,Z2050⟩,⟨Z2859,Z6843,Z2859,Z2859⟩,⟨Z3729,Z7762,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4050 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1418 u12 12),(R (R Z5017 u12 12) u76 76),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2267 u12 12),Z5827,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3151 127),Z7108,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4578,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1750,Z5154,Z1750,Z1750⟩,⟨Z2454,(R (R Z6104 u18 18) u82 82),Z2454,Z2454⟩,⟨Z3319,(R (R Z7233 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R Z4783 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1870 u104 104),(R Z5307 u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2664,Z6659,Z2664,Z2664⟩,⟨Z3616,(R (R Z7484 u85 85) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u88 Z1218 88),(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2121,(R Z5748 u124 124),Z2121,Z2121⟩,⟨(R u49 Z2914 49),(R Z6872 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3764,(R Z7824 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1291,(R (R Z4968 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2149,(R Z5773 u106 106),Z2149,Z2149⟩,⟨Z2978,(R (R (R Z6911 u18 18) u70 70) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z249,(R Z4122 u84 84),Z249,Z249⟩,⟨(R u94 Z1533 94),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2340,(R (R Z5852 u106 106) u124 124),Z2340,Z2340⟩,⟨Z3215,Z7158,Z3215,Z3215⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4678,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1799,(R Z5227 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2526 113),(R (R (R Z6205 u18 18) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7264 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z794 79),(R Z4871 u38 38),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3666,(R Z7668 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R (R Z4986 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2214,(R (R Z5797 u38 38) u106 106),Z2214,Z2214⟩,⟨Z3018,(R Z6981 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4242 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5053 u12 12) u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2367,Z5907,Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4740 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1825,(R Z5262 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2546 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R (R Z7282 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z965 u84 84),(R Z4896 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),(R Z5610 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2824 63),(R Z6781 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3703,Z7738,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1393,Z1393⟩,⟨Z2243,(R Z5813 u38 38),Z2243,Z2243⟩,⟨Z3092,(R (R Z7043 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4522,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5098,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2398,Z6019,Z2398,Z2398⟩,⟨(R u63 Z3271 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4763,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1848,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3563,Z7339,Z3563,Z3563⟩⟩,⟨⟨Z1141,(R (R Z4915 u12 12) u76 76),Z1141,Z1141⟩,⟨(R Z2054 u38 38),(R Z5732 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2870,(R Z6849 u104 104),Z2870,Z2870⟩,⟨Z3735,(R Z7776 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4070 u12 12) u76 76),Z180,Z180⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z5021 u12 12) u38 38) u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5831,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3162 127),Z7114,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R (R Z4596 u38 38) u106 106),Z455,Z455⟩,⟨(R Z1759 u106 106),(R Z5160 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2478,Z6155,Z2478,Z2478⟩,⟨Z3324,(R (R Z7237 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),(R Z5464 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2668,Z6679,Z2668,Z2668⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5752 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6877,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R Z7829 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7836,(R u1 Z4 1)⟩,⟨Z1262,(R (R Z4952 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2138,(R Z5758 u38 38),Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R Z6889 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4086 u12 12) u38 38) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1470 u30 30),(R (R (R Z5026 u12 12) u38 38) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2317,(R Z5837 u124 124),Z2317,Z2317⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨(R Z480 u12 12),Z4630,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1765,(R Z5175 u106 106),Z1765,Z1765⟩,⟨(R Z2501 u104 104),(R (R (R Z6174 u18 18) u82 82) u85 85),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3351,(R (R Z7252 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z757 79),Z4851,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,(R Z5488 u106 106),Z1905,Z1905⟩,⟨Z2685,(R Z6703 u118 118),Z2685,Z2685⟩,⟨Z3639,Z7649,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z4973 u12 12) u76 76),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2154,(R Z5784 u124 124),Z2154,Z2154⟩,⟨Z2989,(R (R (R Z6916 u18 18) u70 70) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4174,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5042 u12 12) u76 76),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2347,Z5863,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7167,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4710,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1813,(R Z5235 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2531 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R Z7271 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5550,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2774 u38 38),(R (R Z6754 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,Z7677,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3876,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1369,(R (R Z4991 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2223,(R Z5802 u38 38),Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R Z7008 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4406,Z349,Z349⟩,⟨Z1606,(R Z5061 u84 84),Z1606,Z1606⟩,⟨Z2378,(R Z5955 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R (R Z7193 u18 18) u82 82) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R (R Z4745 u12 12) u76 76),Z671,Z671⟩,⟨Z1830,(R (R Z5268 u38 38) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2575 113),(R Z6302 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3519,(R (R Z7287 u18 18) u82 82),Z3519,Z3519⟩⟩,⟨⟨Z979,(R Z4903 u124 124),Z979,Z979⟩,⟨Z2037,(R Z5710 u106 106),Z2037,Z2037⟩,⟨(R u127 Z2841 127),Z6825,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R Z7753 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4014 u38 38),Z141,Z141⟩,⟨Z1399,(R (R (R Z5010 u12 12) u76 76) u124 124),Z1399,Z1399⟩,⟨Z2250,(R Z5818 u106 106),Z2250,Z2250⟩,⟨Z3097,(R (R Z7048 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z415 1),(R Z4546 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5136 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4774 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1859,(R Z5291 u84 84),Z1859,Z1859⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨Z3586,(R (R Z7427 u85 85) u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z4920 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,Z5738,Z2095,Z2095⟩,⟨(R Z2882 u24 24),Z6862,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3756,Z7788,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,Z7847,(R u1 Z9 1)⟩,⟨Z1274,(R (R Z4960 u12 12) u76 76),Z1274,Z1274⟩,⟨Z2142,Z5764,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4100 u12 12) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 Z1483 94),(R (R Z5030 u12 12) u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2327,(R Z5843 u106 106),Z2327,Z2327⟩,⟨Z3194,Z7136,Z3194,Z3194⟩⟩,⟨⟨(R Z485 u12 12),Z4646,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1786,(R Z5190 u124 124),Z1786,Z1786⟩,⟨(R Z2505 u104 104),(R (R Z6186 u18 18) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,(R (R Z7256 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),(R Z4861 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,Z5505,Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6728 u70 70),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3645,Z7655,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1321 94),(R (R (R Z4977 u12 12) u76 76) u124 124),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2159,(R (R Z5789 u38 38) u106 106),Z2159,Z2159⟩,⟨Z3009,(R Z6973 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R Z4198 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5046 u12 12) u76 76),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4726,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1818,(R Z5247 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z925,(R Z4884 u106 106),Z925,Z925⟩,⟨Z2002,Z5562,Z2002,Z2002⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6758 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3691,(R Z7683 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1377,(R (R Z4997 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2231,(R Z5806 u38 38),Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R Z7026 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z364,Z4466,Z364,Z364⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5065 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2388,Z5982,Z2388,Z2388⟩,⟨Z3264,(R (R (R Z7197 u18 18) u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4749 u12 12) u76 76) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1834,(R Z5274 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2598 49),(R Z6466 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R (R Z7291 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z4908 u12 12) u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2047,(R Z5715 u124 124),Z2047,Z2047⟩,⟨(R u127 Z2850 127),Z6839,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z7759,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z160,Z4038,Z160,Z160⟩,⟨Z1407,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1407,Z1407⟩,⟨Z2259,Z5824,Z2259,Z2259⟩,⟨(R u63 Z3128 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4558,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1735 u38 38),(R Z5150 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u124 124),(R (R Z7230 u18 18) u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4778 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),(R (R Z5297 u84 84) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2655,(R Z6623 u118 118),Z2655,Z2655⟩,⟨Z3613,(R (R Z7432 u85 85) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R Z5745 u124 124),Z2107,Z2107⟩,⟨(R u88 Z2903 88),(R (R Z6867 u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3761,(R Z7820 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1286,(R (R Z4965 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2146,(R Z5770 u106 106),Z2146,Z2146⟩,⟨Z2968,(R (R (R Z6907 u18 18) u70 70) u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4111 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1529 94),(R (R (R Z5034 u12 12) u76 76) u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2331,(R Z5849 u106 106),Z2331,Z2331⟩,⟨Z3209,(R Z7154 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4662 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1796,(R Z5216 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R (R Z7261 u18 18) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z786 79),Z4867,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,Z5536,Z1919,Z1919⟩,⟨(R u49 Z2701 49),Z6742,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3661,Z7664,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1330,(R (R (R Z4982 u12 12) u38 38) u76 76),Z1330,Z1330⟩,⟨Z2193,(R (R Z5794 u38 38) u124 124),Z2193,Z2193⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6977 u70 70),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4226 u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5050 u12 12) u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2360,Z5875,Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4737 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,(R (R Z5259 u38 38) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2542 49),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R (R Z7279 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z961,(R Z4888 u106 106),Z961,Z961⟩,⟨Z2022,Z5581,Z2022,Z2022⟩,⟨(R u63 Z2811 63),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7687 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1389,(R (R Z5002 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2240,(R Z5810 u38 38),Z2240,Z2240⟩,⟨Z3086,(R (R (R Z7038 u18 18) u82 82) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R Z378 u24 24),Z4502,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5071 u84 84) u124 124),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2395 u106 106),Z6007,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3268 63),(R (R (R Z7201 u18 18) u82 82) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4758,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1838,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7333,Z3553,Z3553⟩⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z4912 u12 12) u38 38) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2051 u38 38),(R Z5725 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2860,Z6845,Z2860,Z2860⟩,⟨Z3730,Z7763,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4054 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1421,(R (R Z5018 u12 12) u76 76),Z1421,Z1421⟩,⟨(R Z2268 u12 12),Z5828,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3152 127),Z7109,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4590 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1751,(R Z5155 u124 124),Z1751,Z1751⟩,⟨Z2465,Z6131,Z2465,Z2465⟩,⟨Z3320,(R (R Z7234 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4803,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z5308 u84 84) u124 124),Z1871,Z1871⟩,⟨Z2665,Z6663,Z2665,Z2665⟩,⟨Z3617,(R Z7487 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2122,Z5749,Z2122,Z2122⟩,⟨(R u49 Z2917 49),Z6873,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3765,(R (R Z7825 u104 104) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1292,(R (R Z4969 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2150,Z5775,Z2150,Z2150⟩,⟨Z2979,(R (R (R Z6912 u18 18) u70 70) u82 82),Z2979,Z2979⟩⟩,⟨⟨Z258,Z4138,Z258,Z258⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u94 Z3216 94),Z7159,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨Z1800,(R (R Z5228 u84 84) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2527 113),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z810 u76 76),(R Z4872 u38 38),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1955,(R Z5542 u38 38),Z1955,Z1955⟩,⟨(R u49 Z2719 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,(R Z7669 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R (R Z4987 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2215,(R (R Z5798 u38 38) u106 106),Z2215,Z2215⟩,⟨(R u63 Z3019 63),(R Z6995 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4246 u84 84) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2369 u38 38),Z5915,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4741 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1826,(R Z5263 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2547 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,(R (R Z7283 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R Z966 u84 84),Z4897,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),Z5640,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7748 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R Z5006 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2244,(R (R Z5814 u38 38) u124 124),Z2244,Z2244⟩,⟨Z3093,(R (R Z7044 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z406,(R Z4525 u106 106),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2399 u106 106),(R Z6023 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3272 63),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4766 u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1852,(R (R Z5284 u38 38) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩,⟨⟨Z1142,(R (R Z4916 u12 12) u76 76),Z1142,Z1142⟩,⟨(R Z2056 u38 38),(R Z5733 u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2871,Z6850,Z2871,Z2871⟩,⟨Z3739,(R Z7777 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4074 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5832,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3163 127),Z7115,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R Z4602 u38 38),Z459,Z459⟩,⟨(R Z1760 u106 106),(R Z5161 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2479,Z6159,Z2479,Z2479⟩,⟨Z3325,(R (R Z7248 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4825,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R Z5466 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2670,(R Z6683 u118 118),Z2670,Z2670⟩,⟨Z3632,(R Z7645 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1235,(R (R (R Z4933 u12 12) u76 76) u84 84),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5753 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6879 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3793,(R (R Z7830 u104 104) u118 118),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,Z7839,(R u1 Z5 1)⟩,⟨Z1264,(R (R Z4955 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2139,(R (R Z5759 u38 38) u124 124),Z2139,Z2139⟩,⟨(R u113 Z2953 113),(R Z6891 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4088 u12 12) u38 38) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5027 u12 12) u38 38) u76 76) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2318,(R Z5838 u106 106),Z2318,Z2318⟩,⟨Z3177,Z7132,Z3177,Z3177⟩⟩,⟨⟨(R Z482 u12 12),Z4634,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1774,(R (R Z5176 u106 106) u124 124),Z1774,Z1774⟩,⟨(R Z2502 u104 104),(R (R (R Z6175 u18 18) u82 82) u85 85),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3352,(R (R Z7253 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4852 u106 106),Z758,Z758⟩,⟨Z1906,Z5496,Z1906,Z1906⟩,⟨(R Z2694 u124 124),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3641,Z7651,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1315 94),(R (R Z4974 u12 12) u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2155,Z5785,Z2155,Z2155⟩,⟨Z2990,(R Z6920 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4178,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5043 u12 12) u76 76),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2348,(R Z5864 u124 124),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7169,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4714 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1814,(R Z5236 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2533 113),(R (R Z6215 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4881 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5552 u38 38) u106 106),Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R (R Z6755 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3688,Z7679,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1371,(R (R (R Z4993 u12 12) u38 38) u76 76),Z1371,Z1371⟩,⟨Z2224,(R Z5803 u38 38),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R Z7015 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5062 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2382,Z5959,Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R (R (R Z7194 u18 18) u82 82) u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,(R (R Z4746 u12 12) u76 76),Z676,Z676⟩,⟨Z1831,(R Z5269 u84 84),Z1831,Z1831⟩,⟨(R (R Z2593 u82 82) u118 118),Z6411,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3522,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z980,(R (R (R Z4904 u12 12) u76 76) u84 84),Z980,Z980⟩,⟨Z2038,Z5712,Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6826,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z147,Z4018,Z147,Z147⟩,⟨Z1401,(R (R Z5011 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2253,(R Z5819 u106 106),Z2253,Z2253⟩,⟨Z3124,(R (R Z7049 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1712,(R Z5141 u106 106),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4775 u38 38) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R (R Z5294 u84 84) u106 106),Z1860,Z1860⟩,⟨Z2652,Z6591,Z2652,Z2652⟩,⟨Z3589,(R Z7429 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u88 Z1162 88),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R Z5741 u124 124),Z2096,Z2096⟩,⟨(R Z2884 u24 24),(R Z6863 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3758,(R Z7792 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R Z7848 u118 118),(R u1 Z12 1)⟩,⟨Z1282,(R (R Z4962 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2143,(R Z5766 u124 124),Z2143,Z2143⟩,⟨Z2961,(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4106 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1499 u85 85),(R (R Z5031 u12 12) u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2328,(R Z5844 u106 106),Z2328,Z2328⟩,⟨Z3198,(R Z7143 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z502,(R Z4654 u106 106),Z502,Z502⟩,⟨Z1787,Z5191,Z1787,Z1787⟩,⟨(R u49 Z2510 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R (R Z7257 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z766 15),Z4862,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z5515,Z1913,Z1913⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6729 u70 70) u118 118),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3647,Z7657,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1324,(R (R Z4978 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2162,(R Z5791 u38 38),Z2162,Z2162⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6974 u70 70),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4210 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1545 94),(R (R Z5047 u12 12) u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2354,(R Z5869 u124 124),Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4730 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1819,(R Z5254 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2538 113),(R (R Z6221 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z926,(R Z4885 u106 106),Z926,Z926⟩,⟨Z2015,(R Z5568 u106 106),Z2015,Z2015⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6759 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3692,Z7684,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1381,(R (R Z4998 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2236,(R Z5807 u38 38),Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R Z7031 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5066 u84 84) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2389,Z5991,Z2389,Z2389⟩,⟨(R u63 Z3265 63),(R (R (R Z7198 u18 18) u82 82) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4750 u12 12) u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1835,(R (R Z5275 u84 84) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2610 49),(R Z6467 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R (R Z4909 u12 12) u76 76),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2048,(R Z5717 u38 38),Z2048,Z2048⟩,⟨(R u127 Z2852 127),(R Z6841 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,Z7760,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4042 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1409,(R (R Z5015 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2263,Z5825,Z2263,Z2263⟩,⟨(R u63 Z3136 63),(R Z7070 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4570,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1736,Z5152,Z1736,Z1736⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6102 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4780 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),(R Z5298 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2656,(R Z6643 u104 104),Z2656,Z2656⟩,⟨Z3614,(R Z7433 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,Z5746,Z2108,Z2108⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6868 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3762,(R Z7822 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1287,(R (R Z4966 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2147,(R Z5771 u106 106),Z2147,Z2147⟩,⟨Z2976,(R (R (R Z6908 u18 18) u70 70) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4114 u12 12) u76 76) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1530 94),(R (R Z5035 u12 12) u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2338,(R (R Z5850 u106 106) u124 124),Z2338,Z2338⟩,⟨(R u94 Z3210 94),(R Z7155 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4666 u106 106) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1797,(R Z5224 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2524 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7262 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z788 79),(R Z4868 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1920,Z5537,Z1920,Z1920⟩,⟨(R u49 Z2705 49),Z6743,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3663,(R Z7665 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1333 94),(R (R Z4983 u12 12) u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2210,(R Z5795 u38 38),Z2210,Z2210⟩,⟨(R Z3016 u106 106),(R Z6978 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4230 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5051 u12 12) u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,Z5883,Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4738 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1823,(R Z5260 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2543 49),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R Z7280 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z963,Z4890,Z963,Z963⟩,⟨(R Z2024 u104 104),Z5585,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6763 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7734 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3974 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1390,(R (R (R Z5003 u12 12) u38 38) u76 76),Z1390,Z1390⟩,⟨Z2241,(R Z5811 u38 38),Z2241,Z2241⟩,⟨Z3087,(R (R Z7040 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z385 88),(R Z4506 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2396 u106 106),Z6011,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4761 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1846,(R (R Z5281 u38 38) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2624 113),Z6547,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,(R Z7336 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4913 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2052 u38 38),Z5728,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2862,(R Z6846 u118 118),Z2862,Z2862⟩,⟨Z3732,Z7765,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4062 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5019 u12 12) u76 76) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2273,Z5829,Z2273,Z2273⟩,⟨(R u127 Z3153 127),Z7112,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4593 u38 38) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1754,Z5156,Z1754,Z1754⟩,⟨Z2475,Z6147,Z2475,Z2475⟩,⟨Z3321,(R (R Z7235 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),(R Z4804 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R Z5309 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2666,(R Z6667 u118 118),Z2666,Z2666⟩,⟨Z3618,Z7568,Z3618,Z3618⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2125,(R Z5750 u124 124),Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6875,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3767,(R Z7826 u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1298,(R (R (R Z4970 u12 12) u38 38) u76 76),Z1298,Z1298⟩,⟨Z2151,Z5780,Z2151,Z2151⟩,⟨Z2981,(R (R (R Z6913 u18 18) u70 70) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R Z268 u22 22),Z4142,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2343,Z5857,Z2343,Z2343⟩,⟨(R u94 Z3219 94),Z7162,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4694,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,(R Z5231 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2528 113),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z7267 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4873 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5544 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2738 113),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R Z7670 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,(R (R Z4988 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2217,(R (R Z5799 u38 38) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R Z6996 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4250 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5055 u12 12) u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2372 u38 38),Z5931,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),(R (R (R Z7189 u18 18) u82 82) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4742 u12 12) u38 38) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,(R Z5265 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2549 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3512,(R (R Z7284 u18 18) u82 82),Z3512,Z3512⟩⟩,⟨⟨(R Z967 u84 84),(R Z4899 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5665 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R Z7749 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,(R (R Z5007 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2245,(R Z5815 u38 38),Z2245,Z2245⟩,⟨Z3094,(R (R Z7045 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z408 1),(R Z4526 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5105,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2400 u106 106),(R Z6031 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3273 63),(R (R Z7222 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4767,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1853,(R (R Z5285 u84 84) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R Z6563 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7341 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z4917 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,(R Z5734 u106 106),Z2083,Z2083⟩,⟨Z2873,Z6851,Z2873,Z2873⟩,⟨Z3741,(R Z7779 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4077 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z5023 u12 12) u38 38) u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5833 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3164 127),(R Z7116 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z466,(R Z4606 u38 38),Z466,Z466⟩,⟨Z1761,(R Z5165 u106 106),Z1761,Z1761⟩,⟨Z2492,(R Z6163 u118 118),Z2492,Z2492⟩,⟨Z3326,(R (R Z7249 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z4828,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R Z5473 u38 38),Z1899,Z1899⟩,⟨Z2671,Z6685,Z2671,Z2671⟩,⟨Z3633,Z7646,Z3633,Z3633⟩⟩,⟨⟨Z1236,(R (R (R Z4934 u12 12) u76 76) u84 84),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R Z5754 u38 38) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z6882,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3794,(R Z7831 u104 104),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,Z7843,(R u1 Z6 1)⟩,⟨Z1265,(R (R (R Z4957 u12 12) u38 38) u76 76),Z1265,Z1265⟩,⟨Z2140,(R Z5760 u38 38),Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R Z6895 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R (R Z4090 u12 12) u76 76),Z194,Z194⟩,⟨(R u94 Z1479 94),(R (R (R Z5028 u12 12) u38 38) u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2319,(R Z5839 u106 106),Z2319,Z2319⟩,⟨Z3182,Z7133,Z3182,Z3182⟩⟩,⟨⟨(R Z483 u12 12),Z4638,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1782,Z5184,Z1782,Z1782⟩,⟨Z2503,(R (R Z6182 u18 18) u82 82),Z2503,Z2503⟩,⟨Z3353,(R (R Z7254 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),Z4855,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1907,Z5499,Z1907,Z1907⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6715 u70 70),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3642,(R Z7653 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,(R (R Z4975 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2156,(R Z5786 u124 124),Z2156,Z2156⟩,⟨Z2991,(R Z6929 u70 70),Z2991,Z2991⟩⟩,⟨⟨Z300,(R Z4182 u124 124),Z300,Z300⟩,⟨(R u94 Z1542 94),(R (R Z5044 u12 12) u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2349,Z5865,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z7171,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4718,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1815,(R Z5243 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2534 113),(R (R Z6216 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z917,Z4882,Z917,Z917⟩,⟨Z1978,(R Z5558 u38 38),Z1978,Z1978⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6756 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3689,(R Z7680 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1375,(R (R Z4994 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2229,(R Z5804 u38 38),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R (R Z7019 u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,(R Z4442 u106 106),Z354,Z354⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5063 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2383,(R (R Z5962 u18 18) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7195 u18 18) u82 82) u85 85) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z682,(R (R Z4747 u12 12) u76 76),Z682,Z682⟩,⟨Z1832,(R (R Z5270 u84 84) u106 106),Z1832,Z1832⟩,⟨Z2594,Z6431,Z2594,Z2594⟩,⟨Z3524,(R (R Z7289 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z990,(R (R Z4906 u12 12) u76 76),Z990,Z990⟩,⟨Z2039,Z5713,Z2039,Z2039⟩,⟨(R u127 Z2847 127),(R Z6827 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z148,(R Z4022 u106 106),Z148,Z148⟩,⟨Z1403,(R (R (R Z5012 u12 12) u38 38) u76 76),Z1403,Z1403⟩,⟨Z2254,(R Z5820 u106 106),Z2254,Z2254⟩,⟨(R u63 Z3125 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4553 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1733 u38 38),Z5147,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4776 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1864,(R (R Z5295 u84 84) u106 106),Z1864,Z1864⟩,⟨Z2653,(R Z6595 u118 118),Z2653,Z2653⟩,⟨Z3591,(R Z7430 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z1174,(R (R (R Z4923 u12 12) u76 76) u84 84),Z1174,Z1174⟩,⟨Z2102,Z5742,Z2102,Z2102⟩,⟨(R Z2885 u24 24),(R Z6864 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3759,Z7795,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,Z7850,(R u1 Z18 1)⟩,⟨Z1283,(R (R Z4963 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2144,Z5767,Z2144,Z2144⟩,⟨Z2965,(R (R (R Z6904 u18 18) u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4109 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1527 94),(R (R Z5032 u12 12) u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2329,(R Z5847 u106 106),Z2329,Z2329⟩,⟨(R Z3200 u30 30),(R Z7152 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4658 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1788,(R Z5208 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2514 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z767 15),Z4863,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,Z5521,Z1917,Z1917⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6731 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3649,(R Z7658 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u94 Z1326 94),(R (R Z4979 u12 12) u76 76),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2189,(R Z5792 u38 38),Z2189,Z2189⟩,⟨(R Z3013 u124 124),(R (R Z6975 u70 70) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4214 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5048 u12 12) u76 76),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2355,Z5870,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4733 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,(R (R Z5256 u84 84) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2540 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4886 u106 106),Z941,Z941⟩,⟨Z2016,(R Z5569 u106 106),Z2016,Z2016⟩,⟨Z2806,(R (R Z6760 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3694,(R Z7685 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,(R (R Z4999 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2237,(R Z5808 u38 38),Z2237,Z2237⟩,⟨(R Z3068 u124 124),(R Z7035 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z368,(R Z4486 u106 106),Z368,Z368⟩,⟨(R u94 Z1645 94),(R Z5069 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2390,Z5995,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R (R Z7199 u18 18) u82 82) u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4751 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1836,(R Z5276 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2621 113),(R Z6486 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R Z7294 u85 85),Z3542,Z3542⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4910 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2049,(R (R Z5718 u38 38) u106 106),Z2049,Z2049⟩,⟨Z2855,Z6842,Z2855,Z2855⟩,⟨Z3727,(R Z7761 u118 118),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z164,Z4046,Z164,Z164⟩,⟨Z1412,(R (R Z5016 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2266 u12 12),(R Z5826 u124 124),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3140 63),(R Z7079 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4574,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1737 u38 38),Z5153,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6103 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R (R Z7232 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4781 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1869 u104 104),(R Z5303 u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2661,Z6655,Z2661,Z2661⟩,⟨Z3615,(R Z7483 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,Z5747,Z2109,Z2109⟩,⟨Z2912,Z6871,Z2912,Z2912⟩,⟨Z3763,(R Z7823 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1288,(R (R Z4967 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2148,(R (R Z5772 u106 106) u124 124),Z2148,Z2148⟩,⟨Z2977,(R (R (R (R Z6910 u18 18) u70 70) u82 82) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4118 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2339,(R Z5851 u106 106),Z2339,Z2339⟩,⟨(R u94 Z3213 94),(R Z7157 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4670 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1798,(R Z5225 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2525 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4869 u38 38) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,Z5539,Z1922,Z1922⟩,⟨(R u49 Z2706 49),(R Z6746 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R Z7667 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1338 u82 82),(R (R (R Z4984 u12 12) u76 76) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2212,(R (R Z5796 u38 38) u106 106),Z2212,Z2212⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6979 u70 70),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4238 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5052 u12 12) u76 76) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2364,Z5903,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4739 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1824,(R (R Z5261 u84 84) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2544 49),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z964 u84 84),Z4894,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5608 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6767,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7736,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1392,(R (R Z5004 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2242,(R (R Z5812 u38 38) u124 124),Z2242,Z2242⟩,⟨Z3091,(R (R Z7041 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z396 88),(R Z4518 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5088,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2397 u106 106),Z6015,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4762,Z710,Z710⟩,⟨Z1847,(R (R Z5282 u38 38) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6551,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,Z7338,Z3561,Z3561⟩⟩,⟨⟨Z1129,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2053 u38 38),(R Z5730 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2865,Z6847,Z2865,Z2865⟩,⟨Z3733,Z7767,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4066 u12 12) u76 76),Z174,Z174⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5020 u12 12) u76 76),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5830 u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3154 127),Z7113,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4594 u38 38) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1757,(R (R Z5158 u38 38) u106 106),Z1757,Z1757⟩,⟨Z2477,Z6151,Z2477,Z2477⟩,⟨Z3323,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),Z4814,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R (R Z5312 u84 84) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2667,Z6675,Z2667,Z2667⟩,⟨Z3619,Z7575,Z3619,Z3619⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2128,Z5751,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6876 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,(R Z7827 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,(R (R Z4971 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2152,(R Z5781 u124 124),Z2152,Z2152⟩,⟨Z2984,(R (R (R Z6914 u18 18) u70 70) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4146,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R (R (R Z5040 u12 12) u76 76) u106 106) u124 124),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2344,(R Z5858 u124 124),Z2344,Z2344⟩,⟨(R u94 Z3222 94),Z7163,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4697,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1809,(R Z5232 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2529 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7269 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4874 u38 38) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5546,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2743 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R (R Z7671 u104 104) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1364,(R (R (R Z4989 u12 12) u76 76) u124 124),Z1364,Z1364⟩,⟨Z2218,(R (R (R Z5800 u38 38) u106 106) u124 124),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R Z7000 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4370,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5056 u12 12) u76 76) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2376,Z5939,Z2376,Z2376⟩,⟨(R u127 Z3256 127),(R (R (R Z7190 u18 18) u82 82) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4743 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1828,(R (R Z5266 u84 84) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2569 113),Z6283,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3515,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z969,Z4900,Z969,Z969⟩,⟨Z2035,(R Z5708 u38 38),Z2035,Z2035⟩,⟨(R u127 Z2837 127),(R Z6822 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3708,(R Z7751 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,(R (R Z5008 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2247,(R (R Z5816 u38 38) u124 124),Z2247,Z2247⟩,⟨Z3095,(R (R (R Z7046 u18 18) u82 82) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z411 1),Z4538,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5114,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4770 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,(R Z5288 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7424 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z4918 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5735 u106 106),Z2084,Z2084⟩,⟨Z2876,Z6853,Z2876,Z2876⟩,⟨Z3745,(R Z7781 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4078 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1447,(R (R (R Z5024 u12 12) u38 38) u76 76),Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5834,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z476,(R Z4610 u38 38),Z476,Z476⟩,⟨(R Z1762 u106 106),(R Z5170 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2493,(R (R Z6170 u18 18) u82 82),Z2493,Z2493⟩,⟨Z3327,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z4849,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,(R Z5477 u38 38),Z1900,Z1900⟩,⟨Z2673,Z6691,Z2673,Z2673⟩,⟨Z3635,Z7647,Z3635,Z3635⟩⟩,⟨⟨Z1241,(R (R (R (R Z4935 u12 12) u76 76) u84 84) u124 124),Z1241,Z1241⟩,⟨(R Z2134 u106 106),(R Z5756 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6883 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3795,(R (R Z7832 u104 104) u118 118),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33264 ok33264)
