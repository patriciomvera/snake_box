import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s21474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92361929850904) (lf 90117) (lf 90117)) (node (lf 10920940896786848227336) (lf 1135043453861691436) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 100344827939109294114947084) (lf 630578717843881992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135043461982863572) (lf 990895278289027120) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7453250302387237781643) (lf 116553870311448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 1008926169741606964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433429) (lf 7674728314962298044424) (lf 7852433429) (lf 7852433429)) (node (lf 3457297) (lf 9003074058645175894072) (lf 3457297) (lf 3457297))) (node (node (lf 7748434236364146507923) (lf 9150449837458353291292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 981897974504865868) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 891789699013197836) (lf 68725987057749) (lf 68725987057749)) (lf 3375457)) (node (node (lf 121506572181645) (lf 9150593959243499175976) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357547602052) (lf 1062924286098661384) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 801731996492890150) (lf 15503777959) (lf 15503777959)) (lf 9297915697060171284496))) (node (node (node (lf 4630618117) (lf 113254932512792) (lf 4630618117) (lf 4630618117)) (node (lf 128655344099466) (lf 9298023799943902789678) (lf 128655344099466) (lf 128655344099466)) (node (lf 5436465169) (lf 7748299118475156291592) (lf 5436465169) (lf 5436465169)) (node (lf 8389615707) (lf 945870276460675120) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771370446980) (lf 981902372551442456) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299797) (lf 1008906378532192310) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098995421161226388) (lf 8707854069482969071624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309867) (lf 9002947960054632546364) (lf 3309867) (lf 3309867))) (node (node (lf 116558702747780) (lf 9298140883638609985564) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860085) (lf 1080983764853276748) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 6789167512429386874900) (lf 139103053766813) (lf 139103053766813)) (lf 3408241)) (node (node (lf 86441664369572614215221262) (lf 113254932578348) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436399625) (lf 882798991828877354) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930605) (lf 846770192460939306) (lf 68727060930605) (lf 68727060930605)) (lf 8855220860888101011472))) (node (node (node (lf 13355786375) (lf 1116988373152940056) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 9298167915131978907694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353681) (lf 6789167505832317108232) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549821) (lf 8117414167024857743410) (lf 16980549821) (lf 16980549821))) (node (node (lf 26939175837705) (lf 756690502795198492) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9298276008120105762874) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 765688909446594572) (lf 6510272537) (lf 6510272537)) (node (lf 3350935) (lf 8707800059272789360708) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 783718697629237288) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 8855446074954330406990) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305041) (lf 7748461254658811691028) (lf 15101305041) (lf 15101305041)) (lf 3416479)) (node (node (lf 6510092321) (lf 1008908577555300396) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 909834883244310596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722695761) (lf 8707709972986590625834) (lf 62129722695761) (lf 62129722695761)) (lf 7822284257551779889168))) (node (node (node (lf 92368171745412) (lf 1116992771199516696) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688721) (lf 954868679756480564) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 1062924286098276360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072817) (lf 882806689014251576) (lf 2072817) (lf 2072817))) (node (node (lf 936836693155233932) (lf 8264925057125391384604) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279119897) (lf 8265105220901695832128) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 8117396131735627300876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3342667) (lf 936859780147445834) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280084) (lf 864783492532666408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779502624) (lf 9298239994716249522262) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876069) (lf 7748515297854340235284) (lf 1876069) (lf 1876069)) (lf 864770297587499024)) (node (node (lf 88859811084653856798556166) (lf 1008919572671741996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 1062960569982378058) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 97863514603568) (lf 16309182643) (lf 16309182643)) (lf 8855401004873196158992)))) (node (node (node (node (lf 1106053) (lf 92364077334552) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 1008901980485484590) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 7305541231908302716936) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 891820483057057840) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217707533) (lf 131948912148504) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390700723) (lf 1117015860944044084) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135043605) (lf 8707745983091911983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293461) (lf 8117450201319434911804) (lf 3293461) (lf 3293461))) (node (node (lf 46732801155093) (lf 981870486714155036) (lf 46732801155093) (lf 46732801155093)) (node (lf 846779546229620890) (lf 963886874261880908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057693) (lf 8117477196528920117260) (lf 68725987057693) (lf 68725987057693)) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 864786790262095916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151012359) (lf 882782499154460684) (lf 56630151012359) (lf 56630151012359)) (node (lf 8121032745) (lf 1098969576328527910) (lf 8121032745) (lf 8121032745)) (lf 79169937834000))) (node (node (node (lf 1122437) (lf 123151745122328) (lf 1122437) (lf 1122437)) (node (lf 59926672416811) (lf 1116988373153185838) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965261) (lf 6272640657369000624136) (lf 7583965261) (lf 7583965261)) (node (lf 68727732084829) (lf 1098992666072973360) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5301985295) (lf 1135024762163740696) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 6789068428839538032652) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211569) (lf 9003074060844199149628) (lf 3211569) (lf 3211569))) (node (node (lf 14429642899) (lf 9150666010240467468316) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 1117015860944044108) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 882786895388868628) (lf 139103053717661) (lf 139103053717661)) (lf 3539313)) (node (node (lf 1269911) (lf 123151745187884) (lf 1269911) (lf 1269911)) (node (lf 663621) (lf 114355585286192) (lf 663621) (lf 663621)) (node (lf 110016824881924623630434348) (lf 93465468076074) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 864770297587728400))) (node (node (node (lf 13355901063) (lf 5100699672) (lf 13355901063) (lf 13355901063)) (node (lf 11745443982) (lf 864791188308672564) (lf 11745443982) (lf 11745443982)) (node (lf 1080987069898670224) (lf 7674611221371986198536) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104664527069) (lf 8707800049377184710706) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 82209907429036952849072136) (lf 85765396987932) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136309) (lf 1008911876090331200) (lf 66524279136309) (lf 66524279136309)) (node (lf 794709) (lf 882782497342357516) (lf 794709) (lf 794709)) (node (lf 3473729) (lf 990899677141106756) (lf 3473729) (lf 3473729))) (node (node (lf 12550643867) (lf 9150368779262130241576) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 8265123246295321624660) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 9002839851673342902292) (lf 942181) (lf 942181)) (lf 3383707)) (node (node (lf 12953329809) (lf 927847081589604396) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 107759119401023) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510992464) (lf 882798992432857130) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9150449830861283524624))) (node (node (node (lf 2885787659) (lf 1116994970222805016) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605713) (lf 1135012667535654964) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933397) (lf 7231952413996934955016) (lf 5704933397) (lf 5704933397)) (node (lf 2040033) (lf 891813888269008952) (lf 2040033) (lf 2040033))) (node (node (lf 1812111379) (lf 864776894657495068) (lf 1812111379) (lf 1812111379)) (node (lf 66524279021593) (lf 8265123235300205346880) (lf 66524279021593) (lf 66524279021593)) (node (lf 120960977617098) (lf 7231970430594467725324) (lf 120960977617098) (lf 120960977617098)) (node (lf 3408207) (lf 1062960569982451786) (lf 3408207) (lf 3408207))) (node (node (lf 86322065875085) (lf 9298023796645367906344) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 9298239996915272777818) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9002893894868871446548) (lf 7852630117) (lf 7852630117)) (lf 6198808649475800924176)) (node (node (lf 127005338443943) (lf 1080980466318344236) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688525) (lf 114356189388880) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528305913909) (lf 891813885987192880) (lf 66528305913909) (lf 66528305913909)) (lf 9298239956233342550032)))) (node (node (node (node (lf 1138823) (lf 1116985074618007576) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 8855256906177794457646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114363102445710) (lf 8707493781512778776584) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528306077753) (lf 990899676335603760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017453136196747268) (lf 981897974504865816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 1135043453861691444) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 8707754990291166740488) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490079) (lf 7674737350748855124028) (lf 3490079) (lf 3490079))) (node (node (lf 83418980840616371454885892) (lf 7822347314543632957468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816283967642) (lf 1117009263874179148) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725718491165) (lf 8117504218126684389388) (lf 68725718491165) (lf 68725718491165)) (lf 3228003)) (node (node (lf 8117414157133615890572) (lf 1008901980485435436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575395639430) (lf 76972794044428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 882796793409601574) (lf 7315742763) (lf 7315742763)) (lf 1116971880478507024))) (node (node (node (lf 13221601413) (lf 95661001654296) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 8855392014166615818286) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418129) (lf 7231871349203642138632) (lf 62127843418129) (lf 62127843418129)) (node (lf 68726792364093) (lf 1098999263142838320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892722831) (lf 1080987063388209176) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730988573316399126) (lf 864793388137316410) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430027926) (lf 8707529812508821061644) (lf 14430027926) (lf 14430027926)) (node (lf 3375413) (lf 9002902928456405270596) (lf 3375413) (lf 3375413))) (node (node (lf 963870385950048390) (lf 837761893560320040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 1135043453861691468) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703452) (lf 1098959680723877908) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3252619)) (node (node (lf 2214830105) (lf 864791188308672556) (lf 2214830105) (lf 2214830105)) (node (lf 565257) (lf 134148203995184) (lf 565257) (lf 565257)) (node (lf 131957302051044) (lf 7231952432688632627242) (lf 131957302051044) (lf 131957302051044)) (lf 1080943082922737680))) (node (node (node (lf 2751602697) (lf 131948911951896) (lf 2751602697) (lf 2751602697)) (node (lf 35737416622125) (lf 1116992771199516724) (lf 35737416622125) (lf 35737416622125)) (node (lf 102158438020455122562727954) (lf 828737101985349640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1139544861982818492) (lf 8117414170323392626744) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 114908697059465) (lf 954848888547016732) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 8265069192104676802624) (lf 31339772715033) (lf 31339772715033)) (node (lf 696345) (lf 76972793659404) (lf 696345) (lf 696345)) (node (lf 3178821) (lf 1098986069003403332) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 1008898681950601256) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9150666041026793046100) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 7674692292762348781588) (lf 1892581) (lf 1892581)) (lf 136347495456820)) (node (node (lf 417827) (lf 1116998268757737516) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 945864779774967878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577312604388730732592) (lf 936842187961401386) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1008885487811264528))) (node (node (node (lf 10403029131) (lf 954868679756480536) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 136347495530548) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135158341) (lf 8707691939896383438856) (lf 64327135158341) (lf 64327135158341)) (node (lf 1843393) (lf 8117504242315940200504) (lf 1843393) (lf 1843393))) (node (node (lf 10403094675) (lf 1116978477548339228) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8855446067257749012544) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 846753702739410956) (lf 1810525) (lf 1810525)) (node (lf 3227987) (lf 9003002015344788996178) (lf 3227987) (lf 3227987))) (node (node (lf 121506572230797) (lf 1134999473396219944) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 9298276029010826690656) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8117513229723985657876) (lf 15906676933) (lf 15906676933)) (lf 8855139796094808195088)) (node (node (lf 1035923583082487942) (lf 1117010363385823276) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 120953259155548) (lf 44535388872717) (lf 44535388872717)) (node (lf 112434528969722038816768052) (lf 990893079265738800) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 85765396856856)))) (node (node (node (node (lf 1089541) (lf 100059182366744) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 7896071250339426730030) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750412365) (lf 6789068426640514777096) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114361) (lf 936857579513495600) (lf 16712114361) (lf 16712114361))) (node (node (lf 702640716170477700) (lf 1008922871206674456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 8855301946572114755638) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 936823496263729160) (lf 134705007206549) (lf 134705007206549)) (node (lf 3424553) (lf 8117477222917199183932) (lf 3424553) (lf 3424553))) (node (node (lf 954848892909928580) (lf 9298113862040845713436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026781) (lf 1080981565829988428) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 9003074034455920082956) (lf 139103322218715) (lf 139103322218715)) (lf 3260781)) (node (node (lf 778273) (lf 100059182432300) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 936830092729516052) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 990883184466690086) (lf 15772246187) (lf 15772246187)) (lf 6862972500923845558288))) (node (node (node (lf 2617319431) (lf 954858784151683096) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 9150548926545760272430) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192721) (lf 747672311913824264) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020088513050138345532) (lf 6936804531906789441586) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 13892706439) (lf 1135039055815114776) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 1008908577555447866) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 765688905688498188) (lf 8120885333) (lf 8120885333)) (node (lf 3424567) (lf 8707773037675025088580) (lf 3424567) (lf 3424567))) (node (node (lf 3825410057) (lf 1008898681950535720) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 9150539936938691559502) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 7231952420594004721684) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 4362346521) (lf 1135007169977434156) (lf 4362346521) (lf 4362346521)) (node (lf 7047094281) (lf 882808887433527356) (lf 7047094281) (lf 7047094281)) (node (lf 7584211023) (lf 9002839863767970807850) (lf 7584211023) (lf 7584211023)) (lf 8855256889685120040976))) (node (node (node (lf 92918464454789) (lf 100060658843672) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189333009) (lf 1080966172666970164) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361361107) (lf 909801896485978120) (lf 133605361361107) (lf 133605361361107)) (node (lf 974959) (lf 7453367412465659838520) (lf 974959) (lf 974959))) (node (node (lf 114909770817673) (lf 1134992876326191132) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953542169) (lf 8265096213702441074752) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967193) (lf 6936804511016068513804) (lf 8120967193) (lf 8120967193)) (node (lf 3342661) (lf 8707854103567829532742) (lf 3342661) (lf 3342661))) (node (node (lf 33537050976269) (lf 7084369471799921393704) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 8855446079352376918102) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 9002857866071852417044) (lf 1925351) (lf 1925351)) (lf 79167790186512)) (node (node (lf 15302197380) (lf 123151745384492) (lf 15302197380) (lf 15302197380)) (node (lf 44535388921925) (lf 1098987168514957382) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679251) (lf 828760191729549360) (lf 7852679251) (lf 7852679251)) (lf 8855391997673941401616))) (node (node (node (lf 13624270987) (lf 1080969471201902616) (lf 13624270987) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 1080980466318344244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7852499029) (lf 846751503716155400) (lf 7852499029) (lf 7852499029)) (node (lf 3293449) (lf 9002956965054864048184) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 8855274910680699322396) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9298239982621621616704) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 8117450174931155845132) (lf 68725718605901) (lf 68725718605901)) (lf 3178845)) (node (node (lf 103914654638221) (lf 9298113868637915480104) (lf 103914654638221) (lf 103914654638221)) (node (lf 5704884293) (lf 882780300131205128) (lf 5704884293) (lf 5704884293)) (node (lf 1876165) (lf 1062930883168501780) (lf 1876165) (lf 1876165)) (lf 7084306408210998558736)) (node (node (lf 26940786663433) (lf 1117015860944044076) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 134148204068959) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028053) (lf 882808885621522480) (lf 139104933028053) (lf 139104933028053)) (lf 1008892084880637976))))) (node (node (node (node (node (lf 90119) (lf 92362466721816) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 819750793317351470) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 6789032397843495747592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117027414004498644) (lf 103361072824368) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1155085) (lf 117653516156952) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 1117012562409111604) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 7748515291257270468616) (lf 64327672045637) (lf 64327672045637)) (node (lf 3490065) (lf 7305793462074738245692) (lf 3490065) (lf 3490065))) (node (node (lf 1220629) (lf 9298023790048298139676) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1008919572671742028) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 8707754992490189996044) (lf 53332555767837) (lf 53332555767837)) (lf 3408225)) (node (node (lf 121508719730837) (lf 9150666016837537234984) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 1098953083654496264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 846767993437683750) (lf 8121098345) (lf 8121098345)) (lf 783705503087034384))) (node (node (node (lf 4630683653) (lf 116553870049304) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422538) (lf 963865983540887598) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192783) (lf 666607518621007880) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615675) (lf 990906273405468720) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571798148) (lf 1008923970718318616) (lf 85771571798148) (lf 85771571798148)) (node (lf 11363716799950966136882) (lf 1116992771199696950) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003002017000365523092) (lf 1062924286098735112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326251) (lf 990895279094595644) (lf 3326251) (lf 3326251))) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 1117012562409111628) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 7231889370199221420052) (lf 139103322218709) (lf 139103322218709)) (lf 3457393)) (node (node (lf 1319067) (lf 116553870114860) (lf 1319067) (lf 1319067)) (node (lf 860231) (lf 936842187357421610) (lf 860231) (lf 860231)) (node (lf 62129722466349) (lf 882798990016774186) (lf 62129722466349) (lf 62129722466349)) (lf 9150368766067990708240))) (node (node (node (lf 11208351879) (lf 1135002771930857496) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 9150666020136072118318) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430990) (lf 6936741458422261956616) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980484317) (lf 9002857882564526833714) (lf 16980484317) (lf 16980484317))) (node (node (lf 44531361882121) (lf 6862945485923151052828) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 927847081589702720) (lf 35737953558581) (lf 35737953558581)) (node (lf 991319) (lf 8707628891700623392780) (lf 991319) (lf 991319)) (node (lf 3375425) (lf 8117513256112264724548) (lf 3375425) (lf 3375425))) (node (node (lf 6107389979) (lf 7084333443002902364200) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 8043744303011894837332) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890896033) (lf 8117396136133673811988) (lf 123709890896033) (lf 123709890896033)) (lf 3441021)) (node (node (lf 10805813393) (lf 1116994970222805036) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 936856481008582724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722695729) (lf 9002857878166480322602) (lf 62129722695729) (lf 62129722695729)) (lf 7896071233846752313360))) (node (node (node (lf 92368641532038) (lf 1135007169977434136) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416605737) (lf 1008911876090232884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1098953083654111240) (lf 1744981) (lf 1744981)) (node (lf 2072801) (lf 8707746009480191049784) (lf 2072801) (lf 2072801))) (node (node (lf 936836693155233928) (lf 8855220867485170778140) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953443865) (lf 8855401031261475225664) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 828739304229896204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391821) (lf 8707800062571324244042) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663781805736280076) (lf 8265006128515753967656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238511067168) (lf 9298276023513268551766) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315726437) (lf 8117450179329202356244) (lf 7315726437) (lf 7315726437)) (lf 79169937670160)) (node (node (lf 88859811120685952352403462) (lf 1080977167783411756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 1098989367538212938) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1062947375842476080) (lf 2007157) (lf 2007157)) (lf 8265123208911926280208)))) (node (node (node (node (lf 1138821) (lf 954855485616750616) (lf 1138821) (lf 1138821)) (node (lf 101166412513416) (lf 1080959575597154350) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 7453115184498247565320) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 909834881834975280) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 136347495530520) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053122240658) (lf 1135030259721961524) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510330785989) (lf 9002893888271801679880) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326229) (lf 882808888037507132) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 1008892084881031196) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366643826858) (lf 981901273039798348) (lf 103366643826858) (lf 103366643826858)) (node (lf 68725718556749) (lf 909804097522712588) (lf 68725718556749) (lf 68725718556749)) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 95662612267052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 909804096918732812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 801732000116785190) (lf 1925227) (lf 1925227)) (lf 954842291477250064))) (node (node (node (lf 13221568645) (lf 131948911886360) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 1135002771931103278) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436448785) (lf 747672308155727880) (lf 5436448785) (lf 5436448785)) (node (lf 68727329366109) (lf 990907372917112880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956875) (lf 1008926169741606936) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 9150539923744552026166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430126278) (lf 6936642381429482881036) (lf 14430126278) (lf 14430126278)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))) (node (node (lf 12282159239) (lf 9298239962830412316700) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 1135030259721961548) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520916) (lf 990873288056373268) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3178869)) (node (node (lf 1269903) (lf 131948911951916) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 115455096930352) (lf 7047094341) (lf 7047094341)) (node (lf 110016824868412175078228012) (lf 1062942977795948586) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 79169937899536))) (node (node (node (lf 13356032135) (lf 116553870114840) (lf 13356032135) (lf 13356032135)) (node (lf 11745411214) (lf 954863182198259764) (lf 11745411214) (lf 11745411214)) (node (lf 1080987069898670224) (lf 765686710423339016) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104664527037) (lf 9002947954557074407474) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 82209907429036952849055752) (lf 837755296490553372) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737953558569) (lf 1080969471202000960) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967253) (lf 909804095509233676) (lf 8120967253) (lf 8120967253)) (node (lf 3506497) (lf 8707854102468317904964) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 9297942731852075089960) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 8855446078252865290324) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 7231970434992514236436) (lf 876647) (lf 876647)) (lf 3473791)) (node (node (lf 15100813457) (lf 954868679756480556) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 107759119622212) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992432) (lf 8707746001783609655338) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 927820693310636048))) (node (node (node (lf 5033271307) (lf 1135009369000722456) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446957) (lf 119852807847988) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995625029) (lf 7305739390291907379208) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040001) (lf 7674755362948341383224) (lf 2040001) (lf 2040001))) (node (node (lf 3422724115) (lf 85767007666204) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 8855419045659984740416) (lf 106115288719529) (lf 106115288719529)) (node (lf 120960977617050) (lf 7305757406889440149516) (lf 120960977617050) (lf 120960977617050)) (node (lf 3457359) (lf 9003074068540780544074) (lf 3457359) (lf 3457359))) (node (node (lf 103914386186389) (lf 954855485617045544) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 9298276025712291807322) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 891794097059708948) (lf 7315693637) (lf 7315693637)) (lf 702640709660016656)) (node (node (lf 100616656707719) (lf 1117009263874179116) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710733) (lf 1062963868517261392) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 909828284765110320) (lf 68727329169461) (lf 68727329169461)) (lf 9298275985030361579536)))) (node (node (node (node (lf 1204359) (lf 1134999473395925016) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 9150404811357684154414) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813011087502) (lf 9002641686692668473352) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121131065) (lf 107759119401008) (lf 8121131065) (lf 8121131065))) (node (node (lf 81000834017453136398098436) (lf 1008919572671741976) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864371) (lf 864791189114060854) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319253) (lf 9002902895471056437256) (lf 134704470319253) (lf 134704470319253)) (node (lf 3162407) (lf 8117459208518689669180) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 8265069172313467502620) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 1135023662652096588) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983244) (lf 8707800028486463782924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3260771)) (node (node (lf 270363) (lf 1080959575597105196) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 1098955282677751820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 9002893904764476096550) (lf 7181262891) (lf 7181262891)) (lf 1134986279256424464))) (node (node (node (lf 1220741) (lf 819750793317302296) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 9150539919346505515054) (lf 59927477755949) (lf 59927477755949)) (node (lf 7584096337) (lf 7453232278088559411208) (lf 7584096337) (lf 7584096337)) (node (lf 14020088513050675347548) (lf 129749620686896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745222795) (lf 1117015860944044056) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 7822284280641524072506) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211594469526) (lf 9002677717688710758412) (lf 118211594469526) (lf 118211594469526)) (node (lf 3391797) (lf 7674755369545411149892) (lf 3391797) (lf 3391797))) (node (node (lf 31337759285257) (lf 864783491727196200) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 8043735292514105196622) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 6936777493816350752788) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3408249)) (node (node (lf 4362346525) (lf 963870381587218476) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 936846585403932722) (lf 7046995977) (lf 7046995977)) (node (lf 138554573168874) (lf 7674674290458467172394) (lf 138554573168874) (lf 138554573168874)) (lf 1116971880478572560))) (node (node (node (lf 2751668233) (lf 136347495333912) (lf 2751668233) (lf 2751668233)) (node (lf 26941189365777) (lf 1135007169977434164) (lf 26941189365777) (lf 26941189365777)) (node (lf 120410953392339) (lf 846751500763267080) (lf 120410953392339) (lf 120410953392339)) (node (lf 1007735) (lf 8707709980683172020280) (lf 1007735) (lf 1007735))) (node (node (lf 88520417976457) (lf 1008892084880769052) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 8855365002464456196160) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120868889) (lf 1062926485121531916) (lf 8120868889) (lf 8120868889)) (node (lf 3227973) (lf 9003074065242245660740) (lf 3227973) (lf 3227973))) (node (node (lf 14698111115) (lf 1080956277062271016) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 9298239993616737894484) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8117414150532183326740) (lf 1925349) (lf 1925349)) (lf 136352529055796)) (node (node (lf 15369314437) (lf 1135012667535654956) (lf 15369314437) (lf 15369314437)) (node (lf 1053955576127045770) (lf 990900776048754758) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177937) (lf 8707800044979138199594) (lf 16175177937) (lf 16175177937)) (lf 1080943082922934288))) (node (node (node (lf 11476770955) (lf 963875879145439256) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 138546787221556) (lf 62125695639569) (lf 62125695639569)) (node (lf 46734814781461) (lf 7231970428395444469768) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 936849884542795832) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1134992876326256668) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 9150593972437638709312) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817037) (lf 8707709956493916209164) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277139) (lf 1099008059235991656) (lf 3277139) (lf 3277139))) (node (node (lf 121508719730843) (lf 8265096200508301541416) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 9002956945263654748180) (lf 1941733) (lf 1941733)) (lf 756683905188560912)) (node (node (lf 1035927981128999046) (lf 1135024762163740716) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59929625501773) (lf 1062970465587028060) (lf 59929625501773) (lf 59929625501773)) (node (lf 112434676543674628493180980) (lf 101162049536048) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 864776894657298456)))) (node (node (node (node (lf 1409359877) (lf 102258474057752) (lf 1409359877) (lf 1409359877)) (node (lf 102266259726474) (lf 8265006131814288850990) (lf 102266259726474) (lf 102266259726474)) (node (lf 62127843434573) (lf 6936642379230459625480) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712106168) (lf 108858631045168) (lf 16712106168) (lf 16712106168))) (node (node (lf 702640716170477700) (lf 1080980466318344216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 9150449851752004452406) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 8707800026287440527368) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162411) (lf 8707773033276978577468) (lf 3162411) (lf 3162411))) (node (node (lf 116558702747794) (lf 8265105201110486532124) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311931) (lf 1117010363385823308) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 747678905225494548) (lf 123709890977949) (lf 123709890977949)) (lf 3342701)) (node (node (lf 221207) (lf 102258474123308) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 990873288258060308) (lf 4765294601) (lf 4765294601)) (node (lf 129758144315562) (lf 1062940778773151782) (lf 129758144315562) (lf 129758144315562)) (lf 7084333429808762830864))) (node (node (node (lf 9597689991) (lf 963865983540641816) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 8265123225404600696878) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8707610875103090622472) (lf 132506252353743) (lf 132506252353743)) (node (lf 14020088509751603462204) (lf 7674674294856513683506) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 13892968591) (lf 1135043453861691416) (lf 13892968591) (lf 13892968591)) (node (lf 101167352135830) (lf 1135009369000869946) (lf 101167352135830) (lf 101167352135830)) (node (lf 5839167513) (lf 6936741460621285212172) (lf 5839167513) (lf 5839167513)) (node (lf 3506487) (lf 9002920942854914785348) (lf 3506487) (lf 3506487))) (node (node (lf 1946378259) (lf 1080956277062205480) (lf 1946378259) (lf 1946378259)) (node (lf 68723570745373) (lf 9298113889528636407886) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 7305739396888977145876) (lf 778319) (lf 778319)) (lf 3219847)) (node (node (lf 6509830169) (lf 864793387331960876) (lf 6509830169) (lf 6509830169)) (node (lf 860169) (lf 936852082962071612) (lf 860169) (lf 860169)) (node (lf 7584210991) (lf 7231970447087142141994) (lf 7584210991) (lf 7584210991)) (lf 9150404794865009737744))) (node (node (node (lf 756683911430455428) (lf 954863182198259736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688745) (lf 1116994970222805044) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056162730178) (lf 936823494652854280) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 909407) (lf 7674728341350577111096) (lf 909407) (lf 909407))) (node (node (lf 720655664502898824) (lf 783712100559470620) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 8855392024062220468288) (lf 66524816023605) (lf 66524816023605)) (node (lf 991257) (lf 7231952416195958210572) (lf 991257) (lf 991257)) (node (lf 3162443) (lf 1062958370959196230) (lf 3162443) (lf 3162443))) (node (node (lf 51129237020685) (lf 9150404808059149271080) (lf 51129237020685) (lf 51129237020685)) (node (lf 96716463925156082222497824) (lf 9150593984532266614870) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 7305793440084505690132) (lf 1990887) (lf 1990887)) (lf 783705503086870544)) (node (node (lf 1867908) (lf 131948912148524) (lf 1867908) (lf 1867908)) (node (lf 51132727140427) (lf 936859779543466058) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679219) (lf 846774590507466800) (lf 7852679219) (lf 7852679219)) (lf 9150539902853831098384))) (node (node (node (lf 11476885643) (lf 1116998268757737496) (lf 11476885643) (lf 11476885643)) (node (lf 91882494649641645356941328) (lf 1135023662652096564) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6241820693) (lf 8707709954294892953608) (lf 6241820693) (lf 6241820693)) (node (lf 3244301) (lf 8707854095871248138296) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 864776895462899740) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 9298276011418640646208) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398229021) (lf 882782499758440460) (lf 51133398229021) (lf 51133398229021)) (lf 3244381)) (node (node (lf 121506840682637) (lf 8265105207707556298792) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 936823495659749384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1098959680724336660) (lf 7047274567) (lf 7047274567)) (lf 756683907336044560)) (node (node (lf 57727649128487) (lf 1135030259721961516) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 1099008059235991647) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641205973) (lf 909830483788398640) (lf 136905641205973) (lf 136905641205973)) (lf 1080949679992307736))))) (node (node (node (node (node (lf 155659) (lf 819747494782369816) (lf 155659) (lf 155659)) (node (lf 11342766217) (lf 864786790262145070) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 6936606350433440595976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 1062952873400696880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 24740957921293) (lf 119852807847960) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 1135026961187029044) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 8117450172732132589576) (lf 51132995510293) (lf 51132995510293)) (node (lf 3522833) (lf 7453367414664683094076) (lf 3522833) (lf 3522833))) (node (node (lf 29139004497941) (lf 954848888547278876) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 1080977167783411788) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 9002902897670079692812) (lf 68725987057741) (lf 68725987057741)) (lf 3440993)) (node (node (lf 121508719730829) (lf 9298239969427482083368) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 765688908842614796) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 882796790993518630) (lf 66528037642281) (lf 66528037642281)) (lf 79168327221264))) (node (node (node (lf 9463472261) (lf 117653515894808) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 1008901980485681198) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434513) (lf 8707529810309797806088) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255135803) (lf 114356189265968) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1080981565829988376) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1135007169977614390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 1098953083654569992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3457325) (lf 8707854098070271393852) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 9150593952646429409308) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 1135026961187029068) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 828743699055116308) (lf 123709890928797) (lf 123709890928797)) (lf 3482023)) (node (node (lf 1319063) (lf 117653515960364) (lf 1319063) (lf 1319063)) (node (lf 581641) (lf 107758515421232) (lf 581641) (lf 581641)) (node (lf 68726792233005) (lf 936842186350526506) (lf 68726792233005) (lf 68726792233005)) (lf 9297942718657935556624))) (node (node (node (lf 13355835527) (lf 100059182432280) (lf 13355835527) (lf 13355835527)) (node (lf 96218677297294) (lf 9298239972726016966702) (lf 96218677297294) (lf 96218677297294)) (node (lf 123159329751184) (lf 7231889363602151653384) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980484285) (lf 882803390479368242) (lf 16980484285) (lf 16980484285))) (node (node (lf 26940249612297) (lf 8855193845887406506012) (lf 26940249612297) (lf 26940249612297)) (node (lf 31339772813353) (lf 963875879145537600) (lf 31339772813353) (lf 31339772813353)) (node (lf 712729) (lf 828739301008605196) (lf 712729) (lf 712729)) (node (lf 3408193) (lf 945863680867319876) (lf 3408193) (lf 3408193))) (node (node (lf 10537361555) (lf 8264925063722461151272) (lf 10537361555) (lf 10537361555)) (node (lf 105565801365660) (lf 8265105231896812109908) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709823778976) (lf 828743702276407316) (lf 123709823778976) (lf 123709823778976)) (lf 3473789)) (node (node (lf 12953329821) (lf 1135009369000722476) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 945863680263340100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722499121) (lf 7305793452179133595690) (lf 62129722499121) (lf 62129722499121)) (lf 8265006115321614434320))) (node (node (node (lf 92368641532036) (lf 864793387331960856) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941055115281) (lf 1080969471201902644) (lf 26941055115281) (lf 26941055115281)) (node (lf 5704933445) (lf 801715507442368520) (lf 5704933445) (lf 5704933445)) (node (lf 2072769) (lf 9002893914660080746552) (lf 2072769) (lf 2072769))) (node (node (lf 936836693155217544) (lf 9150368772665060474908) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023593) (lf 9150548936441364922432) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 8707691942095406694412) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457357) (lf 990902975675990090) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663780156267462668) (lf 8855301938875533361192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559225) (lf 8855446081551400173658) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 882786897804951572) (lf 7852597349) (lf 7852597349)) (lf 1080943082922508304)) (node (node (lf 100617059377319) (lf 963886874261880876) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 945870277333106768) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 846777889042399280) (lf 68727597867093) (lf 68727597867093)) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204357) (lf 1008898681950502936) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1116988373152989230) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 8117197971152999383048) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 936856480001851440) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 138546787221528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133053390676114) (lf 1117024657037197364) (lf 133053390676114) (lf 133053390676114)) (node (lf 134705007206611) (lf 7674737322161552801800) (lf 134705007206611) (lf 134705007206611)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773))) (node (node (lf 83418980732527781374738436) (lf 1116978477548535836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103366643826842) (lf 1008922871206674508) (lf 103366643826842) (lf 103366643826842)) (node (lf 51132995575837) (lf 8707773006888699510796) (lf 51132995575837) (lf 51132995575837)) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 927837185984806956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583311200390) (lf 936825694683004940) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 846767996390572070) (lf 7449976939) (lf 7449976939)) (lf 1008885487811002384))) (node (node (node (lf 10000375941) (lf 136347495268376) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723179) (lf 7822347324439237607470) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192781) (lf 6567788562548890320904) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329366077) (lf 1098993765584617520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731956871) (lf 1117012562409111576) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 8855446061760190873654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211594469526) (lf 7231790286609372577804) (lf 118211594469526) (lf 118211594469526)) (node (lf 3162419) (lf 891820485338775620) (lf 3162419) (lf 3162419))) (node (node (lf 14429642887) (lf 783718697226567720) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 1117024657037197388) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008927827197329564) (lf 81370840170516) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3277173)) (node (node (lf 1237135) (lf 136347495333932) (lf 1237135) (lf 1237135)) (node (lf 5436383241) (lf 120952655151152) (lf 5436383241) (lf 5436383241)) (node (lf 110016824881924623227781164) (lf 7674647268860702900266) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 954842291477315600))) (node (node (node (lf 22541666230281) (lf 117653515960344) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218677297294) (lf 1008906378532012084) (lf 96218677297294) (lf 96218677297294)) (node (lf 131956429430928) (lf 8707628889501600137224) (lf 131956429430928) (lf 131956429430928)) (node (lf 139104664395965) (lf 1098976173398753330) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 79724190736521) (lf 864776894657429532) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 1116998268757835840) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 936825693676109836) (lf 6510256153) (lf 6510256153)) (node (lf 3522881) (lf 9003002007648207601732) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 837761893560385576) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550108) (lf 9150593983432754987092) (lf 138551351550108) (lf 138551351550108)) (node (lf 942187) (lf 7305757411287486660628) (lf 942187) (lf 942187)) (lf 136352529055768)) (node (node (lf 319523) (lf 1008911876090232876) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1062957271447494724) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577312605488510795824) (lf 9002893906963499352106) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 954842291477512208))) (node (node (node (lf 5033517067) (lf 105558217064472) (lf 5033517067) (lf 5033517067)) (node (lf 62125695672337) (lf 123151745384500) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327672045651) (lf 7674674271766769500168) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974497) (lf 8117477220718175928376) (lf 1974497) (lf 1974497))) (node (node (lf 5570207763) (lf 954848888547082268) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297257) (lf 9150566950839874437184) (lf 136901614297257) (lf 136901614297257)) (node (lf 120960977551514) (lf 7453331359479384997900) (lf 120960977551514) (lf 120960977551514)) (node (lf 3490127) (lf 8707854109065387671632) (lf 3490127) (lf 3490127))) (node (node (lf 121506572230805) (lf 1080956277062467624) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 9150666047623862812768) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8707773011286746021908) (lf 7852564549) (lf 7852564549)) (lf 6420169578360718196752)) (node (node (lf 127005875314855) (lf 1135023662652096556) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140421) (lf 1098992666073096272) (lf 51132727140421) (lf 51132727140421)) (node (lf 112434676557187077582389332) (lf 936849882931986480) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 85764859985944)))) (node (node (node (node (lf 1204363) (lf 95660598984728) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 8855274920576303972398) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 6124985639985762959368) (lf 1712209) (lf 1712209)) (node (lf 8121032761) (lf 1062957271447273520) (lf 8121032761) (lf 8121032761))) (node (node (lf 86321394720907) (lf 1080977167783411736) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834773) (lf 7822284278442500816950) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 909801898499457032) (lf 134705007206597) (lf 134705007206597)) (node (lf 3211559) (lf 891816087292264508) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 8265096193911231774748) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026805) (lf 981902372551442508) (lf 35738222026805) (lf 35738222026805)) (node (lf 105180088500219139439820828) (lf 8707854071681992327180) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3178861)) (node (node (lf 270359) (lf 1116988373152940076) (lf 270359) (lf 270359)) (node (lf 5436399685) (lf 81370236190740) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 891803992664358950) (lf 15906726091) (lf 15906726091)) (lf 783705503489703952))) (node (node (node (lf 13221666949) (lf 864786790262095896) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 8265105211006091182126) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223377) (lf 7748380183268449107976) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050675347516) (lf 134148204068912) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13892706443) (lf 1135030259721961496) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 8855301948771138011194) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 747674507178983436) (lf 6510272597) (lf 6510272597)) (node (lf 3424565) (lf 8117477227315245695044) (lf 3424565) (lf 3424565))) (node (node (lf 1677893641) (lf 92364077367336) (lf 1677893641) (lf 1677893641)) (node (lf 33538661785629) (lf 8265096221399022469198) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 7674647256766074994708) (lf 794719) (lf 794719)) (lf 3449251)) (node (node (lf 6509830173) (lf 1008906378532012076) (lf 6509830173) (lf 6509830173)) (node (lf 860241) (lf 882806688410271800) (lf 860241) (lf 860241)) (node (lf 138554371817700) (lf 8117396148228301717546) (lf 138554371817700) (lf 138554371817700)) (lf 1134986279256490000))) (node (node (node (lf 79790579942186610048679940) (lf 138546787024920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688749) (lf 864793387331960884) (lf 62125695688749) (lf 62125695688749)) (node (lf 133605092925651) (lf 882780298319101960) (lf 133605092925651) (lf 133605092925651)) (node (lf 1007727) (lf 9002857885863061717048) (lf 1007727) (lf 1007727))) (node (node (lf 114908697043081) (lf 1080949679992438812) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 9150512907644345892928) (lf 66524279136281) (lf 66524279136281)) (node (lf 991329) (lf 6789203536828359393292) (lf 991329) (lf 991329)) (node (lf 3260741) (lf 936857581124190278) (lf 3260741) (lf 3260741))) (node (node (lf 14698373275) (lf 1116985074618105896) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 8265123247394833252438) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 846758100785922068) (lf 1990885) (lf 1990885)) (lf 1008926169741606947)) (node (node (lf 1376388) (lf 113254932774956) (lf 1376388) (lf 1376388)) (node (lf 1053962173196812426) (lf 108858631249990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175169744) (lf 1062942977796407338) (lf 16175169744) (lf 16175169744)) (lf 7822347307946563190800))) (node (node (node (lf 13624254603) (lf 981890277923356696) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 1080977167783411764) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135158293) (lf 7674692286165279014920) (lf 64327135158293) (lf 64327135158293)) (node (lf 3285391) (lf 8707800052675719594040) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780456) (lf 9298167925027583557696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 7453367388276404027404) (lf 68725987057755) (lf 68725987057755)) (lf 3391835)) (node (node (lf 88521223348365) (lf 8855392010868080934952) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 630578720997998600) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8707854076080038838292) (lf 16443547845) (lf 16443547845)) (lf 6420223621556246741008)) (node (node (lf 1035927981531652230) (lf 1008926169741606956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132727140365) (lf 1098999263142862940) (lf 51132727140365) (lf 51132727140365)) (node (lf 112434676557187076642734132) (lf 1062950674377408560) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 85767007469592)))) (node (node (node (node (lf 4630585349) (lf 105557411594264) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124075) (lf 8855301942174068244526) (lf 128655344124075) (lf 128655344124075)) (node (lf 6510223439) (lf 7231790284410349322248) (lf 6510223439) (lf 6510223439)) (node (lf 8389615731) (lf 936859778536783920) (lf 8389615731) (lf 8389615731))) (node (node (lf 79174300680324) (lf 1117009263874179096) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524332597) (lf 9298023804341949300790) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 9002956938666584981512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195179) (lf 936852083566051388) (lf 3195179) (lf 3195179))) (node (node (lf 116558232961156) (lf 9150548916650155622428) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064504365) (lf 1135024762163740748) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 7231871355800711905300) (lf 139103053766869) (lf 139103053766869)) (lf 3285391)) (node (node (lf 221199) (lf 105557411659820) (lf 221199) (lf 221199)) (node (lf 663623) (lf 81370840555540) (lf 663623) (lf 663623)) (node (lf 1941613) (lf 1098969576328986662) (lf 1941613) (lf 1941613)) (lf 7895990169053459496976))) (node (node (node (lf 10134560903) (lf 1008901980485435416) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 8855446057362144362542) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 9002758780282980319240) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549869) (lf 8707691962986127622194) (lf 16980549869) (lf 16980549869))) (node (node (lf 1187857) (lf 756690502258327580) (lf 1187857) (lf 1187857)) (node (lf 101167352037526) (lf 9298122885732774887482) (lf 101167352037526) (lf 101167352037526)) (node (lf 794711) (lf 7231889365801174908940) (lf 794711) (lf 794711)) (node (lf 3359035) (lf 8117504248913009967172) (lf 3359035) (lf 3359035))) (node (node (lf 1946378251) (lf 1116985074618040360) (lf 1946378251) (lf 1946378251)) (node (lf 106115557187741) (lf 8265105228598277226574) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 7453313349478921994260) (lf 1843297) (lf 1843297)) (lf 3375485)) (node (node (lf 4362346513) (lf 102259682132012) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 990895278490615868) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7674692304856976687146) (lf 7449731119) (lf 7449731119)) (lf 8855274904083629555728))) (node (node (node (lf 79174032212100) (lf 1008906378532012056) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622097) (lf 105558217064500) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 945830694041813000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093861976347205419070) (lf 7748515317645549535288) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 7674566190327676371080) (lf 7084333436405832597532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638497305) (lf 9150539929242110165056) (lf 31339638497305) (lf 31339638497305)) (node (lf 1794139) (lf 7453313345080875483148) (lf 1794139) (lf 1794139)) (node (lf 3244363) (lf 1098987168515031110) (lf 3244363) (lf 3244363))) (node (node (lf 51131384569877) (lf 7084387486198430908456) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568176) (lf 9298167937122211463254) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 7453367392674450538516) (lf 1990891) (lf 1990891)) (lf 79168327057424)) (node (node (lf 1368103) (lf 136347495530540) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 990902975072010314) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662547) (lf 882803388063301680) (lf 16443662547) (lf 16443662547)) (lf 9298113855443775946768))) (node (node (node (lf 13624369291) (lf 1135012667535654936) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1008923970718318644) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 7305793433487435923464) (lf 7852433477) (lf 7852433477)) (node (lf 3260685) (lf 9003002001051137835064) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 8265006121918684200988) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 954876376337989708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 8707745985290935238668) (lf 68725718605853) (lf 68725718605853)) (lf 3277149)) (node (node (lf 121508719763613) (lf 9150548923247225389096) (lf 121508719763613) (lf 121508719763613)) (node (lf 125358554259650) (lf 990866691188293640) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 9003074038853966594068) (lf 7047274535) (lf 7047274535)) (lf 8855193839290336739344)) (node (node (lf 57727112241161) (lf 1117024657037197356) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 6124949611188743929864) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513108) (lf 936852081955274800) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1116978477548142616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864783491727163416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 95662612316206) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 7231754255613330292744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982748884) (lf 1098981670956531760) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 42333143965709) (lf 123151745384472) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266796662930) (lf 1080987063388209204) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327672045589) (lf 882780300735184904) (lf 64327672045589) (lf 64327672045589)) (node (lf 3277077) (lf 7674728343549600366652) (lf 3277077) (lf 3277077))) (node (node (lf 46731190542357) (lf 963856087936237596) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 1117005965339246668) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 7674755338759085572108) (lf 53332555702301) (lf 53332555702301)) (lf 3473761)) (node (node (lf 6936696433977169445004) (lf 95661001654316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5839118407) (lf 846753702135431180) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 91266444820518) (lf 7584161833) (lf 7584161833)) (lf 864770297587662864))) (node (node (node (lf 10000343173) (lf 119852807585816) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1080959575597350958) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 9002677715489687502856) (lf 6510223437) (lf 6510223437)) (node (lf 2072701) (lf 1062963868517138480) (lf 2072701) (lf 2072701))) (node (node (lf 5301739535) (lf 1117010363385823256) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 8265069186607118663734) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1761367) (lf 666609713886167052) (lf 1761367) (lf 1761367)) (node (lf 3359023) (lf 1062952873401057340) (lf 3359023) (lf 3359023))) (node (node (lf 12282159251) (lf 9298167905236374257692) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 1080987063388209228) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 846758097833033748) (lf 139103322218653) (lf 139103322218653)) (lf 3506545)) (node (node (lf 1319055) (lf 119852807651372) (lf 1319055) (lf 1319055)) (node (lf 7047012361) (lf 111057050353712) (lf 7047012361) (lf 7047012361)) (node (lf 110016382146554406048989228) (lf 990885382684278826) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 819734300642934800))) (node (node (node (lf 11208417415) (lf 105557411659800) (lf 11208417415) (lf 11208417415)) (node (lf 11745444006) (lf 9298276001523035996206) (lf 11745444006) (lf 11745444006)) (node (lf 131955422773392) (lf 7305676339897124077576) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980353213) (lf 9002893911361545863218) (lf 16980353213) (lf 16980353213))) (node (node (lf 82209907429036952849072140) (lf 783712100156801052) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772813337) (lf 981890277923455040) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885273) (lf 846753699786522636) (lf 8120885273) (lf 8120885273)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961))) (node (node (lf 10537361547) (lf 8855220874082240544808) (lf 10537361547) (lf 10537361547)) (node (lf 138551351550138) (lf 9150548947436481200212) (lf 138551351550138) (lf 138551351550138)) (node (lf 876645) (lf 8707691946493453205524) (lf 876645) (lf 876645)) (lf 3506557)) (node (node (lf 15100813469) (lf 105558217064492) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 990899676537126980) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129454063665) (lf 7674728333653995716650) (lf 62129454063665) (lf 62129454063665)) (lf 8855301925681393827856))) (node (node (node (lf 1138699) (lf 102259682131992) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 1116998268757737524) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852433491) (lf 6936804508817045258248) (lf 7852433491) (lf 7852433491)) (node (lf 2040049) (lf 7674737348549831868472) (lf 2040049) (lf 2040049))) (node (node (lf 1543675923) (lf 837755296490618908) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 9298122889031309770816) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 9002839847275296391180) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359055) (lf 8707854105766852788298) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663781805736230924) (lf 9150449844055423057960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115490054304) (lf 9298167939321234718810) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047258181) (lf 8707745989688981749780) (lf 7047258181) (lf 7047258181)) (lf 1116971880478343184)) (node (node (lf 96218610196615) (lf 1008922871206674476) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625469003) (lf 990906273606893648) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 882806686598234160) (lf 68727597867061) (lf 68727597867061)) (lf 9150666003643397701648)))) (node (node (node (node (lf 1597573) (lf 1080956277062172696) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1135002771930906670) (lf 32438747504683) (lf 32438747504683)) (node (lf 114363102478478) (lf 630578721601978376) (lf 114363102478478) (lf 114363102478478)) (node (lf 8121131113) (lf 945863679390810160) (lf 8121131113) (lf 8121131113))) (node (node (lf 81000834017453136398098442) (lf 954876376337989656) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538930286643) (lf 1135039055815114804) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330785941) (lf 891787499989942280) (lf 121510330785941) (lf 121510330785941)) (node (lf 3490077) (lf 9002893916859104002108) (lf 3490077) (lf 3490077))) (node (node (lf 83418980840614172431630340) (lf 1134992876326453276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103366643761306) (lf 1080980466318344268) (lf 103366643761306) (lf 103366643761306)) (node (lf 68725718556701) (lf 9002920912068589207564) (lf 68725718556701) (lf 68725718556701)) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 954858784151683116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 990868890211549196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 7305793449980110340134) (lf 7315742795) (lf 7315742795)) (lf 1080943082922672144))) (node (node (node (lf 1155205) (lf 138546786959384) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 8265096203806836424750) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 6936723444023752441864) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329235005) (lf 1062970465587003440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745239183) (lf 1135026961187029016) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 9150666024534118629430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430126230) (lf 7453151215494289850380) (lf 14430126230) (lf 14430126230)) (node (lf 3227955) (lf 8707755023276515573828) (lf 3227955) (lf 3227955))) (node (node (lf 14429905047) (lf 92362466754600) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 1135039055815114828) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520860) (lf 1062930883168043028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3309941)) (node (node (lf 87971266216078) (lf 138546787024940) (lf 87971266216078) (lf 87971266216078)) (node (lf 860229) (lf 6980100144) (lf 860229) (lf 860229)) (node (lf 1135039063399416036) (lf 6936804527508742930474) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1008885487811067920))) (node (node (node (lf 1677860873) (lf 123151745187864) (lf 1677860873) (lf 1677860873)) (node (lf 26941189365801) (lf 1080963973643681844) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438020456222141603906) (lf 801715503818473480) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104127525053) (lf 7674692312553558081592) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 114908697059469) (lf 85767007600668) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 1135012667535753280) (lf 66524816023607) (lf 66524816023607)) (node (lf 991317) (lf 990868890009862156) (lf 991317) (lf 991317)) (node (lf 3547567) (lf 1062957271447568452) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 864783491727261736) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 9298167936022699835476) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 7453331363877431509012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136347495333923)) (node (node (lf 352291) (lf 1080969471201902636) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 1098986069003329604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488242360368) (lf 891806191687614506) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 981863889644388368))) (node (node (node (lf 9597722763) (lf 927847081589604376) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 131948912148532) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995624981) (lf 828737105206640648) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974465) (lf 8707773031077955321912) (lf 1974465) (lf 1974465))) (node (node (lf 10134659219) (lf 1080949679992504348) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 9298140903429819285568) (lf 136902151184553) (lf 136902151184553)) (node (lf 120410617757850) (lf 7674692288364302270476) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162451) (lf 1062963868517335120) (lf 3162451) (lf 3162451))) (node (node (lf 103914386186381) (lf 1116985074618302504) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 9298240000213807661152) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9002947938064399990804) (lf 16443613413) (lf 16443613413)) (lf 7822122127965194256400)) (node (node (lf 100617059360903) (lf 1008923970718318636) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 115455701016658) (lf 59928820162629) (lf 59928820162629)) (node (lf 112434676557187077582258228) (lf 945857082320945200) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 783712100156669976)))) (node (node (node (node (lf 873778601320824964) (lf 3490021400) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 129205167055019) (lf 864786791067549742) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465229) (lf 666607514862911496) (lf 5436465229) (lf 5436465229)) (node (lf 13872496543863466164280) (lf 1098986069003108400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 963886874261880856) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 8265006136212335362102) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 8707773004689676255240) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227943) (lf 8707755018878469062716) (lf 3227943) (lf 3227943))) (node (node (lf 85771907383428) (lf 8855392004271011168284) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026797) (lf 1008923970718318668) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1062926485121990668) (lf 123709890978005) (lf 123709890978005)) (lf 3244397)) (node (node (lf 270351) (lf 1135002771930857516) (lf 270351) (lf 270351)) (node (lf 581701) (lf 882786897200971796) (lf 581701) (lf 581701)) (node (lf 15906726059) (lf 909818391173873702) (lf 15906726059) (lf 15906726059)) (lf 6715398548333900709904))) (node (node (node (lf 1613957) (lf 95662612267032) (lf 1613957) (lf 1613957)) (node (lf 59927477723149) (lf 8855401021365870575662) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 8117315064743311228936) (lf 7583965201) (lf 7583965201)) (node (lf 14020088513050675216444) (lf 1099008059235991600) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745222791) (lf 1117024657037197336) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 712789) (lf 747674510937079820) (lf 712789) (lf 712789)) (node (lf 3359031) (lf 909834883848290372) (lf 3359031) (lf 3359031))) (node (node (lf 3825410069) (lf 954855485616783400) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 8855392031758801862734) (lf 68723570810925) (lf 68723570810925)) (node (lf 778331) (lf 6936804515414115024916) (lf 778331) (lf 778331)) (lf 3473785)) (node (node (lf 2214797329) (lf 1116992771199516716) (lf 2214797329) (lf 2214797329)) (node (lf 663561) (lf 936849883938816056) (lf 663561) (lf 663561)) (node (lf 138554573168868) (lf 8707691958588081111082) (lf 138554573168868) (lf 138554573168868)) (lf 7084369458605781860368))) (node (node (node (lf 92918464454791) (lf 864791188308672536) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622121) (lf 954865381221548084) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211795902611) (lf 891787497708060680) (lf 118211795902611) (lf 118211795902611)) (node (lf 1007711) (lf 7305793459875714990136) (lf 1007711) (lf 1007711))) (node (node (lf 114909770817677) (lf 1116978477548273692) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542185) (lf 9298086860234290741312) (lf 35737953542185) (lf 35737953542185)) (node (lf 794649) (lf 6936777489418304241676) (lf 794649) (lf 794649)) (node (lf 3293509) (lf 8707800060372300988486) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 1134999473396023336) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150566962934502342742) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8707709960891962720276) (lf 1876163) (lf 1876163)) (lf 756683904919994384)) (node (node (lf 1867944) (lf 116553870311468) (lf 1867944) (lf 1867944)) (node (lf 8634058124478159274122) (lf 1062958370959122502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 9003074050948594499626) (lf 1990771) (lf 1990771)) (lf 8265069165716397735952))) (node (node (node (lf 11476787339) (lf 1008911876090232856) (lf 11476787339) (lf 11476787339)) (node (lf 91880723694654925561987088) (lf 1117005965339246644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241820741) (lf 8117414143935113560072) (lf 6241820741) (lf 6241820741)) (node (lf 3293443) (lf 9002947957855609290808) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 837755297698627612) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261800) (lf 9150666030031676768320) (lf 136352328261800) (lf 136352328261800)) (node (lf 53332555816989) (lf 7674728317161321299980) (lf 53332555816989) (lf 53332555816989)) (lf 3490139)) (node (node (lf 103914654638229) (lf 9150539916047970631720) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 74773166424072) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 9003001981259928535060) (lf 2007269) (lf 2007269)) (lf 756683905725431824)) (node (node (lf 1384489) (lf 1080987063388209196) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 129749620686943) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641320661) (lf 1098979471933243440) (lf 136905641320661) (lf 136905641320661)) (lf 963856087935844376)))) (node (node (node (node (lf 1409392645) (lf 5100634136) (lf 1409392645) (lf 1409392645)) (node (lf 128654538793098) (lf 9150449847353957941294) (lf 128654538793098) (lf 128654538793098)) (node (lf 7583965263) (lf 7305577260705321746440) (lf 7583965263) (lf 7583965263)) (node (lf 8389615723) (lf 1062960569982206000) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771571798154) (lf 1135023662652096536) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325255864341) (lf 981884780365316150) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 990866691792273416) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244331) (lf 8707800054874742849596) (lf 3244331) (lf 3244331))) (node (node (lf 954848892909928580) (lf 8265123215508996046876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504349) (lf 1008926169741606988) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 747678908983590932) (lf 121510733455517) (lf 121510733455517)) (lf 3375473)) (node (node (lf 778255) (lf 5100699692) (lf 778255) (lf 778255)) (node (lf 7047094343) (lf 882796792805621798) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930637) (lf 828755793683021866) (lf 68727060930637) (lf 68727060930637)) (lf 8264925050528321617936))) (node (node (node (lf 11208302727) (lf 1080959575597105176) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 9150593962542034059310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 765686706665242632) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549853) (lf 7674692309255023198258) (lf 16980549853) (lf 16980549853))) (node (node (lf 26939175854089) (lf 6420223628153316507676) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617260679318) (lf 9298167921729048674362) (lf 100617260679318) (lf 100617260679318)) (node (lf 8120967255) (lf 7305676342096147333132) (lf 8120967255) (lf 8120967255)) (node (lf 3522875) (lf 936856481612562500) (lf 3522875) (lf 3522875))) (node (node (lf 3959660571) (lf 1134999473395957800) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 8265123242996786741326) (lf 139101174472891) (lf 139101174472891)) (node (lf 12986944728738600452128) (lf 7674674278363839266836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391869)) (node (node (lf 6509830161) (lf 954865381221548076) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 891820484734795844) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 846770195413827626) (lf 1974385) (lf 1974385)) (lf 864770298393133072))) (node (node (node (lf 756683911430455428) (lf 1080963973643681816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446959) (lf 927847081589604404) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 74773770403848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072825) (lf 8117450199120411656248) (lf 2072825) (lf 2072825))) (node (node (lf 936828446616682632) (lf 783712102170083356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119913) (lf 9298113881832055013440) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398278219) (lf 7674674273965792755724) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260747) (lf 8117504252211544850506) (lf 3260747) (lf 3260747))) (node (node (lf 51131384569869) (lf 9297996775047603634216) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 9150666042126304673878) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1089999768121016514) (lf 7674728321559367811092) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 819734300642705424)) (node (node (lf 88858040197222780681601030) (lf 138546787221548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 111057654505546) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662515) (lf 990889780730806320) (lf 16443662515) (lf 16443662515)) (lf 8265105194513416765456))) (node (node (node (lf 13624500363) (lf 113254932774936) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1135024762163740724) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704818709) (lf 7453367386077380771848) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 1062950674377801784) (lf 3326221) (lf 3326221))) (node (node (lf 14161436819) (lf 8855301932278463594524) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 963883575726948428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767885) (lf 9002893890470824935436) (lf 53332555767885) (lf 53332555767885)) (lf 3318163)) (node (node (lf 103914386137229) (lf 8855446054063609479208) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561454579844) (lf 74773770788872) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986798631) (lf 765703203097755686) (lf 7986798631) (lf 7986798631)) (lf 9150341744470226436112)) (node (node (lf 57727649128457) (lf 1135039055815114796) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468941) (lf 6272523563778688778248) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461982863588) (lf 945859281344233520) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1134992876326060056))))))
set_option maxRecDepth 524288 in
private def p21474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfa37ac7410de91b8e3a086e28d671d0435946e78e921b9a35ec7490d791ade3a486b68dfb1c7439646fb8e3a1bf2377c7310df51b7639886dc8d571cc4355467b8e6219ea354c73b0d5119de39c86768ce71ce433946918e721bba32ec74b0cb9153e389854e8d1b1c442a746778e1e153a0d0c6910341001e33b80068ce719cc0034351836a14d429f87030e821a3409f81610e7e188c31b87010e921af414c82fd86a20bf217fc35105fd138629b84e0880f14ec20343c386d60f0a1e3c36b078d0f061b583c088a30db42284383840a215a1b7c36f0705256e102895a9f2f0dd47da4f7d837e3df27b7c5931f2d0dce1b98f6e9ebb0dcc7ae4f3386d23cca7a0c0411e813b8e1b98ee287030dbc1c04fc18a423c6a1bfc36f06fd0df61b7837c87af0dcc1eb43d186e60f421e7c373079d116e1ba845a88c30dd4230439186e20e421c7c371071d0e2e1b8838a871b0dc41c643d386e60f4a1eac37307a9117e1ba845e9e0f0dcc783439386e20e4a7dfc5731ee13ef62bb8f749f7703d408f472f8ab617fa34cc7350d311ae639a86b88daf1b5c39746898d121cba1c9c04b0b020e4a7dcc0b70166005a7dbcd2b1c0205646674fb384ca099c3e34ec388ce120423e8d6092b302bc125485780523ecc2a881d8900b11d4761438380560e0a25cc4d3099612e445142d385a6215c40382cf1009215e17382d512b10b4e17482d305ca215a7c6cc79181e05646114d0f87c60ff46874ef18af23e32234cd6908d23b1a168cd771d9a11cc77842cb85a20b2a54dce171a6211cc716495b805200fc02d46a38d821a8a168c2d105c60b344ad42d192ce0b4454d42cb90c22044165887a9f6b03d422f4fb3807e07ca22ec37508b919e637f86789e53173c353cf290d4d3ec60a4818c9f5f166403f82209f5b149c2264fab8bce18da7d4c1c506cd32ee2bb81da997332e46618cbb045233ca661cef7044a330a65cccb9198e08b46694dc1846237027d3c1cf00d2084a34dc22f0d353e8e09c813519513c5678a8fa319f20f8c68a4fa39e2a3e8c1f08cfc9f4b080c15d81f49f470f9c78acd0d1a120fe467a4c4187ea0fc41ef8eb494a3349409a8c509493310409a8d20908b3c544228fa314920b9c5284fa3859a0b5453348459e2a214c42282cf108d3e860198116996f07fc0fc8cb69f3f30ec63081fb194536166c281fd1c253e762ef83109f370fa41f28eca9f3300847ca4f97839e01b41094f958ad60dea34dc3fd0ad616441b481cf00d20084109869b06f51b5e37f86d69f2715dc2ff46898dfe1a227c8c02f03a93e3e01781da8d171b043454f8d806e07627c5c3f907f6304278cc5811e313e2621e8f878162103a052c5bb06aa0984052823e9f0b18842cf84f90c7217347c1c73f0e821c827c0c5bb1eff16842e64f7d8a6a10e429f4f7b8ad218b42d540a38396028a7bcc1350902043a7bbc06d04211ab639c86ac81cb03942d085a3165503964ec859f13f5037e07281a701bd3dd601981d881bb02c406e42ad86a60ab27a9c34f1ea53dce1b8804501760e4a6d6c1cf03a236b27b8c02f03b13dbe0a5814707a13db62db8017028a06ba7b5c7490d4d3da63818f678e821a327b2cf290dcd3d860e480a3815e038a04fc09f0016028a771c07507a5344e6898ec11ec23aca689cee307ca0f8c6894ee39dc60ff46834f6386e20724071804501620e4a7b0c3eb07c633da7afc0bb081d3d7603a83d49eb73d6c76083fb1a253d6e1fc83ff19ed3d666888eed07fa3af27abc53503823d4c29f8f558d961c2638587089ea707041b14f51805a3cb400b4f4f8bc203fc1454191815e072406d418f831e068c0c84f4d8532122407581109e9700b408b4f49805a05fc08b4f47830a02827a2c62b07fe16aa7a1c64f0b653d062ab8551071d3cfe31685469e7b1b4c38bc7310e2d3cee0bc80d301313cde31685f28d373cdc34d4f39825e0aea36dc6db1e6f1ce43684f358022002c02e4f338ada008c244837a9e5f11d407681108d0f04bc25745ad8e3a1a1a1c0c031070104860d3824a82370484006811a80cb01cc04c406380ca002403145a986e63cba2a3c5ad0a8e16a2798cf2d022d3cbe2cc807f07a53cb607880ef035d3cae1b7857107013ca63a4871e9e4f1ce436d46e58e4a1b92379c7390d3519d633a86f29e4b15e40ed4f238db61ce438a46958e761a52790c36f07013c7e34a873b0d391a4e39c86928d5f1abc34fc7310d3d1a0639286808b6f04a409680168b6716dc2a985b29e3b04ac09380169e37052c2754f19809607ca1b0c34f06c13c5e079828a8c0f015c02c80168c03181c2aa86009e2b3c4c78a82e10592215a78acf1315360b1c43d4f1385b60b0c16c88609b8308d41138dc09e23133426584b5114d2ace18e8ab29e1f171c2e28e7e9e1b06940d4818c9e173c2c72f83e51cd93c2e1f483fb1cb13c264458b2909822c6a783c14702960f52782cf051cde0ff472c4f0587d60f947314f0387fa3a1271dcf031e0a38ec14b8e769e0b0a741478e4a9e0738fc72782931d413c060d381ab03193bfe241846b1cf13bf615982f09df7052418645c19df617142e08e029df738142e38ea68faf1f5c77cc4290866107c58147d788562c9c21a87d28857109c21584170fad010e0218047035d3bde11b8233045a32e277ac1c106bd) (q (ReplayFast.packedGroup 6 0x3f5601280989f63114c2574f5b9eb6053c1434f7d935a111a7adcf4f09d53d165b684d7116d33be310863896af009c02e46eb8dd61c1a548c14502260622546c0f3050d2a2609784b094e314043864a6784e609b449e4a5b9f72092a506c4c116ad26b605d824a92ab3d7c7d78fb491e3004c08b485385d6187a386c5a104da10e47be8cc30e0e195438643518a120d423a9c1e5048d1cee22986868c4b19fc36c401980323d1454644ed8356038a1c4c02b06fd032e2cc840e803329c421484ed0e7600640e186250196299c1c48955135a094450680af0496081407140cb8c4a1cec00c81c309da032c3378367151a26b4133825512aa28340578fd51ec11d460e08f5a8c4b1cec00c81c309da032c3a98dfd135a18945338331062e2a4452d8149061a0c3c3a88095012e3e6c10f80af01c606bc3a480f7002d1d460a4830d0386037c7d881870a52009c3a7c0f3023918964d684ed0cca19bc54888531519158605580e08033189400c413b8aee075a00cc8f10e7613b406587510e9e2a445388fdd135a022c19d85a519de3a7c2d9866f14ce09441318a0d12aa02bc12480730b2e02842da801900b21584051813b15113f767ee84ed019637f41998a670ce219bc5448fed15193f760da81b31fb93f0e014857303b51ece1b081630d1e1b2a39dc4ed135a3fcc53387b304d2032c6fe832f11e20c5c52d8149061e1cec039809d004a00c43a0cc5b1c1a0ecc71240a78b72029c3a04f9b8aa63e3a39dc4ed135a09a439d8ccc90a7168442944ed89da3f0c7cd4fd383de0a0c00b4f9b9fe6299c5468fd3151a3fcc5338f9b14e2032c7f589ac9feb05140a386069fe719c47cd4ff1812e3db237ac13f0de93fbe0a28147002d3fb628383c50e061c1c38787110cca2a442cf85cd0caa18e419d89ac9fab081c12546f5864e3f52374c6f50dd13f7e0a4830e94ef0514089818a8e3719fc38d44ed9fbe1ecc276866f14ed13b67ef87b309da2a327efcfdf0cda26b40658fdf0ce2299c5468a711fd7168c7f5866315213fae31383310b6638127efc0cb151211343378a67135a29c47ef8feb0a0a0cc47004fdf8f6626b43378a671fbe13c47ad83311fd719845484fe987ca38527f3c3bf080b16f42024fe5838a3ec27f1c03303b53f8601080909fbf06f40df8fdd94ce19c45444fdb808201727ecc33306c13f5e28483c49fab188c17f40cb81963d167a2866d15113f0e2208f9a9ef306ec7e84a838e1e1b1253bca6704d226b230fc1e5057a04f60d6824a81972a345388429151a032c30f8fd314cd032e09e8663151a187c5338a7106262a442cf80cb1ef21732065ca8d14e22a442cf80cb0f6604f42dc8a77087a214e2d98e2681972a342768853009e187c53381bd06260d84365868314e2032c04489ac8c3f19c409e44ed84da26b21a1c04f019104f6546861f06262a24219813d06860d0453389ad038209ac1b08f5b0d9213c43888a710b4613cc2e68a830b7216ec0a58fc309d904f65488a89151a29c42828fd50c3e0c4c19e89ad14b6188c09e4fd594ce07041898f5b1fa709ac4d64cc399863df279dc03106fd187e30f86259e8a198c54444e38c4a0efc27146819e3a0af20cec0a9080d031e28481b5087209b40428f7d1e761c1c0ce8681018d187e30f8f9b9e8a2a227acc4ef09da114c2994f4589ae214a3a3c1e510891b9e2dc8f588dc7003414546738aaa0a2a30fc671069918767a285cc8807167c28881410c420efc31c874709c50e2613189ac827b3e6c7e8413b836a14241e287030e1e1b8c7b387010dce022c2d28fd10806058c0b384010c76195430f86210c3a067409d813d091217c43958f270cee19cc1e48389080d3f4628285a51f9f330c1e24fcd8ae6075a7e5c14b09d93f262dc84049f8f16041c84fc58c42138a7e1cfaf14ee28347dac0bb04913de639486cd06c206e442947478d821d1a79dc1b51ef1083e3118f810b76083c38f8f6b0d7a3cec11f4fb382aa13b27d2c1b306c13e6e0dd88529f331a0c3654f95805207627bccf7d1ed2058a7bbc0af04913d6e1b08f559eaa0f127acc0a708093d5e38885ce9e9b01d40504f458d9a1ca279dc19d05fd017e3a4805e8e130f14384872695373b0c54d468581921a142e74ef58cea1b52661c63910af1c3c381474b9bea367c6f3869b19891d2601d803d035d1d0606385cd0d0b1a14394405b8022016a39fc02903a91cee0448a708e733344719822f1b511c3638885cc8d7f1afc386473581fe178414647319f4a07c2234cec308d11cb61188cc28e4b006c7bc47238ad23d121a7c34f1ead1c767ad8f588e27098c7d9470b87d63e6a169c3fd1f310b2e16982ca8dff0da47ca46f78b263dda29fc0251e750d8e0118f4c86ab0d3c1b1423f86aa08fa109c1cf042508460e7821087930dac1e443c58a6a14fa157c353055d07860e681e083bf07340ef41e3839a078a120c35504810ac61b583c485570d4c158428186a60aaa0e8c1d105011b3e1a78ef486bf0d3c1af435d869e0d721adc34f06b50dee1b4837a889f0db422744e38a6e138a202c53b08091b3636786cc8d7f1b3c35f46858d9e1a120d0c70b03411a3e385868e8ddb1c2c37646c18e161bda341c70b0d0519fe360867e800f1bfc00347118e4a1c8a375c7250dd51a9639286a48d6b1cd435a470f8e82) (ReplayFast.packedGroup 6 0x1e1c1388772a22709cc13a8932a2230eb474e4a01940220bc26c89fa927f24fc2cf89349b3b36740fc8ca4a21f1494225510d815e0912885c7110b91441e8839109a2120b6c16c88b6a21300641738850a20f2bdc53282e110f1417e12e89929baf375c14e905ea20b2bdc1288a42938b44141968315138944164dd832113a5440e4e8801905b220b2880c933127e0c6c4984ced99da0f8c67450ff815e070c07150fd87ca33ca87dc3b3182143e6039809ca1ef068c0d580da9dd73b4c77583e51a3143d619089bca1e70ad407b828aa1e30354012809ca1df070c0c350ed927625b42d28984a1af01041c750af8bb6426607581d0a03f00cc0ea4dd38386036a137c26f139d36f66de8233044a374a6dece9f045236f2797c4751e5d3cde1508f36a0070f8c84c442589ea400a053c425014d32360da901e841f0c94107435186420d425add0d7191912e625c8b5aa14b0084857507188de41c283cc02121493f9e2b5907889c702a47f341438286138a063c33b018d3e0612a8f80842308bc1085035891a40d286dc12b21b53f660d98fd89faf06d47eb42d386d20b4a37bc1cf0ded40b6249902ca1d7068c0d580e0a1d30d1c1a681490621439e0188f4c842301a42c88210a1cb13941ea411980660462870c51f21c10ab630482aca1c701cc0378248880f0f143758406a1c3114c78d50df838e15123e5c049071910d60d481a5031110ae02281ae884310ac21a87d108422c0a21ac435083a1f2a86dc1eb057943660e180ad035d435686c90db21ae0e9c86a50dba1b23234640839f190d436686c90daa1bb082403150d9a1ae436486a50db991a31f286cd0d707723aaa86ad0d51d7d435e1d683b307363b5286ac3b907423ab2646d0d519320e6464650d587560e546474d9587660e6c6ca5011816206ba788c60d201e404274cc6ef0de13a1674283f907c63a62742ce8907ce3a125adcf1111663c4425d8b5aa1a7166403f852107a943460398220a19f06d40b1507181da41c20ecc57704060762866c1cf044a08f437b509580e6087a53ec46b07c24252426c84d14fa213a426c4bf09b22132865c2b3051143262b88380a18f15e47c744a7839e158c253467381e619cc7f14b6b89e62daa862c5e916a509e611e8278a187005408b50c181e6045a85fc57906f942f601f8060a177177c85cc0f305193e561048f94a16f055c08b50398052076a312d0390c4a1bfa85ac6490a5d3cbe2ec86891e5d42ce1f1858f0de219d436e86d5078e000437f50b18aa60882857c3e506f51c8e117872287af01fc2cc83d69e4b00dc79250ad8832108c44450ab90fe10b444a50a9a13a40f40c450a78aee3e3a852c3fb06f51a2634485f2a1470d547abcf570d91428607a846094fb131c53e509f81e63e8284ec5731fc5426e0aa830ea133163c2d3c56b0b4d3f1e0258fc68be315942f8467d85f208822d6c5ad0cf9425e3279092a12b137c58550938b2e16d2848c5970b61423e2ca83d2a11b220426c8b0ca11716641ea508980d60fac04650878a56052c29942b180d6163c1584fa78b2208bc7d35085887a0e3a158c3eb0561420e159828a8d57154c2a88409071e1a5e00883d284f3078413c86ab0d2d047e016811f21030054050507f89ca3e5a83ec4db12491ece0d987b2a0f70094050507987c6163c2d55077800a074283ac5950b6941ce18d899ca06b15bc81a507189be1142837c0110139413e012904e8137003400a809a8b4f0dec79e85a6a0db003400a809c9e6f11d42ec8f36a0d70b3c17388328e471644391506984a609a450e506784c209d441a50658aa2076a831c2d505ce26c208cc183023117f62b785fd0aba16ba830c5951dc5417e30880188bff15742ff505d8012004c08e505b80d2023282cc59900fe088a253c5910ced03f62538b1701fa220a82ac88b1e13415455144a7894e3c2425f84c7110d415e2ac83d2a0ab0b3416a8acc8e4b1a243925053915a13cc45950518b02012c0fa504f80ba4136008809aa09710242d4504980820e42823c06d0b260f1a2f8c60f090217c2822c5950b5d410e57b82d51531410621f80e2a07f274416689b6a07b15cc7c7503b806632ea81cc069012140de00a811ca06b17743248604a067184c00c503181ea0472817c02b1e410dbe2ba836ea05b17747cb502b8aee0762305c32d06bd049618d81250c1609fc16182ad06be1adc36150298c4618e2813c575070110160548404a04b05542755023815602b400b4f999f320d52810c60b024a0aba80fc50902c5407642b863a96c713642608b62a03716dc2584f5180e63d4280cc0730141405e63881351a8d039680b80e513ed405e0728b6f0b4a2c9a80ad0151cfe184c77950158c1e18547405013a01e22cc808c4c31145403e26284db16b540364fc84db1051402e26a84c91139402626b84d50ff93b9e26b8ee6a00f168431d5005825e12ca801c6211f9d3b9e26a84bd114d3ad678a870b1d6a0ff477340fd89b23c2207cc0fd01f206ba800c5a30b3e2802490c5050a0e13cc4904fff905e167c4154ffb9ff6168c45c4ffd9ffa141428487f49ffb223428387fe9ff716942d088889233141428384ff12313fe6004801101413fde0e385250a893fce0a481ae8197032c10f4fed82ee3cb27f5c0731fbb165c10f40a7837e029a35dc6bb0559))) (q (ReplayFast.packedGroup 6 0x168c53949a1805e0192452c4bf11491fa63f48233044a36da3f4cdaf0452394a3b8cdc119711c4e0da83c50e0a1c0c35c8f67055e066c86744598a3e11621c9c39304ce1c4a047c08f0ee11dfe3bf91728f031fa4133826d0f010efe4d083bf134d232e46588c90632266a465c32b062a232a8d2c1ad01c5468e0d680e0902b20543ac47918f22274239bc5e70b3e1cdc30b49c9835213aa4c6c9c904be26328d0c7350d0d231e12f88c6a33f263c12f89caa33b267412f8986a1fb3a6c87e8e8ca3370ce4466445988b23c6a201c82f0806209a831c66306990dc61ba8371095540fe831903ea33309f4186519786ea17842af5195898a27ba090c1e50241464e0b880a0a303460441684cf1045460626884db13d545fe8bf91811051457e26b89e68127024c40b882302161fb24cac99522be20b426689f8a2bf134c2658828932b208c8af89e6931326244fe47918f2209744ca499193221e328bed17d04a6286a8c8c505138d24b60e0832b1259463e2d29176a31b133c45946e985b20062271c077043d050e0a186e909c52d3626884d709b62d328c5c5eb0031101e20c8406a313136c4c0450b8a1617ac31d518789aa222a8b5c08b22d5461626d8b28a30736546c851818992208a8bfc4d709a2279a733ce731cce0e6472d476b8ed60b9c16d8816a2fb1f143cfc2510f3d45ee3ad82510ec137462908fca902b205412e881c9323273412e89908ed304143b44dc79ba20ecc6e35179825e0afa3b4c3390ed145de2f39176a2eb0cd48ba51778a123f5c19c901ca2eb179c3b947718ee223123f4c98504ca1fa248bd175122e23ba8bac105020e29e248bc109122d024e8ba8093119145d6082810713451e5612a826d0f291dc646a82650ee11dfe4c482670efd45ce4c182650fcd1c4e3898392a2e31dc412988e2a2df095413687a28f2f09541368796a2db19942d9516990f209a43b2516389b613445a8505f89ae136c5b64aaf85ce0b345574f5583864042757c6630b65273e43b84db15e5264e26b9162925b141c367cf550d9d1cce38787328f071e6c3c1878f20be273a12bceaf128624b44e78257132544ee8b2916909ae44ea8b5c10502c945a612a826b09ae286a8b3c81d102a097c4155165a2ca09541358834a2cb21e4128883ea27b44f4458516389aa21ea568c41f15a1458618381aea2bf133426c89ea93e313144f8515d85b20b344cc4f059e0a339466d83e319b939f6318862d1cf9403680684d509ae20b28adc25f1321456626a89cca2af0f8c37f514f82aa053422f512f825e0af265fcbff197e0e9c6604eef8ce2113276bc01300b91dde68b877719f9326e64d8eef074e3b5a7b9cee91a2e0f94767430381f60c0a1afc1b306660d7a7b4c0db225e037a757c943125a24ea681cc4d1b960ecc6ea485790ae32441cb8c8890af0ec41d28eae82cf0ec4746416582ca064c0b347778732340a1c9c39312a51dce2848fd710ae401a3b4c5091fae3da40b34713935609943d84393925e09b43bb408f8726099c04743938ed209b445e426f8e261dcc49d826f0f1d09161c98f7304892d7e2608b5e8ebb1d741368db2a283455c8a79140a2af09ac13691530f6e0b243d4515584d609b43e0515384d609b43e45151829a181a3ddc18506991e9e67390150c1e08d4671475f9486094c3f3475d8f761e9c3ae82c90ebd1e9e16a82e10f4d1eee3dd8019058e1d9a3bfc77f04da260a8a7d14f04d20b0c3dc514f95ee0b2454c4ce799ce08d4740476d8eda1d6c08287949b6736cc00c8a4f05aa21426d9cdb305c20b2442f4db3955e0b1c45b47c79cea08a46d9479b8f8e09ac13682550f353c3e7878e750b8639ca44bc4c3099e225a638ce7f18e20ecc731514da276109c8a5cacb04a2289a807cee7201e22c2893ca4504a61fa2889c071224d1df603a809c8ef3051c0a8834a8eeb1df4136825504ce1dd2389d1130e2609ac1368778a293082439f5147961e168458949478b422b3a4a1c94704d609541338942943b2bc426b887892cb05541884947943a2594128894683e3012c0f84ad395a6107457849718b42168c4b8511981664462862caf110f213045714d7d8bce4312659cd7d046a32ca649c1ab04951e866498ca50732322a3bed1470efa093c3d0514784a609944a351458eca094c41f51438f62094c505430386060a328a0ca65227f09a43d8513d89aa22da805c4d7201544ee5788251147944e65328251141541a6521883f09b228f23e3d0690f8e09443d04a1d84c6093c50e5113a2261c4c3be513789b2006289ac5c31d8144ce42084d7147d3c467888b4ca263070c22180e2a25f072c221512d89ae20aa826c009209944ae16c8932a25344a48958829097e2092895c4d9098e27ba894c82d13f213044f8512782de0262892c4d513b9448e038816f0141448626188249317097c4c5511f859e206288ec25f1329446e4d7859f133d44660398244a21706142524a67903a09d43ac498994ce1e42496c98904be09c449649899266096c4c44737a2161cda3c2c78504ea267288bc1ad01b544561d78e629c9309d43c84787889209fc72447838f06098412f87868f07262413a87829f3f061404f479384ea1e4a468c1ff1f3d1dae4ce82e11039024e08488d0811f09cc3b5400181260004047511384d209944b24773a226) (q (ReplayFast.packedGroup 6 0x470e1d483b517953a6629b85390bb211b48e18e99089d470e29b85350c5611b428951bf80ea005a37fc5370a7211c42ec91bf0dfd47063158512a37f3bd4227406f80de01d420743c18a7614dc2c783c0878701ac1e1451582b614528dec3c323773c9c37c51b9834a12b28d9c49723110f1e2c783c68d9f070436741bd84d206f2845c07f211546b621f80af2343092c025c04b2341371602181f4988b37146e483a7188946862c0838e991f0e5c647437586ea115c7dc518b872e315a2f2c5e5231545560598248837b06f489fc33106c13e6608981151f712b6e32a8634956711344aa40c9837a3e640644a57879a104a344c4a900920e421b1c56d06c6176c344462587fa18923eccfc7049509062dd82410d4e4632399c7330c691e163c289aa8f831f0456d827504d227a23e0c7d90f811f9e3f3826913f926fe5598a5713460c544df4a5786520c5c52b4ab393962acc53047d98fb209ac3c54adb9396455456d507393a2454c57b4d2b9a56299413687a89a5709ac89f4d299a52384471884891a55266e4cd9073135d25de4bb858312e9462601a837ea2bf09c42dc841f0b9d45462948650a223468479c50818b8237f230ec61d06b9399e0ad815f1a4d2ca62c385d0872b399c5948e61072a39a279bc5691e6d083e12a820e9ce70604739419d8b7a06720f8c58103e13eee1a08efa9df337cc6f383991bd13b5617182e511393ae61fb83dd19b9344e6fa8de707fa33121efcd1307be0fbc1fb83dd19e925be4b78ed51d722b3276ac2e505d221b230ac3fb07da337a309c6130c2a38d275cc2e311153aae8af882293cb208c4f384c113c934367dd847d08fe34c225ac4b5099a20924eac9d513b2108c4ed4319938e0c6446743df9a1a0f7c1f88eb89a1b33f41ec8d0c960b2c1475583a31d7d2c161d783971da9105e8408ef9082e10745824ec3872e0ebc1d48ed488d311a4761847f08ca35ca840cef9082e2c9a5a0c39507563a5220bcef9084e105c5a04edd8ae240ba73cc5131ccb1bbc3694d0787c2341a694ce651a62120c6944e65890e121470b40dd839610f406e4e5d815e036a6a4c7090b99350624590be927b037c87b9117236524ce499880105ce24f264ec61d06c1320e60183b319b5309e1d9839b1db916262c4858716a125be404896f05ce258223acd391a9211c46a0447388ea12242398e7888eb399423a8e5c9843320c60e8c2108e2309a641cc83091211cc64e4c83991611d46414fbb9c2e12046944e73805a123c7dd4dc7801a42023a0c7411b8e0eac1dc8c549b8f317c1d68e1292fb3c4427680e3202201124bdc97d098613544bd4c6d9cb631b41d98e7298eb31d426a84d7102131d68c4880c989331d46228c4b0756312263acdc707724542639d11118f231cc1d58c74a22344441dc83b31d0d44468888e8a8f8717843e151859bce37a41cd8c509f4b3e9470d83971c253e961d183af1c113c5678a8c5f0762384a78ac3bb075e315277bcef7230a384c1ca8e1a9def383470c83991c4936866d0822f1c0936ae1158ef71b55229e78a88a69eaf40fc40e46eb9eae3e92202c6eb0809447e81f911f10593b9e67283df1cdd2ca673383ab073e395a269c4d31651229e4538ee689a7134c443431986320cbc4de4ab186462ac28c6c5830b9d35c66b884711ac5402e8058b4d231a22628d2c2cf05ce21628c2c39f07563822556caad059a22c2680cc0f19f60e6c6805151875a3722833c1351a6d3c5645381b903661fe275ac0ff094139de0dc81b30ff91afe7eb86bf0de92b8e7d8852e855b0ab40cd82fc8e173c5475a870b07fe0fec75c4a3789b2222250cc51b1f951f8638786328fbb026c7a547c381fe117a3cec02500b909862f385e90fb9097612e87c30f3909763f0826104ba2b8a3f0ca1904ea28da3e1c7c304be1f8241fc83f20ce1d8412f875a907f21e43b2825d107d393e07a849c96bf39dc69f82a11c9d28e62b785ae946b1354427415182a24542452c1cb016210f4070483b907628e451a88a5230928e641d91ad16be469241dca39146a461425f887304be20ea51ac4d9098e28d251cd1ad234a130451c51b79d3e170c74e51b587ca359a821c59f08492ad62ef828a91f323e45328ab5063e23fa5a3c85f059e21e2557caaf2085229e0e081b503761fca44bc897075e0eec63948979d160ec463c44b7896e131426d84d1168d12de44b889d096e229a8d9d011088546c65448ae4a35f00541465117834a445a8d2d1a5116d46ae72a8d37053238e28d2c87b04be21028c2c8b1230a21da359c6b30d89461612f883ca2f74614443501b95ca404e1b8901a9e2306948d24ee790ee06c447e4ae59dce404a25cc4b920163c42569c5df22f528e651c825f15c928d68d58a3495a32b4c5688423085a2b0a52cc51109fa2c7a47cc8f911de0c6452c48f986560c5447c51ad96da2bcc12f8a3ea3572d6412f8ae0a353177c7c951a780e201bc0d74045808a0e3a8c9c0712325260606d80af04ad25f64c084bd12f9468e03d81aea32f05a405044ed834613b28bdd197094145ce170894ea19f06948d147c9a2f6094c13488348f471f243d18269143d1f2612982510f91134e2698b0c9b83141427a8a6a94070b545014cc1845233026dbc0b704951f9657882690fc936be178820a923b131448e49a78b42) (ReplayFast.packedGroup 6 0x36541d38d8e98d731ac1cc8c6e9b9f0ecc6e74ebb9e1633823d9c14109f60cbc3d94d0f9dd6343c75d83eb19fd17161bc85c49d0b3a1474d8e8d07c23a928a9c41922a547b621c826d0b99479e29484a2a2d70cd48b551b785ba0ba400c47e18fc21c0a209c0b108250e1e1da8eac833b0e1c0ce4f6f8b763522357cceb072e33a20b0c1b30282058217dc6210c6d074617d81d10d5e3dba8ccc1490611454e2798142837f06fc21c8d488803022c200513583ca2562892c33d1df5155e3a385b0801f155c00781da8dcb1b9438383c4a21702ec20950bd885a167c6a4507b84ca098c3df50798baa19b4222507789aa2b32839c24b015e018a814c65f05ed3d9e4ec84d7103d3cfe26b88169e5312948054a358032136c51a4ae395c614ca030c04100c10c6e18d902893133d642974061805201824b0c509036a3f3a203c1bb080d16f64b08256880f02a42de840692c32564137477f8efe262249ac93504d22582428c55f0b2e0922085c9170ff6042c4284e8f9fde070c0d780e1012a3c724bdd00f04ce25ea6b1c9ad1ac5392689289d88bff154c2ff4e39a2f203fc3434d638b52091a42fc85f1ac60b341638a648f63115c09484ae8b8f2a1c21787b08b8b17142e391348b8b3afc2e28ece9b57072c0704d6390a20b0c43c47e7a0e61f9c8a98e4899df33bc6a5847d1ab133be23f84811d1d2d865b08b6f098222e22e0c5c1236d293e853910a90bf293c42f82d9153121c66b484791ac50fbe1f78870915b08cc79f487187ba3ada434c5330a5e1d9e27284a08e9b02c405583d28e8f19842da4743a1c60282396d11f10e11c1617d907704251c063248a388d5700a402e45cb8c663e0c2e546a5862632e43968daa850312341404605805242f226ed08b1f6a0f4217fc07908160f42179c4dd21150ade35584091e4200240059057071d0aae2ba8f2085031774272845e84733ca405242118aa618120cac23d0421064e241907882cb1394816412384fe38e201fc123116e00fc33291ec8247198401fc03f10f6048c3b382691059048e8f788b31116109c45d91ef1166479c01f887b02460cc44164123a3de22cc01f887b015e092c367882d04c61d1c408403f917647bc459874d23ea1d9c05781c904960924091803f0c46188443488ad042a05540d781650ffa3f5c20a80e120f6038a0b2c047039202bc19e8367061a0adc07b82f30262081c7f88190807f02bc124820d0032092c0e488bb116620b419b82ab02ca1ff438087430e7a1ae435e803f082a47c40ee819503260bfc434833d06ce3bec1608ff304fa0ae41408860807f02bc12581c90e9a038407190e3012e00fc7b68ae482cb0cdc0578249041a14247eb8639082a1d1407086a5010608e2091d1f50ece47bc45988bb0e0a1c0c35c870f02ca1ff4091882d0e03006445d83370556479c31c41238c4621a40a4833d105a466409141658e061c3c38086bd0e0a1ae48fa8767015e09241068019117647bc45985090dea0ce4434882d055633bc31c88ad02aa059409142ab8b4a222a091c0af049607740e48653035e048c155886110a6204413391f282cb22ec4168019067247bc45985090e063d9c8fb81650116222a8fbc7030e1e0a6480391f2a3eb20b413691f38cde22da8f8cfd1111547be33688b70ce247b643d826b105947ae231811b1a5147a62b785b08f67022c3d951e78a0a222a7c4c0751f11478e2d185cca3bb070c0c551d5955e22da856c56f03b5410e2169042a15742ac45888870836224a855d0ad2155468e17b82bca28f012c544511f8cd619c480550f58b462202386c3370e190a8e19082a280ef086c03b91a288eb2b3426d886c88e711cc23a50df866e43d280ad0150dd2222a80ac2db05ce21227cbc3f507e633f27abcd170c2234621eac59507a93a1e7458e87073e3a0a1b8c3ef23b905b686f83710302071c8ea816d23c5158688f8f5686e3198c0e386690cda437c29291e31f2e0e241b891e70c0216cc338914901c202bc2b083df202a34348c084d122c940562d99147202a2c428f3c0cd012a05c43a48ff082db05b48678371095e06bc07a90229de715ac2b3856d1de5451e8a389d6a3cb16845875001a00227f42d28b728ac322942b083d0a3ab025c4528f9721be149404b91e323ca003486b855b08be47528f2d0cf0961478e33490df0a4a12da0f8ca8903e244ba8f0cfef030d477e00f81590121423e79a908ea23f0d5c88f51dd86ee1c741f883ed1a29399e79680270239331e2c885aa994f399c653815d198d16b64828b130a122c32087c5ad021d43c621689e095b701cc87846b7885a0f12358c26b0b422b6c30e42ad8bb21142151c2c904fe188c2f382ad0d620a8a156c6b70d7a0ab28edc14b038e146c0c544958bf617dc2af4153892a0df20a7c153029d46fe01291be8c0b157430251d983920d9a8ebc1cb0a89475686784aea3a714e448351c982aa0c321bec57506f9053e0a78016a38b11e48e450c38016430a8e1c3b5238a470c81783b716fd47460aa84eea39f114c28e84e8882302c420851cd80fa0f5204cc02f0131472e23c8bc6a39312045cd45938a7614dc03685930791471e2ac85b0a38b15e48e151bb878246ec8e04f978a36437a1e1c53b0a6e0f0a247c48f1f2d41fe247907ea38314dc29a91c0889f14dc29c85d9089d)))) (q (q (ReplayFast.packedGroup 6 0x3c942b981db001600a47ee822518860ec48b44225829a155c2b981db00163f740148f25044a08c45ff83b11979155e2ab814d1e4a1ddc6748747005208140ed89ad0aa2435c67583990d5e08d47534c0599e230123bbc57303b600a43a3c5571e4a225a2abc231046605342ab8d170e8e3c94626820b135a00a40ed855121ae1dda626c14d0aae08cc1188f2519fa081487d45578ae6076c0148747046208940a6820b0aae3ed40258cbe8aaf15cc2cb85568e8f08c4119814d1e4a08243a387e999fa43ec68b4747840615cc3f482470b2e1d1a3f4c57304064244123414d9f1e40f48538553029a425468187e9189a36f46e58c7b1bae1e8c3088ea90452370a6ebcd03189a3ea26e5c2250466375c6ea4dbd8cce19ac3c14c4d9f1e154c0a69095207a3c946268c7b2432059c1d580d51b79313611282331baa372c1d583b31b7a03546264d039f1e154c0a69095207a3c941048167044a08cc681414d805e438c04e8f2512b2081444b802f21c625640f38017040a08cc7c785531eee43440a680af21c640f40178f2510ae1f642db81af01ae070c7a6921e9d230b5443b4e8d867621f2675ce97046a33aa674ce8d046a33a2743cf250ee201fc1e9914a9b7f181c7e98080942709448358a13059a21026ddc25111c5310e67482271b75059e621921902ce0ecc6df4e839d0e3a2c1d18e829d0f0e5c1d78e9496833a1c5a08e9d07323a426e7c5b70f95311e0a8830e988b31149078dcf188d483e1cc839b1895358e3df8d6307bd33c60b38235241e33c290fc40f243b012c86a4c839906338a6dfc2291b7d486e2a9855d0dc71b8c0ed4c7b9b7e08a47534c4398f608a462152199b7608a47464c0598f608d4602521787be1efe3df826904da2b2a8b4cc43044e30127abc23104663d5c68c829d00313d5e11982311ead419e90b8233046233923d4c85f0ec209ac13687b7058e1ea23b0c76104d645a23b0c76104da21e2633d06718cd485e66c82351ca50f4e87e823519d90dce03a83d3014215641b992128a5b13bc296521585c20b6457b5213835e3c746e241f3805e02bc7b885510aa6438c7bb80a1044207cc0238ff283e707cc7f78f1d035d4846436826b11113ee60bd8171035d1f4e057809702923eec7f98fb9008616dc55447bf8fa609ac3df49358ba616c23bdc9350ef5483e1d98ce8a41b128c3e0520b806202728a5d14b04d6095450b5209a34e02727d4cfa9013d481e32f85b295ef287c12a8af6a3ab03cc00b519d838605240c44b47a33a26aa501c019140620c2557c14f09d51076219841c955303dc098468d955e2d1c8ea441d883a2aa226fc01514b50ab62b4858f06d6137c2ec868d0a9e1b7433a82ac821f007c087908895470b341738aa29faf43647fc4405880a3f5a878c1c31fe5228625f84d91141420e10a82489ae70c0439a45e181fe17848414d71883643c26b4c0271e6135866b88d691ae6120c6b04d6988d611b46b44d719ae235da902c5b7022a10d2901c4eb07a13d4606b8f50a40306bc7f78f3082d305a479840cb9ebe032a8fdc049071d248649091faa3ff0ccc3674f9b9f364252478c28b001a32ea312c00911e108be1178624809b013400051ed858e2a5a1e3c027022d0ab61e3800505593d962f9854d1ef50d8e14c83628dcf159c011837a884716e421186e71eca47b28fec25f19392b1e2628b1694bb4054566886d05c2297227acac709ea2b3a8fdd1f7121e13d448451f9911a13d444251f789ee142459251f5950229ca8f9c4bf003147c60e09196a3df15742aa85b0a3c315c42d8506f801241ba8dfc505069d132626484d1110d016e005805aa08f2774566826b165901960bc80648e0b176c2b4862d0b2217cc39586f30d5a1c126e0c5791fc505560aa909b061a01fc7a791d09503370453684f915013c8e1ff8e1493cb14143a844bb998e3c8c82344b588a612b20cec6cb0dda0672215c9e5096a20a425d89ee809301242154a838bce0b6c31a8a8306b9465e1358c9c8b333fbc0c4407f80fe166410f51838b7209ac2d18c9c817302e400b514f865e1d42496c42d1259193604b90ee8bbb19342ee914f061945be2298fb10a3a2722228c0ed08a142f6038919690a3141485e4491806a03d4248811c801f003c4284e8f801e3a3a52dc00f14b512560078494a2ab003c8df414f801e053a811c00f23c13e660078f989fe3003c7f84fef801e3fba340c00f0d01054600781509feb003c7fa4fd3801e408a7a8c00f1ea13ee60078fd29edb003c7b64f1d801e3c722dbc00f0b6d181e0078606802f003c00b455f801e157a3afd16f0ebd2fb62d484dda2aa1372426c84d00311da62aa876884c70cc41314371882a0dc20c9c56d03252e668e18b989753470c5d44bc3a3862f0a5bdd1c316f52fa68e18be897cf470c5f34bb3a3862eca5dbd1c3176d2e8e8e18ba2971b470c5c64beba3862faa5edd1c317b52f968e18be495a7470c5f64773801e3ee23b4c55b15a51a9e0d88768862b0cec3b942459f6a0912052c5bb014a1a9c8f64123862a0b0c0914bbba3862eea820c31106893ede2c186ea9dd710b470fc5070ea1382e0e385250311098e131835c9b2b0cf484d4ccb8162410213cc22904f11e2621c842d0f11329e6538fb68193332c70583fd1c3d013e02780c889ff13fc1a74d8fa306) (q (ReplayFast.packedGroup 6 0x3bc43ae904b1f8e1c2c0978ae302fa05ca3aec66d0cce46c2165c3d703e608c4333803f05951d5e3ab83d28e2741ec3bd460587ae07cc330814d015e374c1a645bd8a121c4a1ebc03f1f2107ce01f826f015e0f5c0f98dd320e600fc13780af07ae07cc3028dd282e73fcc0d78faf02e61c2a0f9c03f04de0f5c0e181f30b790f5e1eb803f0c0a16f21ebc75d0cbe00fc13780af05ea036c0e58231029a0b2c1a282f706023ce44bd42f580e600bc05042cb85ea0b2c77883d68ebb0d340a64757846a3bc442b4231829a191411846a79b8e3d2a26fc08b0d4d04f63ab826d101d00fe01f866f007e04f40a68661068d11ce2428d6086eb358424482d0848b069c0d590a8827b04f426f8473007e04f412381e5049219b433380b31f6a0bc4792804b048a0dd23a3ca6323da21da239c13d048e079412481ab1f6a012c2b9909d04063c940ed800d06220a2c7a78473095615743b4861b096d04f609e803f0bef00a410289ad12b2076c2b990788bcb1574110413d807e19bc01f8661007e199c01f814d046217543368f25069a0d1c1808215027a082c30f82430bca09841ba45e5a35a09146e94375908a0f5a122c02f203508c62b99092827b080c09e82f081332a5c7488af280cb1284805403f829a059c01f84df01323c947bb806510a61d1c335833d0cca082c0f485e5049206b40d58f25029a00bc8538f8f02fe1dcc2aa82890eba0404112823106ea091429342259b7208a47404065807e137c04c8f7702ce08943a9824900ca17dc3b087a90ee117de792814d006640ec7cc81830ee61f043d480f50f5a3bfc3bb406580ca08ce853861a80cb34ac3f3824900ca02cc2fb823320761dc43b045f7805e0272293cc450452215a26fc205048d026601f816709be214c3a3866b1eee3c9412480b30132179226fc03f02ce05341a282250ea63ddc1248d2b035602cc188809908e6186c11944739f3a23c2112c747007f053401f84df067a11cc0148205044911ce01f84df0cd6053419e8f250aae214c0b381910bca00fc0a684df067a155c0c88f250cd619940e28167040626b464982251b6e002c0198221031215642ff838f10ae435411a910f046211ca26fc4df0a4e082c3db80af016e1aaa293c03f09be3c944298167040a149c4d083d70cd61d722f2c75d07ad149e0c8802f0e85137e2f4803e88e7341467f839b182511266bc8d67076630921ebcc83046a31c2130c02f21f108ce3f387a700cb0b2416d8260807f00fc7928167029a1efc03283411f5e08cc10181e50f520f5c7c787b487af05341a085530aee43445244233829a0d047d78f25135a089401785e5242e149c224422583b6154c26f822080cb1efc01f8f2502ce05341a3830100ca08940198029005e082c09e82f10c3226b43b084d10f8208cc252422580ca05341a38305007e1efc0b3824b034e296c4d687611e4a43e4112818909a21f04119d10f1ac508960a6818301ea179478d83d680cb05341a38305042e00fc3df87611a56059c10181e903ca079c12187a900ca00cc01781d30f8a157c08487c11c1608cc2fb8a4880cb08540a683011a563c940ed80170aee3fb4032822519cd01960a68fed00ca061407c847324191fae32f82f0827b04f415f47bf807e05343f5834c844b1f1414c8e3d046a335201fc14d015e1edc112803f0682374c2abc5571f1d00fe11280af0f6e059c0a687bf006600bc53c820b03ca197c4228641007d29e6057820304951efe0a68345042a089405787b71e4a059c0ed857712b2080c0f281e7002e1d0c3df861b108a00fa3dfc11b01ea186c24e88450a3a1e9c8458f05208d089605782250f6f08141254225815e05341a681c3068e085410b8f2502ce374c01790a7030a05fc11289590406079c00b80f909463f1c3db87bf1ac2308409984729493186c3f391410f4d1fae32f86630465117607c845c84671d8411987e6807f1e9c01f87eb046a405a3f5cfa318050b5655182d48fcb46d46b647db995a32c41f18cae8f8b32a411a8d4685ab0b5454947bf90ae1efc2d291e48f7f2d4c1358ade8f6f48447fd88568f6b3c143df423389b208ca3b8c771149204d41138c028f5b336c1138db08eef36d41138ce088f711fc240847b1d991dc665482271a411d1e10182468d5f1abc6b28c23073635aa357c6af07660e6460f46af983a0e9c6ad45e986ca05322f2c70b0f7d08ce3f2826b0465155e2a990d087a734041dd83a31811059e0b3814c86b3081c4ac4131802a04c2130c7b704da2a62119c26d0f8908c611882330fb609b45a84233846609b46be8a78846709843d642318bca08c43f5826d16e5089611085b7044908c62f485e5151e09b43da4225860a06ba0b3c6450b6505360a6873f046608940a68ef10462059c60290950aa63dc2119c14d06b241cc1194359829a1814119c233029a3bc444b4233829a0d648398359135a08cc112814d1de21d1c42b8f710aa201141254359829a1814118c225029a3bc47c88746844b3f340a6c557029a08943b8807f1e4a1ddc014820903b6419c2a98577043e1abc11883d306b2199c52e43598eee00a42ab814d041208943b881db0aa6087c35790670aee3a1c118c23304620d647ab8d190cce0a7489c87e984aa28123bbc225029a3c946028747846608c43f446afa3b23cd2112c557029a) (ReplayFast.packedGroup 6 0x93e3d38f44848f095410e803f226600fc3d38a0305c20b2441941f399c608d473f41d384d6160c57b417383e6074c3328663048a07cc02280d502ce00fc8b2808f242a3c3c7cd81730f8d09168a48044844f417c89e42259162041449141f3808a00940a691131e6a1e7429f874883a701140a6805701a603340e9867103e60d2c04a8ff115c907ce02290390aaa08240e9867103e6081406680d302a20c440d780f7051608768978ae483a7011410480cd01aa034c012803f029a459481c808f069a0d1c7928551242a02541ca81d3209107ce01f8f9a83a705442db81ae82e700fc8a6406fa34e0282030c17703e50116030866700c20114032c03f0cde19b4037806482630044098406f8f4613643e44065a2fa09a43cf404580c201940e18ccb00de05cc6e98f2503a6075c2a880450ead074e030866f02e601bc79282471e4a05cc87b806100de019488b90d91ba6175422084150386332c01f814d06260e1402581f3071e082c11486670ab2156c16084f10c8e3e4c3a681d3043a0894687822704a228fc2f38a08844f298c2f38af2844b2b241288a24843b2bd41288a4083a71b3c0e990771a1e08742f38ad5143e101c43d421d94be2814203884683a7288443e8ad7080e2b3a0b9c06100de175403281c3007e053404a809702de04f47c78f911e3a15446e286670cde36ba037c061207a174c06f4065829a018433786610699018601f814d02e60194030833d0cca16cc0e9866b00de1dd41c9824f0ebe0bac2f3821b081a0b84112903b0ee1074e0b980610cca053419e803f00de0e4c132824f0cd61d7c15181d30f7a094c50a41d384da09543cc406f82e6018403281c5222e43dc80880df0ce2110a030c1730cca05cc030803f00de01940a685b30696074c3ba82eb07260d1420683d705c21f120e9c66b0ebd01be0b9866500ca05cc06f84150cd600fc0378671048901be0a6834b0b6605cc030866b00ca43dc0e491172022037c20a80db007e0bac1058671067e07b40e982bb23520c04142855f0b360ef40379069043a089c165831516e62db426f892885971fec45c88b1080a2252113cb27146e112210ec8ef151e29d42028a8680df16cc0a6834b00ca445c0b9806105d60aec180866b0392036c19f81d3041607b4142855f0b360ef411391a901be19c420a803f0626095403785c3043a0b2c18a8a47147e137c472431585c21e9a165ca2b145228948bb88de843b283c1658a071412236c18a8629036a1b94200421b84360874133c00b0aa6076a132c797070501860b98665007e01843ba80650b66099410590511e4a091a132c03f00c21dd40b982ef0ebe136c206424fa24e09b412a87a480c301940b9803f029a037c20a82650ce219ac332834b00c209161228267049e149c51e8a4511c6290c8c78a0a80c3072406d90f7041601846e245278a4e25b2085c9170216226a293c24f144d11265148255165907ce7f1816b03e510368a2826d04aa1d6a1c9c79522850d161a2839287af00cc7f1909f022e154c00a80f1043e0c421c9d143228a04148b843838f72094c508434584da09543b6406180c215442ad86e30621089e1138cc11a2d089e11382351ba909962f48172848b0994122433f8cca0aec1a582831fa50196863806480df095441b8843107a210441887ef0b4645da032c1730cca00bc0a68065222605cc87c809f0b6602740e28f8f0aa2149c8fd8eef00dd01960b9866502e60724017803f029a16cc8918f8f0aa2154c84a833f027a019404a85b70a4e01241c84065829a00bc8918173007e3e3c2a8833f027a154c84a866b0b66429c7fc86a70a4e0e3c344843d00c90cfe335802f03923c448d380a102fe19c4527900a8597282450388311ef2283a132c265118a260c4c2897f21da45da132c255129222fc4a29175129509164a0825512a505ce792803f02e6091412382650f36037c0a6914b0c8e1c2c33184090885099601f8173048a091c3cd911721ee037c0a6834d1ba64364206838f0aa23f8c22185410451091601f81730f3605343228244848f215c11a83d2848b43dc7a1909d069a08a60e1818882e73c940a6802f22460914017803f0f3605cc09e812b025e3c74039903d0a4e41941c84173805e00fc3cd814d21aa023c0ed903d0aa2154c4be9095038631241a2916504520c4484f8173089109167928245007e250c3cd82470fd6082a123c03f029a414486a80d70c8a149c0399095043615641828dc4848b00fc3cd802f007e05341a3834d03b640f48638149038602542a88553212a149c4be8049019e3fc41c842438aa63c82118c64f048905f6901870a82e704140b98dbb11fd05ce135825511b901860d38060827b035c06781ae811f44e413587e880c3138c2ac8dc4807f00fc04780611eee018a047c0611f6a091c025803f011e3bc47df8c45044e0f4a047c0611f6a00fc0258ef10a4d0186030803f0e7d0186030866f00c219ac03083d7032208c401f814d0efe05f40b98781011e04f4132826704861d9209ec08f0f0204f4121d01f0726075c2f381050aee32ca0f9c55123f505ce19e817282fb0cfc0b9c1d503ae002c8584061807e05cc0f9866702fa018433691b082fb0e0c8394173859607cc333803f02e6092c0d691a282e700fc3028713059607cc118866107ae19b42ea814d0486))) (q (ReplayFast.packedGroup 6 0xb7c45b88970b0e0a7414d8d7a912b10cc3a8487b8276186a439c3b118d511ee09d847a90cb00fc2d085d08fd71fac1dd83b11de239823f5cc6f1de20ebc63443f595ca31d451a83f5236e0b1416f886123623ce4343912f009635cc7da47c990aa135c54540fb81f60c3a202c0f705190b763f582dd08091f164b890ec8e3b264c4e7447b9de20754019861b1e510fd65728c75146a07c48db82df0f910fc61fa83f11cb50e76218842d0f5d0d268128348811f023c23d43718e3a0dc47cb8ecb07ee33e20e9c1d3073a21943e24871829e01f20a1cad5143e2bb40a18ab690cb0fec683485d884e2a1a419c14f09dd10ae01f842a84af0b544ac825682f305e40b781ae9023184c00c472f8aa21cba20cc41913c5203e16a85b2890f18f42d9446f9e5a0472168c2d11ac2121c237480d8cd2198c30048058cd20bda401c03f22fd1ef67858ebb0f7a0f8466e47fb935244dc40b47ef807e40323f2c7e513e220b23f2c4c309b620923edc7db0fca0fac1fe8d5c8fd7267440b82e3125d1fa66968e35053237823f0cab501ef03ec07b81ae8f930b1443047b38f6633247918e108f671ecc1fc83fb19a51ece71783fd199d08be1178d9e85bb0b7416b881c86933c6c1a440c98f6603223e3c59523c11d9e3b384a48f8b33dc1f48eb28dd3192c51c4405a2562002108c21114710d1620283450dd245cc4b342518f8a094470647c587520ebc71247c186760cbc53447bf81e63ad221cc763111210e444347ab94de1eac21c8a6c8f7b3c2c66d47b98f7239841cb8e688f730e8c1d78e568f6f12c417447b58812415c86b47b38f663fa466947b387c60fac66447779f6a3ebc88544bd897a2b1c44344c989921dda3d6c9db0f122762094c4b1095604a414046138c2637cc3078df68f5315448e3435193be27644cf88cf06a226f23d3c0cf1ea1106e20d91828e0b0a5c3824739934e446a2adc03f0e71074e20a81d2880f101c465426b84d6156a203c329080d1e9628391f68bbb12342ee47a3807e1eca1b1c48906c508be010822e8f3f00fc7bf4277807e09da13dc03f04f502ce05990828f370c042aa8553235e0882358c3310d611e6616a91308f2f0b547b447958b0e457a286c9251236131c3fc45038a06143448a42e585ca24ca047c477011d11ee23d8870811f11f404747818942129428f84608ef71dec43b8a6305ba258a3bfc2d705ba21f23bdc77b05b20b5c406477b909e0b8c4a84777961a135c44044739e3a0aea1cec1d31dbe34441f28ebc83a70e740e9446f88de11cc7634775898e2d723b8c87510ca21dc41a915310dd1db61708adc8ed70b6c16c889c8ed30e9472b4761a2f6135c8c343f587e21d841fa8cda84d309a444547478e8e1da442782c310b91da616682d914991d961f18e6c84f300e42be82788ec30fc472f450d8a1a14445a746178bce185a3afc877098a2b8229ec4c916190dd61ba8c0b07c630421bac3fd07ca325a168c2d106ea20146b045038a7a24642d685010a06243a26fc7e10789074e26f8c4103a512f625e84d711051d763b591028eb7451c89746e985ce1ba23abc0d901a206ba389cfc304151b966e889f48c0b26bc302899c8dc727144cd455b8ab6466c4e9407d80fa0f42352c095012e005a314d19113a5157e2af881c8bd30d348788346825b04b40b342e985d217a441442d58cda199c16a900c8c2b109c3a84605866623222f4c2e92329166e4178505103d157e41783330fd9156e196832b11b10ba625e84d710490b9617289d105c620b2172c2e505d2207229fc9a923e62692293d19d068d137e75e8c4119f112b60c6818f004e3fba224c1a901023c72220c26b11d20cc4479443f864623a2206c317065e23da1f6c095012e0fb2203c317065e239a1f6cf1d002e06bc07d82be87b70eec62b439d87ea0f6c1f68cf4870f2c14761839d070d10168db840505ae0b7c43d4405880a00620f9c12903e5101617482e5108d0fc630a8e7107e23382188c311069510064ac8fdc877331b420083b9075a3982200cc69075631ba1eccf2d01f212821ebd08d16210e7e64d839f1db60ee4648439f873e0e846514395869a38121c9ceb91dcd0e1667683eb1e050e0e8a39178868b200c40382db10210a16701828518a50cfe7018c5303fa360a18ac6a5007e368465c42d5862a40f416a85d4862b0b5406f8fc30ba90b56132843f05963c9401f8fa485973d0481c4285876637e2136cff31df603dc00b426b86520cd419b890284d3223443382a310b10996792825284ab3f4c6e94253807e3c52128c3b51c25093e7928f14848b415412291a510d9091e6f383af1be5091616a8f08829b034c0a64235826e04e460b4225844a2a1a10ec663068d07ce22b84ac829b033479686068133072449e408f88f635da032cf1100dd011601690bc807f011439f808f0cce00fc032808e807f023c022814d00ae0874336803f01a60334337866115ca059c1a6403f811e091410e866f0cda011401f8209040a3c94572912f013207cc1d78e63046a336a04cca1313260262122cfc300890876333808e83a70f646844173897a21ca047c08f0cd200fc047866b2275059e04a8ff0811f05cc0b38045007e091410e867122ca023c90a81f32072074c2bb87a722090876122804502e6059c10290390aee091c127821d1b65) (q (ReplayFast.packedGroup 6 0x402c338906291f31f6c46d80c891d3080c7c847db9a1e0e1415087da91b700fc5a348d5861a01da2e0c5c12101231e135889686eb0dd449348bd9a5a243c60b47059b5238d46f08e131c6634b4244870487a73c543578897059e0f4c0ac88f90542236c12f88e88b1316244bb47cd918e23523d6cdff1c0237e453e8dfa8f1f0cac4d145e5a33e27a2143c287051200343e643359d261eb4751428b85160cd43c788bc8ac73bcc2b185691da101ee03d83070bca10124a3cca303f630ea2d5c94718c109e613c85ab1acd18167198ca303f2366a13cc605054235946918c1d04f23472302cd931da2322c13c8dcc8b570a8476944418ad216ac79e8f3284d709ac220860482ab19940aa852e919323241f58eb692c7101c4afc9bb063e23321c2c38521f924f616a893c8f131e2421f495d98be0e9470d4953883e2a9a04cc2d50131254616a8980883327546b8841913ed253e334852e929b1dd427180fa9297385c6d18ddd0e0a3852359ce011c6238bc6ef87051b4d0d6e359835a929307f471a4317862e0cc44af4947987e314c6318705189d23c647881ff03f630da493cc8918fe0fac6034791807e1e423e0c1e5135911063e084408b37166c41444f589ea1414493493fa0da24fa4a2c03f132905d604f802d02e911ae241846b1c59230e18e8aba866b0cd418e88c2928730040fe8cb4924329fc2608a8a8b5b24842d649418a6a14e429d8b3c927f00b408e492789ea13cc5774921a3ea2a042798a84923f31e40fc8d8c89f713ec490890b124e13e448f4925924a006249dce2b08e238c2108c649042109e60fc82788f4b3f5c83742ad87ce0ab204dd04d013513ee3d284fa80fb16a403e45b185aa16c2382c22d0e0924c619e8fe487db070c1f647d3812a1f4a236c0591b7d09e62e18278855b11b41564169834605a2497c32d15051e4e4e9879313fd23d601f8dfd199a08ac6d248c1881a057c0ae8ca88f5b0e9c63b478f863e24c23c5cfef03191e2619a8407063a23d2089c1150226005a206cd371ca2056c66c4319881a0c623c2c0870f1510be21787ac8b8f1e34191c9f704ea2732145c8c1125e0c8c4a640fb851603ec144443f880e295421f899c87ab00fc3c240798b8e01e41ea443185ee0b12217c4310f1210bc3c744318f1a10c44fb492983ca44ba418c831003122be27988ae923324a448c48bb917646aa499cde51bee0a5c6ec4929925234c414d8e0692530a7414f8d26906323141738830924b23a417387f0923337946fb82a11a49245e07b828689f7296427d461d8caa18720a3c1470101243e0fe8d1a86070c0c0c4490590da135c5644903801a3b5a0c3ce67030d026e04d9154840f081c39f48ff80821e7247bc3b11d6d23ce47983b1231523ce62a83a51c111f6624e88ef08c102de3ec80b701760e32478cc9f03f2366227dcb2b09f62d9a477ce4f0949239e0d484ee8fef1fdc6a88ea1053238fa472c1fb03fe30f2471c5bb14111e061ec878091bf1cd425148dd88c6046c67747dd9c1e385c2368e1084ab43dc12a90ee81e33d2c3ee80ef01e204f246ccd4b1aaa0ecc60d474f80661d3a3fbc7f71a6a0a8472547f7852a0a5c6b742bfa13e3e8407782be801f003c0d581a7030d0956089811504a91dce63b8e8907663a8a124c77304910ea61d487f7075e0eec64047f787523afc1d88c988ee3136c26187f682870d3c0a184d90ee102e605a80b88c1f183c2a443b78b7618721d4c3b707520ed464347aba2f21eac34348cf801640da465cfdf1519174621485d08b5b2a0454545038a0616b23d5c7c321361cd22e3c59523990e763d5839d0b8d23261f283fd1dd123165028a1f05c220d20bac175241121ee43d82c705c226da3d0cf8b19120ffc60342cf8f42309c75883a71da10b2616482cf05b60b0c55542c9859e2a541648adc881b103455888fa917f1e3404388d2859f006453082cf149522ee45d829f052634ca45dcd590522390a3ffc8bb0ffe1fca45dc32f1d19227644e872d05b6212a34bc38b071a156434b44cf89a2133c44548b7807e22ce40f84db13b90eb66f68de7075a3142317ce7d1d0218bc73d47ff86621ffa454c3fd1909169e1fe85a690f7206441682c9102d21ce10582c48b4f00842d348618b22169a224c1ad08911d960d38f99031101e603c81ae8ebf1d94430875f10ed218617082d915e50d161a2886107f60ff473d486199ca0fe467047eb831e40ec328407d861e426c03e47cd8aaa076a3b4caa922c11d9600c8a6305ce213a3afc2db1165134e269876907f21d92269ce631cf60f8473744cb929e2574190896882e71d7c26b8172897f22a445a84bf11750f5e1eb84d3099a132c44547699cbe0f9c72c43459cc6397c1ff8cda85cb21cc3b48c68858b0b143348345058a19c417287ea8f9724fc49d476f87d639aa1a2c2c50cd20d1211ac23514a10216042808b01121dba042c905010a1f321a2c03f058a19c41a28df30776314215ec04b05791dd607b828a8e130eec63e444585aa111215ed12f0f960af2126c0bb04990b7e16f88888beb251c56545ef8eea2dc22a4c5f50a9217ba247c03f227d11ee364871110c911562d18df487eb1c242e842df8b422232162c87b18ea21ec51a813b10f611ec572900b0fd60d148db82df058a0fd443086870e76122c22a848f0cde) (ReplayFast.packedGroup 6 0x2b2404588fc8a7f19c48064531a1ee14be7fa873e8a5b174c2d9452b9e9e40947ad45038cce1e0a222d1810cd245fa221c445088513ee3f684fb09b619a446b44fb89ae234a25bc73f058911a62ca91e888bf1cfc06f445d8e7e038a078c18101e105a606781690279116e34387e488af2b2444382d914d9107616a90ab15a20b3420e82d521560b344a98aac887f0b5420b4299853242ba20cc791007e136c40a4365875e0ec4647433595ba136c396431f9d5e1132186c5f50b4a0c7a185c7c50f950afe468860484a7247c0ff81fb185d00d601a909d00c901160bf80f0806b011401a83a8820316ec8f840459b82019201ac035008a19a40e1893d006a0114176866b00ca00b4067816902fe06043288dc103b6155478b830d112e094c3714035808a19ac03286690202197c13588970c4a046c2488035092e3c8408b8aaf0aa21ec427d839106690406493804481bb0c2c42781b914c50116032909d00ca0afc08d81c3008a24f40228065057e417446780dd0066475408042bf857e0724022841912790afe1b2804500ca0bc41018255057d10663388365083201140328dc104aa231a20cc5230ca10d96022806521ee445c20c80650066076c2a9820321860d944ac821e86cb019484f804521ee0d948204419a1b210646e941018ce2040417844198156044a022c41900ca1a9c04a81c3008a00b478887a52022044c79d81db0aa247ec86a441980ca00b406780d701e205a40d780951e3a16dc178867115c9101e16a8145020a0f4a200c3ed09ae0f4a1f6c03f139a456c4fb43db9622136c44043d7839602c421e80e286a3197c4ca434b869610a442e434b94da10cc53743218642109c21489f68643276421989da863f168c57c430b8376070442342eb85661dd216fc2d51d5d0b460aa82cf89ae039213dc9a9133a267c8df89ae80f70ad403d81ae84f313640724277a0022cc42d08b2c82ab0b547fd82d505bd04c64ae83a307b504ae4cb89d304be27fa084d1170f6d04061c184b680cb055481e806502aa00bc10181090256072433582eb0ce219944ac8f2503b615442a98555212a2534185813109da3c440718fd30202115c7b190d48263118c0988279007e09da13cca010ff6099e190881b138213644e14131819e1054142803f04ce01bc0508351035201d409889891d0909de4a58705076616aa095c10900ca0554101812b1e4a1d0401781db0aa63c9478884ed05aa00fc4ac9095168e31cc13b81c3012a477486c9011002e149420c87bf0fed09de01f8b47028a0c3c18f832b1375084e16a90c4825704240328155005e080c06780d702563c940ed85530426256484a42138aaa4434109828504d6099e04a82670949084e2aa803f042609ac371919921e63fca109c2d5007e2d1c1e985550aa623640828145012a138c10982679f7216dc3c04213a3ba3c1c7424145807e1f34466412b882a04240328155005e080c16086510a46256427885291e4a464c0508073061e04ac14284070f12257c21f412b85aa00fc1e98b4712c600fc46c8105119a1b3c4694109a23e04240328155005e080c4ac8f2503b6154c84a84ed061e256409589bf1a1a0b5405e803f04ce2d1c1bc8278825733bc109410980ca05540178203019e42fc095865103b6154c2aa8109087a3b8c13b91dd23b605140a4845f05a226fc10942778ca20b54050826b22323a1410984e323d5084e0338284821300bc0ed85550aa6084c8ee8f07028a052c0a4845f0496042416889bf0f59084e135877319de140a095d0bf02aa019401782030256076c8c98555027a09dc463809523b616dc22d8469042509de0179193027a076c2aa90bf01ae033c299852b012a16dc78e845d0eea47241258109153626fc142410985aa00fc2f283d3168e1b8c08488d88257198c0aa820300ca256401781db0aa642548c9813d0aaa035c067865f05e21eac78e812b07da117403a852c80cb01940aa90c7075101960328155218e12940aa806507ae3e3c2aa90c7005e080c13b866b0ce2251478a427781ae033c1a685e9012a16dc22e82d104273c54033c2d512d901961eb81551f1e15542a890c7005e080c0fb81850f760d2c1ab81c905d6019417c80cf0eea01bc050806700e6259429884a10d123c5405e803f10ae311416786af0b22084c34e86a904f609dc39c823d0532363c61643d782aa431c32384a50cc6197c805415582aa0f5c01b8f2a87af055416a85b307ae129432181559e4a0f5c0aa84a484cf0b544ac84e282ab3c541eb84a10802095406f8415040600fc4ac82670cd60bac338866502aa14bc434835108a61f6c29f426784060f5c200826687a700fc16a916684cf0b544ac84e304aa43dc06f88f90ece01fc1338409061e0f4a271c03f138e262c4ed426787a2099c1e7440187ae43dc20081c31c1624f2200cf2506ca0f5c1a6864709490f5e87b83d70452037c2a083d7038624f21ebc2d507ae45b416a83d7240e0f5c2b981db0016243c10182f108021eac25b43d7921e445c87b83d7039219ac17581910ce2036c4b384e3243623521ebc90f217e080c16a83d70cbe23722f2c03f0bc90f5e48790bf04060b541eb88dd84d62374142896d807e272c4f4895904be263a1ebc663217e256416a896700fe23e41eb4967862a2652487c90f124f19ac32f834c921f))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0fb8f91196d007e0fb8309003e3e44668401f861207dc00f8fcd1c65007e028833f00ca0c246c3803903ee3bc46c281fd003a15ac11b82d307fa1b4436c86d50da61a4c345867f0dfa1c5c034801f117a00cc7ba8fbd0aaa06cc31680bf1ef6151c14b854b0b1a378478b80f30552078c02680c30471013633f90b70001007e00f815900990146041830900ca07dc7788d8503fa3f3471982d30da21ab402d8da90ab6014202dc1f703aa002c0eb8553203e22f409d83090f3608840a0805b0fd20be484c405185a61b6433f83fd003a014482d431d8c5a3dec2a3854d0b0a17b2184c06503ee3bc41d98d8483fb07f423f88bc83fb07dc7de847d036501960fb80650276318a032c1f718be3bc462a81e1117a12240fe800d005e250c0e68c6107fa0b4c03286d30a9a175c2ed85d90e2e313c62e828d05f21a6c61f8d73067e0a6e11b8f7a839b07dc7e6406598be078445e81fd005e250c0fb8c2b1de23154244856706d215f40e683fd05a61b4436a86d30d5a129c33b86fd0e2e30fc2c78c591f5e075c17c8299189e1e6c19f82a100c907f60fb81d483c307dc80f41b398c625246c441419b02313c0fe8de08057355401583bb183500ae14d81b31a9600ac087cd27021e00fc0f082d50282355c18e8d5107ee0f741f98309064232ac6a78d5307121494873431d9aaa05046ab80d519560ff41f58d4b1a9e0adc14dc3a31a99078616a8d27007e276c69381411aae170c6aa410f821e306a0d9c3af1aa905863318442828335540878c1b1dba0ebc6a5410f87763552076c4fd0c4205040d986cb0d8a1a3c360870f02c2058c7e284e10c723eac07685a1021d021604285e509f5077e18e8ef520e1076685380cd0cf5057681d80af005e3f4c07980ad035a3f8c0ae85510e61024604885ac83a338942bd8e18839f00fc06680cf1e4a1d020d0c02f197605760668f910e0a082a075d00920fa1fe2074c0ab01cf181c39f406d80da355c658815f1ae9031624d8600817f0ff4032406d80da05740ac8d1480db33cc0ad8ea480cb08dc02fc62d0ad23d9202ac0550a9a110202dce350bb6378202ac5690be61b5c16940479846319414c8ca48077081439f401b80e63d1a003c00700760f9c1f18f251d91001e01d83eb07ba0f8c7928cfb1d7e001c0788d64800f00ec1f183eb19f6429c01d83e307d633ec1ee8ebf0c5e3a2c02380071cc20a6c7688e610c3640ca003c007190e082402d8fd502e205ec02f4007858209846e4806d039e3a2c0178bcb17920dac00d813500ca07648158d9103ee00e470990cd047a1a8434e8679000e1a5402a80e701d203ac0f081df017e03140d0857f0d75019674582611b9208b476880651c8a384c2b88ec50bc23d3c6c882a9007207e4866823d1e3e077a032c2a101d6176c0e8404787c60fac67d83dd1d7e0354643801b1c26033c06b862f1d1600bc8c9813d00ca055c04a90a71da2140c31682a11e5e3b1407c8017008e296c09a865c80cb384c01787430cba429c032465d8ac619941e9406581aa321c08180648c5f06148538f9f1b8e03546438fa11aca18bc032c1331cc201947c8462f8c8e158a2b8c0ed05421c9479b403b8076342c2ce8f2511910fbe2a0863f0a6500ee1f78f251d6e0fe477283b1007632521f7c3ef1dc2035464a8f2511ed122e2458f3a87df3c941f7456382aa0b547ff448583861f4a18ec4850639157e05a8a568a0716742b144c785aa131a0b3c1c302cd134e3ff855e86a70d4c304865c88430b54210435986b21cfa263c573212112764d68442881b23042068ce102b2350a1d5c57120e90c761f086e68613352c1d58d54821b1aac105401f803e477c0ac80050219099e06a803a805700ac7ed4025804a1df20bac40920c103f607e8667024719b43f740fd81fa3b7412840fd9e4a0ea201dc79d209e00ec01e8fb8813b098404f802d013a01d48368175207640f40bf81810ca23f8c2aa8f25127e127407e86710cd23f7c50c828d214204bc17888450c5e134c55d8aa514e6048c56740fd83023c9481d893f093a00b404e807502ea41b481e817f1fc615547c880fd0c363f2c10482ef2142092428184a911e503f6792903b093a118c3288fe30aaa03f4097845309523c5c184831d04ce39242638e828b5b376c70382931bc9131e86f88c284cf099c742431d8ca21fec2d6803f0d65099e18e833704cd0c76500831d157e21ac26c8ac081fb194489480fd109a1f64742833721360c744358ac1098e2af2344d1f90a0a22ba14ec3811e290a3e0c08650812324cc147829d0121050e07e8689028518be3178e551ca218ac72946e58cc61b923b9ca8705aa1eba3b7c0af08b90c260a488cb06111db601a82f6836306c40d9881c87270e4c73a876f19bd0c5e18b91008ed7114c28b90248ecf0774897471b8cd2460234fc0d511fd02467268f250121193e7cf864f101d19ee01a8f9081230ebc723406980d21a7c33d87171f4e02441938cc68e0b082401a46e391ca3672367c06b1fce1c6c7f046af9062231416d82d910811aa644e86a90ed61db2354c01905ce2982344c4f3114228348294303860641b414643038606063a312c5390a6e2c5202fc02501aa017a302ce6506f511ae3ee846b127508be6fa8cc5045e379a2fac75d068904b60968f0c8bcb1e144eb45ab939a) (q (ReplayFast.packedGroup 6 0x14dc29a83e10a2507960f180bb03ca16cc0fd90611f6a19943c141fb807e027c0fbc5370a6a1b920f2c1e3063e2ea20f1c5d30cda2ea405d803f05aa14ec29a89e11f6a19bc4c840bb81762ea405d84c700e6482c56d8ba501972ddc1d98bae817700fc263853501763abc4fb878d04ea16cc33289cc8177174c7f5803f098e01cc905853b0a6a2f0c33689e10176032c01281cd96f60ecc5f441bd839a2fec0f18b83037a2e4c86481e5179d075e2a08442837b06f40eb41e587662fe20dec1bd17c62b4c15b8bd903c60e945c141bd837a3c945e741bd87ca06f20f1c1cd17f63b740ebcbcf075e2fe20e6cbf9039a0eec5c141d387c60f020e6c1cd1726074c5e783fd0379074e5698bf903a62f8c15b83a317b1074e0e68b9307d606f20e6c1cd17c6074c5fa83e70379074e1338ad2839b2b4c06a8024837b01445d841b78a6a2b24334847483171ce44d58a6f0b4a2a3a0a4c1f70e7e0b041624141800e3dca09dc149067a062a03cc37100f2074a088c36502220e941d18c8682231c24756404980920e32059c47b0379019e01f914e80a7019c02980b312e6135c40540b38222019c029880b03720b544ba814101661b24388866312f204ec214896a8277219433485888167123c331897880a70b5409d80531136135c5a54053822204ec059805305ae0b8c42540b3838206e444c40538276050416a811100ce02cc1aa86c90e22014c44c843321ea2ca2029c2d50222019c05983550d8e1a640298587040104ee0a082d50222019c059813b107228c40dc82e30e7e0d541eb86c9145a1c443ca413b827619a476a413b836e073409d81b903ae1ca433186cd04c6227a09dc2d501660d5436487110f2a161c09d8afc83af1e5444741cd85aa226c3349162836f10f40e5876e8283208c26b871b13cd02ce01f89e904e224da033c1110282019c059803f1046136c4f58669100602ca0d9c1671ba502ce059837d1e2902ce1ac836f0166091a05bc3af1bcd02ce89a80b680cf0504088835700ce06cc0598803036e0b0489a81e2836f06dc4d6843f0e0a37b20dbc20501bd02ce0888141036606dc059803f1d5502ce0598067036625640f28035039a012c0eb8ded18a20e846f441d786ae107462d83a51c31073605b8f5f21ce0eb20dbc1cd028106ce05980670146016405787431b5502de0d9885b0586212a033c0b7036e02cc21e835700ce075c0fcc03f0889075e16a861b0c2646041ed8b511cee106c59c4067815e00d410383892342019c7d240b7816e00d4103849c816f186c80540b3815e092c059820521fd02ce0f381d7016602bc1ab81f91ba6059c05b8777043a1e620fcc1d701663fd406a81c3015e06bc0e180af06ae04fc1a386470869078e30d82c883af25640e180af027e02cc0db81e503ce245c0eb81e11ba600d40b38f3b117602dc42589a3036600fc8c241e183863fd406a818683af07a487f89550712435c5a040b3838602bc0a4895903ce075c059813f0c9a09b20ebc95903ce02bc16a8341039a374c0b385b3006a079479280b705ca06cc42b8155104507361028958836f25641ab89bf036e02cc0e681d583aa0ca41988a7a83ab27b419689a2839b070c05784851f76374c07b8606836f06dc197878e836f13ec19488ec83670b641668a4a832b1c2c0284141828206543348a2e832b135c41c41419466136c41c413b8b461742088c1110cd604ea09fc46f004e00b406d413b82221cb43388b4c82230cd4088866915b1044626b872c81e700fc2d08d48818704fc17e40bf923a1ff2046cfb108a62722034c1b706850196653831509f5017e63081331a5d016e210841680ab186401a405180a219a445b4051807e3d9a026c2691091011e26c87f4807314248ff401f911613544434005801a0a0c239400388121a5a000c1f70e7e07dc00f803f009a00e4010805100b600040fd80031f9a0afc2e182d307fa400c368886118661ab4614901f0276075c7d78c150dc61e6c17c82991859000e00f800103f601342b3805b00a200e4010803f03ee094c0e682bf0b860b4c1fe85a720061b4436a86d310c2153461986910dfa1c5c614831d0a8e1b8c3188fbd205623c460a800d050230d417984508003016c0288039009a007c0fb804700023f344a3400184a630e40108083007e07dc16983fd0da21b64349868b0cfe01543718fbd2056308c7c6800d23be0004001800504b209cc08885a7052a152c63281e305522ad202ac2d30da61c5c36a86fd0db219fc368869307fa008401f81f700be01544568f7b052e308c139825b0a9631947ba808d0aaa000c78b82a903c5011e00f805b1872014401c804d03ee3f3415f82d30da21bcc35681951896407c09d81d703aa154c3cd800b0cfa011a02dc01f03ee016c09d86e280b7007c0ff81f9009a00e402880c103c2347c01f81f700b6094c02a8fcd1b35015615083fd0c5a015202dc0211f9a366c16983fd0da21b64356867f20b642246bf8d971f5e0be418082991b150146026801f03ee016c0ff81f908fe014468f405b809a007c02d806508fe308a032c1f700a1016e026801f03ee07ec23f8c1500a33ef423e86e2809b007c0fb804d03fe07e47788d90809b007c0fb804d03f63bc4618404d83ee3bc464340398072007c0fb804d03f63e445fe404d807207dc7c88c0e8073) (ReplayFast.packedGroup 6 0x23c25280cb026a034c58680e7075e03c406a8b9081e32df41fc8b8081cf005c0428b8901aa2de2069c43d0cd2136c59c40cb8a7614d444c843d111d027e00b81bd0a6e14e429a80d301ce032c0788b970902027c06a8b79026a03d444c88ab08a6228a07ac53b0a6e10f44488517111d027e07a809f01a503c60658e7301a5032e06980e701962e5c0788016819706f407380cb178a113c348872b0bb202ec5e68f37177203fc2f88bca81ff039c06981bd053e2ed47cf87051f2103d60de80bb01ce2f340698185177218b40c08b970902098c07a85250cc627b207ac5370a6a27d429089fa81cf039c1d883af16fd039e00b826701a7021404dc21d171100c60e986db22ad0076042821c802f06f400b8481173202145c68017003a06f42338e7317c9005e00e8085171a02ec5f581bd002e2f0c018809b17ca113c37886910dba1cac79d849717323cdc5dd801b030a2e8c2c990e717b5026e00e8085171a005c2458bc2802f07340428b8d005e00740de80bb17d615a429b80e7173203d45f2809b02ae05ec0b881850e922eec3168363176603fc00b915500e62f6c5d183e3045a12ea04dc1e507c62f6c03a809b019a034c39f80f90c0d03d60178537089e1a44859872b17b63cdc03a8f471775039e0428b8d005e00740c0809d02ba034c798401d837a02ec5f58569010a2e345f3823d02322f0c1fc8e9923822f9437c86fb1e4e1b540e9837b1e662f6c00e8b9900ea2dec04e80f501cd046604290c71719021604281bd01762fac08c8be70c56064c1104119810a06f405d8beb023207fc5e14119823235045f24119823208867928bc2823300841364085837a08e4042802107fa1bfc12d81bd0472046404280210ad20ff41bd86d50df6088414a81bd0472046404282730c5a00842b483fd06f61b5437d822103c60a840288ba6854314dc29a84e504022c2c58f85250876242459083af00a2470c32d86570a6e1bac2e781b70e4219ac3878b231f5629aa139c0210ad20ff41bd86d50df6088429b853504e60a542728b0b164a148c58f4295875e2fc2139c56903c607da042cf2504e604640de82390ad214dc29a8bc1052a2f141b685d9089e19d4042844308122efc150908b0eaa2e842c8854f0af62f2a150c273178202140de8239052a2f142218409177e102c08c844f0de21bbc1108bc70a7214d427383cd054214741548b4485432f1422786f10dde08845e385390a6a0a8428f82b1162e2d7448d859f010e2d6416a87de85632efc154d1b9035e16dc5e58029074e2de2150c535161a2d3c2d289e6810b06f411c8119052a2f1422786f10dde08845e3827317820a8433180848543046414a8273178214ec29b853905422d0c14c8b32854308e408c81bd052a2f14227827317820bfc37886ef04422f1c2a184a10a4a0f647d040858a76145c28d829b010a2cec488859f010e2cdc16a87d4810b146c28b843d01090a6e29d853916122bf414cc40909550a561398bc1023208e40de8539052a2f1c31583ff23821bec38c872317420a6484586631626114c58e42998a6a09a458642978a7614d44a0845316690a561398bc10a82110c140c40903fa2efa13ac40903ad09ce11c83eb1e4a07ea134c5370a7214d458b8453163d04660de8463047a046423e91c523122f1a08cc463047206f4134847d04e646cc07a8119178241fc2ae88cf21c90466231853b0b1e0fac1588f270e2a046414d8bb884e7118c23e8481217e2e5a134c26908fa032a136c3fd0dfd09a623190be84c700fc5d2425b80a22eaa12cc5390a6a2c5a129c3eb07fa2f0211ec479037901ae035853b0a6e0fa48de8246847302ec11c8bcd047a2e042bc80bb047240bc5e6423d81760eec5fb4239817608ae1d78bf684430ffc8e042018a7614dc29c8aff1602114c57e41fb80a22e920f2c051175102ee0fd81e51e4a02ec0de82010ada11f40f1821d875e2e42100d09d172d07f61d18bca83f73c940fe8bc103ef0ebc5ef41e59e4a07f405d81bd044207941d78bc083cb06f405d81fd1e4a12040fd806b043a14ec29b81f70dbe0f242c581e483ef08740fd82210aca0804035853b0a6e1bf437d8247178e07dc370859307922e842a6823904562ee211cc2a10be107de11c81f6845715cc84b41f78d46159410086fb048e2f1c29a8ba103ee3d0c16a8ba5007e1bdc11e8b9f12b62de4060866d0f1907de5d08bb902b208ac27d81f70a59091e29b853507d214520fdc221043a2e245c581fb0dbe164c5c282398b2e07920fdc5d30df61bf424485b30c4e07ec5c78f43170e0a843074221972212045ef8bcb0ada078a10ecb8d17b62f0c2b682018912078a0fec1fd03fe2f0c3e38661075507fe1d78be8832714dc29a819307f6120c73c41fd8b2a07962b9893483c70f941e186db2149047e1cb8bd28197119c5e240bb83c602ec29a85b30196418408f8fb50cc607fa08fcba903ca432406a8f148197078c2d990c901962e9401f81f703fa047c0498b9683fb198c29b85390a6a27bc8e789f4819707940fe80d50176078c2d985350cc6110c7da80cb03ff19941f641fda1922f6c5e181bd03fa120c238848917ce2f947398b9883fb02ec5d185930dbe1bec33a86fd037a078c2d9862703ca113c5f281fb17ce193c7398bbb17320a842a48fbf0e0a2fa43088bb683f7))) (q (ReplayFast.packedGroup 6 0x13a042c0bb002e008c0658020806300b40428002804300b400180210062021623f8477173500c600e802101e2021c1e186df0df6000c00e81e30ace00b45f882471739008603480850a32145c278802d0006007404383e500a20ebc010847f1729008600e800307ca014403480230042005c2f1865b0cae14ec0188afd1626172c21d8b0e810f07dc0014085803a000c07380690046000c8e1865b0a7614dc0cc819f00a22c0421d843d16421f3c1d783b10d0901a600185370a6a021407a85370a6a02145a485370a6a0214001801d163e0fec0448069010d022601185370a6a14ec0428b3f081214e45aa8003002e047c24684aa80d3021403480170a6e14d458f90b501e1021e29b85350a7602140948b3e810b14d40448539162e021c04284f100d2008c00b85e30cae022c04f91d10d0e2ae455080d30a3a2cac19386370e7a1af4061827f14d9034e00b802300d20fbc042409f891a0fba045c535011214ec5818539162e021401184e5053102260438069003a14d4045808905aa22fa044c0230886007400183fd010a008c00b808907961024380809e811300740738002810f021403480230006005c29d85390a6a242c48d891306f2245424684ab095e1024473408580d2000c00e8535010a022404380d71215022600e82d5000614d406b87d0810f007404380510232007404380fe810b14ec29a8085160614d4044808501a6041c586826909d1041e29a8069110e242c01f802d020e2e52069c0850046102426485390a6a2c5c13484eb035212ca042c01701e211a4042408980d213ec044802d003a034c0ac8051175a056c5ca41598006007400b83fb01e202145de83cb0dd10226034802d0006007429d853512262c0c449808907f6041c5cd411982b62eb207fc051005a2e52069c02d003a05640af8b9a811300b400183770a7614d414b849f166901ae00e91c30cb6056c0ac8bd300d61baa034c0d3005a470c29b8199033e14d4044818f086a0c4c07f8085163e01440a58f550312221c3e881c5036e0d84365868300d103fe0168089031e005c29b85350ade192c2da85951f960462044c01701fe19242ce84f10006178c8e1865b0cae14dc29a815d163e2d9c31987450e2202245b283af0b91022629a8537003a0b543f1808913e9057600b80ff0046147c2e9821081ff034c29a81290a3e14f4011800301fe0072094c0230006007429b8535163e03fe1f283fd17c2102404fc39717ad00b6094802d013e05740788017003a000c1f283fd17c2192484380ff206a13ba0aec02d0a6a14f4094c0ff013e005c24c849309d103fe016809f002e14dc29a80ff093204660788b1e81ff14dc29a802d1692000c07ac379163d00b604f80230006005c29b802d0932124c33880f101ea10ec0db805109d222143128b210d0e04641668a9e81eb027c00b802d093203c429d853901ea023457f40f5813e005c016849901e214ec29b8b0081e3000c00e83e507f62f72016c09f0006007401680e787ca07da016c02d013e286408d402d8a6e00b204fc09f01e2203400b409f813e039c042853b0a6a2c0c0118409013e039c042825900060ddc00b80f5205a157c8098027022103d60118409013e039c04284ab04b103c6011809f01ce021400b849301e203fc07a4119a386196c0cc83af214503fe29d8537095610240468b0081eb470c32d853904b219c40288b190c4a2b1481286691e362c6c8e983191f6d03c604f80e7010a14e429a80f10cda2c5a078c66d013e039c042802300060ddc29d85370a6a2c0c58f84090abe12d40f99205078e0442073c023002e032e2ca80ca81af0fec14a40cb8ade18f42e985ae813f008c00b849902ca032c204809f0876035c05d86490b2a28e206bc01d00060ff4011829b08ca2f440358bee813f005c24c8003013e008c06584090252005a065c0cb01a7110c01140cb8a82008a05dc22b0005027e29c8535162e0de45a24085800600741fe83fb17e501ae1cc8002804707fc001cf251796021400e809f00462f341dd8b7908c62f1c5e1801707462efc0018bc100d62e5c01390ac800716542048003011a0f3a011c59d0045027e5e180230ba6027a011c01d010a008c5e3409f810a00745e380170c7a005c2b790450bfa2f0433483e90991021600b8085179a19242d98085179a174c5e14085810a075c5e1409b87762f2a042c01d010a094c0fd408585022f0a016cb0b09a22212012c51b0296071c0c44023979a0ffc0fd401d8136005c2ba902f17220eec5ba40179e4a06f404f8017003a472a00bc017003b0ec400e4017810a2e24016809d037a005c05d8bcd013e2f1c0658bc10c56007429d853500462efc20484a5166a198c59d4023874e2f2a00ec02d013e021405d81bd003a2e245e68bc716f2008c06580251781032e1f391ba8047007404f80f4803b06f423e801d005a027c0658b7d004602745cd40238176027c5f98017004600c45ee80750f6a047a065c0bb037a032c01180d30455032e016801d075e02745ce402d813e00b4073801d002e02ec078402d8196027c00b8085017606f429c83b117122f345e38b9701ae033c315802d174a3cb401f811d1e623d240b49151025a27ca07ad1cb0379034e2b680d281e303545bb80f100a1034e1fc86052381032e081809f002e021405d853b0a6a) (q (ReplayFast.packedGroup 6 0x197c007909f1dfa256431f863d004a072c005803700fe00cc3858195194e0a1447d832911d5003601680250346069409e841503961904332800f0582177c85d8735051a0a24865800d002a004c4ac822320b2197c2ac88330c7e011c71c8390808f0b54802841300c100b601281a30c82177c187828d001a076a012c63d0bbe190401287e1080a0ad40d78307005a3e3c87b402d988e1cfa012c1ab008e3c9400786410bbe01a407d830f056642ec03a80250bf20bb40498001051600aa012c7350cca003c27d81b1016202ac0d582c104fa178c012802d02f901d62ef81ab0c8201a4187828d001a003c0d6806e80d302ac0d680471e4a177c034866500ee186477e82f70cc6013c019c66505e20a0c17b86070066037a023cf250bbe01a4320800f007e01d403f8079039e032430c8fe30cc618fc653890b008e243203cc07b0fc101d67c7831480d3256405782ea80c320ec0a18ca70a1900ce17882b50c823924016870b00fa10243db402d8bbe180c246845a804b0c640124027804e00fc2fa84e2804f1ecc52e874a804b014427d881f133e271c082835b0549008e3fe87f305b61fc2007c00f0c7a008a001c00306a5008e011800f214e19043f540238c7e003e00780230cca00b401380250066060c29480790e9e0242013c079004d00ce01286470cc2008c03c800f0cca1e0c48c80278cbe2042012c025001e01e401186650c4e055c01380330ca2197c79283410cc20a1c3c18d2900c2129416440619bce37dc69283631bb100ce32280250ae63e3c0c7402d8cc21e0a013c025004e40f4322818e804f009400780790046199431381570ca2197c79283410cc2086c3c18d29004e3e3c0178555005a379c6f88df71a4a37cc1b18dd90e6a37bc3be85d903be37aa016c02f005a3ce415d84730d52049c03a84a31ba21182016c73523ce1aa2013cd2902ae10d411786a911be0aea012c00f004619943318661213a19440128f250f06112c0308ef6804b42743288025004e05dc0b58023005a240c05c402d80d206ba012d09d0ca205dc0b58341005a008c01280790cbe003c33286610f06055c01980b51e4a3f8c10d87b30aa215541058081217237141e68f3921422974235822e806742743288341001e01e4012803302ee05ac7f185510aaa082c85c84731b890216020820a801f0214330800e810b01e430f8024801f01e401186650cc6003c1a08085108a2acc22587d70fde37b2042c0790c35003e007865100f2008c33286630cbe211418f8085007e0f542178e3b0ce62d7a042cded073a427448c400f8cc202140438f5f0c8e14a401186630c4e055c3eb90bf0116026c3d491ef213a15cc007409b87be014470e8dfd1c1a389c66682370d9d022e017906d04c20922044c3bf133d021e29090d309b9021633080231f5901e6330866300461134792802504120ea2034c03d16ad009625b86652051008e01290a700f201a40118025019e025404b80d503861994328834102de02142ab8f8f1f223ddc2a892130415021606a803080f340f401240698cc6008c0128529012e02540678fb90b6e197c25c40259e4a0092018c65f0ed900960e18663127a009401881830a52008c39f80d103c100c60e180311e0206342978dd2806300c43328663068201a40358fb5098e3ebc0ca406b85aa1002034c161004500c60188dd30046198c05884428063198c011873f00ae070c25680d1004a45247f68059023a0d04332815708861914018821b040a26b2018c7b308c608bc32f8a5c804b00942988228804b070c331893d0e7e016402b86472045008e0e1802321d600940c4864721dd00960e1802301c202ac057845f01be01648758749219e009433191d51f7600c4294818300ee23d48bf40318386008c07080ab08be037c02c90eb0e923c948678663022640c47e08079099100b60bf828e8047008c056802d00620e3c2c081a0809f03340ec820a8063008c0668f2521a9008e0118095005a070c22e80e30c0e03dc7dd8057012e3db41c690d10aa640bc1c34023838611740718057005a025404b8f6d071a3fd40a6802323ba14a41bf83868047070c22e80e3012a0094016860701ee36b407c8fc107a2015c04b8f6d071a198c0c2802305d200fc71381d11c46387471090a7055a38a2016c1c3006100960e18663004a00b4018c0b108ba038c027816f030a015c0588095012e070c3038f6d01f2103c2758030809f015c0588095012e070c0a68ff51eda4774207852100633d742088559209100b6331843e804b0384058843e8047070c81e823101c1008601f893913ee09c44e6401d807e0b54415881d07a609c489a8800802f16542d8877c8007005c001801d16fd005e1d780168007005c0ff80030d3e005c01083af17a900761d880178042000c00b801d204e2efa00ec003003a2f0c011869f16f1008e00e809a80430e5c0fe801d802e15d41c08003803a0e5c001401d8042008c00e8003075e09d45ea401d805a000c00e83af1739007600e8003010a0ff40348023006210ec21e8024806300c4016800306ee14ec57e8201093d009600e8003010a0ff403480310042008c2238409004a013c33483da804b0074001808507fa01a433881b700a200b429c8625163200940358906809f19c40db8051238614dc0cf8a89011a221454f87cf059a) (ReplayFast.packedGroup 6 0x17a4135903b00fa043a049c03f05aa0c82044c01d226a00fc04489b70cd626c4049915d1031024e00c803f003a44d404489b70cbe007489a803f133200fc00e9135137202244db80930cd626c440c81b9065a182c36386b501360a9c2f1861a8137007489a803f011226dc40c895903ce02bc08284fb036619a44d984c11369024e02a801c811300fc00e913509b6206203fc03f0f2501c603291d880df0dd41dd814080cb0194034cf91214e1c12032c1c9229219c449e405b8b3e179c03287370b92194c02d40658bce196432a87330c2d016e7c1863480af04d4697403380a200ae7928250804f238450d87a31475006616a80270066006433282d1229200640e483670cd61cfc3328033007e009c7e180591bea28d48058ae50f6203a43038779035e04bc0158cbb1c6d00ae14f82931a5e19cc6f14019806600fc7e1802722920064015873f00b238cc38e83af0c360aac70a402b8056168c482402b85aa287200cc033007e45240138fc3005600646f983b500563f0c0138033003200fc8a48ded01aa3c946898760803300fc39f82d50ebe29744229109084e168c7138e330886160c3e080190d5e0ca4080402b806600fc8a480271f860b54037800f00560b446fa402b80de003c7e19149006601940348347007e009c16a802b03160d2c02b82cd01ba1cfc16a8e270886016c5268a870f82238c64e405b89ae015e42788551092141430a402b8e7e3fd4007803f00b20b5416c82c302aa00ac20a844301aa1d5c02b87c11e3a016c45a8457116220f42dd8f81193a3e1438f819711563dac11f83cd041a112202dc75109e21a241e68fb280af1d1c42c89e510c500ae0078155007e1cfc02b80591c4e016c0588e8f00561d1a034c03f05aa01a2037c065006600fc8a48fc305aa197c1a680699bca38140aa82d90315019601983290662019432f826a80cb009c00787c88067452401380330cd6019416a83211e7e186c32f85e309ae207440f859b0ac620bc0e083c5065a4072032c0330cd645240138fc305aa26a441489cd05b245fc30d865f0bf6039481791151cfd00ce013900c80570b54219842709ae2222013d149004e00cc45285a900563f0c0328f250e16032429281f880cb3c9401988a50ce201943348a5c80cb01441658ef8806702b4015c0270e7e016480c86710cc60d34135873f00b2072c013806900563f0c45280330b520192034d0c11e62045c07781ab015e2352032c06500c100ce01388a50b5219c4331834d04d63f0c16a8033020a019444680691111019679283848067040c45282d5031601b474d8e05007e024c28b8088804f198c338873f03963f0c02b805905aa01bc452802704d60d3418a84fb006606a40d58871029e48040158065020a062c0448e9a80cb0b54415881f08062082019c02700de3f0c3388663069a0c5427d82d504d6229439f8059006603a41e3846d1b5600ac049807100ca01b40c58f77080d01c613a85171d06090c1e740338ce2198c013834d1f86005403f803300e2034428b811b015501fe013806f1f8619c4331834d062a13ec13581cb05aa475c0688d69005601b4206809b0522062a038c06f114a0f447e186710cc6009c1a6831504d60b5401980d10b82253c4ed875d072500ce3388663004e0d34135806f114a072c39f8059035e373c7928e82804f01bc39f805700b205b406880270066150403f40278cc619c40e5806f0e7e3fd40b680d101420d1c17c88a51f86015c02c82d508c614943348e0b00e211b487480b5155e14ac2488753004d02d67e1873f00b20b545f683cf0486009a050c1870a4a0632038c525152101be33186710e7e072c02b80cd016a01bc29286a500ea03dc874406f81aa02d433486630ce2072c39f805904d60d3435380a100de01c47c48f251682012425491fb0e5e128205ac0cd01aa198c3388fc3006602b41a680aa815b03540b640ab85aa09ac01585c10215027e16a916c8137034406a80d901ee39040ad8cd6802f00bc00b409189ae1e32046c5170119022e293818e810f135c1f640858ee202fa040c0951e3a05e203fc1c30b3101f609b8c6680f30c5c265407783561d92010c0771a8e008469c8079218e32a203bcfc318320eec6a240218042351c7e180768043008403bc3b11831008603b8ca9004234fc133807c80ef0ff403b407d9a4a3c9403e8ca91a8634e41fd805080fb01f469c8d43004234fc03f8d2500a20f8469e81751a763f0c1cd8c1880ff350c03e8d391a8e0fe403b407d9a8601f469e90c91a8e0f9c03b407d804234fc15b8d3b07463512010cd45082a008203cc0791a8901ee0e2813a80f301dc1f583fd07ee34f469c8d3f056e0e8c69d407780a23492010c3b51a7d007601086710039008600e803f0cd6403200ec07705aa1cfc03c89510396095c010801d00f201dc39f803f12a2072c084401d9e32135c00e407980ee1cfc16288e904ad01de13786670e7e10c203ac1c314ee1a940c781150f1501a631385bf0b66207c2d0806100a20cec1ca40618fea136c03084d70fe9018648686691215011e3cf83371f06401a01bc4c71eed00ce08d81c3027d00b601683b1075e328a016cecf07763222012c2d5010a0432009c4cf07b500363e185dc801715dc0058f95214e037a005c02d001a00940d181a50eae04f40ed86410cca)))) (q (q (ReplayFast.packedGroup 6 0xb8404d40bf8a0a000a05dc2d50ac2168c34640b9990204cc6af40b58172226c26b80b48173458c44d40b58cd22d2a03bc0770ba603f403bceaf016a01dc02a80b9005501de03b85b281730c7c05ac487016902de00c80de816b1c147e640778ce23f34177866100ca113403b40b38ce22012056c66705ed023e252808f00a502ae01f85a100bd004612e84c5107d0026004801103de1a02003c007014f170c01f807a814b0b9c59640a18b7647f204eca23098628a2046c2d5044d020e27c82fa80f720ac89689f709b619a44fe4013a002004a037c11104ea01ba033c7a100cd01de3f7802a80e301a404e4067981a22a4650405986560ca427d403380ce0162006c48d001900560d28032800b00540024067806e0f4a026c03f23c500ce0d6812c803f097c1db401384ee2772001c01f1112000c443805100ce00cc7fe801310da22340308333112900ce033888d002621b4055804d002621b4001888700a200cc3a8404d8006221c033888d0a02220434490e10979004e001888700ce223400f888900a2207c2d080130ec6013441b807b00e2020c0538fb510fd01c603d881f0006221c033888d003e22240098763018e01840e285a100e2219c192862319861a24538888108b213c40a5808d1092013441b84390b66062403b8115035e02840898f1d0086216412687868143000c443881f00261d8c00f888900ce22340388867064a29c444085a10c46330c27880c700c2013441b807700f61a240a383bd079a108c43f407b903e000c4438067111a007c44480130ec6031c03085a100e2219c1928623198613c43448faf1f9501c60268837103e000c4438067111a007c44480130ec6031c03080a1042a01c4278850100f624c4440906f022501c640f8003110e019c446801f1112004c03887628143207c001888700ce223400f888900261d8c06380611b2a1a24038c70d1091013640f8003110e019c446801f1112004c3b180c700c210e42d080510b76029410781bf041a219c6ca86888027019c446801f1112207c2d085b30006221c02880130cd600cc050806110920cdc702833d10ce01341078853106d004e033888d003e222440f85a10b66014440480ad00c2052400980af0e7e37d40348dd2802702b40308033103e019c446801f111220dc1078867067a01c405680610066207c033888d003e222441b820f10ce0cf42d085b300263a7a056c067111a007c444881f0006221c01980a1867606d428485a101e619544b040338006221c00f84331111004e19b88488007000c33480128007019c446801f1112028400187630ce221b440f80b50165000e001867110d9000e00f8889006610f443f85b9014201441ab80ad0cd2222c261918d11061ca438886cd06ba0b044b782451252000a05ac5830cd2222a056c067111a02ae196884881431054338886d01423fdc03040a1882a007c44484370ec619a444581cb08c6019c44680511fb20ccc07688850a2e1512033c6630156207c050886d003e22244438433001e018403384f7097a45bc44240ab8cbe004a050c66b0141028e226802a811b42e4181401f8cce19b400f4003811a22140288663111a18847ec800300c221647fb8a8903e244bc0f681eb21090286338876081371ff416c8900812700fc095409185b2274a00bc573002d01c633880710899021e01f8df3007e3c9405b407380e600fc043900c811301cc31381230071021e039862709b6048c3388039807e27f43f389d10072447203ec2d500720fb2039c03f0cd201cc33584d70cce0c8a039c0730cd200fc04840738cd2189c16a80390cd6021a02ac05909ae015202cc03f14ce20aa02ac03f0b8d00de00e8959040600e40078665003200744ac81e903ce3ddc89a8037007e01542b08f2505ca0ee41c7840900a20bd478240558cbe00e602a80390ce21fba01cc055003a44d4178801900aa00fc01c801d226a40fc4ac81e903ce1fbc05190851e4a0b9201cc9590076022401f8055105a1824417801d12b2079c0ee8f77015e44d401c808300b23d8440b841510f60a8c40d807309f60ce433885bd105101ce0e481670ed2449202cc055007e20bc01c8083011220b43048f77041a00744ac81e703ba02bc89a856100b2059c8904059903a20bc27d84d303620d7c36386cb0d861ae434786bd20420abc37a88250336206c0b18c8d0a1e13f441488230ed6209a01cc0af003a44d401f819101b6374c06f8561103a072c27d8415007220a202ac01d12b207a47bb803f00aa20bc334882900b201f403982150432206c24a8093040e186a049c0af1ba6024a03ec0590cd600fc02a881d0cd220a40e0882f011201f4412809b1036049440b40939eee083401f84fb01261afa04dc019003a25640f480591eee085c24a80350c3501f601f8829003a19ac40e808912b2079c05787b10c0e06cc27d809300720b0c40b4059803a19ac01f8055103a19a441481c105aa20ac417895903ce3ddc05780370476014c28080510ac61adc381870f0636206c10a842b00fa01641c481510b6e1d5c2e2407d807e20bc40e80510ac620a428082d51056070435b87030e1e0c6c40d87070e2210b40d984d30a66410c7e78ca11d4a3bb44138655060a3d642e4904b074e3b6202ac01d0032015400c807d0466397203ec0190386069433580af0c36) (q (ReplayFast.packedGroup 6 0x1dc7928019082a00245348a8b151e215417182cd12ae294c86d800b141e16ec0508139099a029c6a4831304d61e840ea801300e9002e03b8019015e1d4c090802f00bd002600582d5000a062c00d809b000e01dc0008019082a00b40578015066227943bd8747109e2a1c3a98009024202ac017c7a701b50056002801b01360b540c5800b005a01dc000801914c6299442380150a0a070c72e80ab030238ba016c01b0002037420a82d5017a00b45318a65140a14142dd80f2805b0cc44f280d08017006c000800501ba026c16a807b133a26a440b89af05ba21448ae85bb226a261a002c01b0002001401b806a800b001c03b802d000a002c2d28df4801700140168007003601dc16a800b061a37d2005c0050002105416a802f16de0d3c05c84f109e6002a017c02d000a001c03b8454800b00b400d8001082a0b54002877f005e0b6416183290ac6204c45a88b910c61d4489a8034805f006c3bf8001082a0b541868af512d22be443e81bb058e2a7401c84c11a922b9c017873b09e900e616a8af90b7644d451040058036000416a803905b2010c3bd874715e200142dd91351435001601c82d905aa006c000804315e21d1c3bd800721b600b419b85a5082a3e142e68ae90e4e1c84347870f0a162b6400288fd0a2245aa002c007003601dc79280190a3e01d41a380050d4a04e4033404380720b6401683370b4a006c000841505aa14140dd84cd1fa21094024865501e6217c575873b042500e6016801b0002006420a82d50072005443c8149100e010c2dc85bb10de20d4058824b03ce06cc0b9404390ee141419b8f85008e21d42f5872d21c205ca01cc02d066e1694003801b0002105416a89e50ef61d1c86d88b100721e7c7c291970e4e1c844558197114e1bb4387850b1132147c03a83471f6600141de86a51f92022c44981130812157a01cc5bb226a20f2016c01b0002105416a807b005a010c01c85e3008a016c40e88290b360cb43a8405b85b2273431481bb09be1954428404593a60b64417404385aa01ec2b1859f012100e600d802d0eba001c30d402d800e01dc6fa82d500f6001c00d8f2500021054072802d1bcd001e003860d00de006c16a8093011200ca017cadf099a21f200ac2d500360c3401f8077069a09ac7024013819e025c04a85b71f71002e00d8001082a0b54009806116d23ec422983490029001e1608001005e002c01f801900361db430085e305e20bdc1608001082a0b54003803900860cc41ae86c50e1e1ac431d808316ca144449190e1201d010e160801900361db417b82f10c02001c01c8001082a0b545318af115e60cdc2c1805a8073105401f91bf0036000438e4007807e006c0008415008600e457d834f000e2daa021c01b0002105416a8b6f15ea2a2c194801f226a290201cc01b0002105426c803f10fa0d3c34480078e76001a017c01b0002105416a807b010a00bc13d8a01007227e48df89d080734564497832d0c3900be00d800105aa00e403e84d90065006e0e48079008a033c792801900ca47643328873214e00bc89181af0086020411d8f770036023a040cf8f0aa200bc0fa8f9b01020ae41884045808a01c41b340858002002a03cc0010032026203bd03d00f201dc0438f2500020b542d986430186197c7244079813e0b5403c92070eb901e600c826480df3c9400c8f1480db00fc2d183f480c30b5403d806d06621d44284850500c101b616a892b01a6387c597404985aa02d47b78052806b10540e080a1017e210a016c59f07f20d3c4e9401385aa2d82005c2d5018e09e40094007897e2d8c2f740019e4a0b7c0058669000e0004338843d0032044415e806f018602ec01640078cd2000c33882d5006a001c0528aca800f19c401a82450006002c003843d082a012417389dd00da02741988663166101b601a843d0ce2002c3ad82448093014450b8ac3159a02a40608767048100d600580871165002e00c80b3006a001c00081cb0ce210f4005806d02a60124088406d806a19a4331806d0e5e0e2c1a6808b018a0442036c0350c02095401a85ff00ee1f9404280c9062a01b4861821e801719a400c80b3006a19c421e82f10706002c8d44049a1ee0122003c0010396006472e4001800e007400c80010261015e02b8c60800310f4025800101aa01dc00380cf039619c416a80d70cc6025c04a830b1b9e05e47f980791c09035e21e80191ff20e3c2a8829c81ab001c00c82c4800f00640348f25019e072c21e820b009600bc06a837305aa40f40038f1481ab006479280371e29001e028800710ad027600180510182027458d8acd160e06e40ce836081830b9c2618ac4817322e45a984cd16dd005e7928016814f248442a40178056007406a80a71d82081400b802b003a03541028c81014e3b042b980c10056007406a8205014e3b0403b8e5b007e02e43ac40c181823e3c67b401781be005c7c3921c8173427405c40d5805600740538ec100ee1c4a053c59d00563afc2ea80a681270b5401b809281a70b5403d892b065e2be2068ca630ee6028450440cd91fa041453140cb807e2632064c2d50026136c063c5630005030e3de83450b2a1d3406380c307e1031e3de83f1018e03241f8834505be110a064c34507e21ef484780c788121ee2061c79708120b9204dc2d5006e236a011c9250046) (ReplayFast.packedGroup 4 0x8d42d1882880270024353800700ee3c94689801b001a001400c8030800700340018007000a01dc7928415069e3d4c27f84f10d921944388801311de12947a487b280270014000841505aa02d402985bb009a0d42006c0050cbe0032005c003000e001400d800105aa003c3af90150046441c0058eea801b004c00084430006001c00280771e4a1d84046900d146a168c194800d1e2637d2006d00b15ca44448d8873b0d0e102400686411d09004e0008003000a006c20a82c105e20bdc00491350ec2402c046900d146a2b9407585a3125a45bc194801f004d002e02c8023065e1fea001c01b0002000c43b8009019a0b5457889cd000e01dc56485a31a5e000400d8003139a0b545788ac90b4600242d5800700ee1a9c669400389ae000c00d84d7103a0b5443c85a3000e01dc79280010032105400488a70fe6141c70a8c61076601b2004c00f0009001e01f801b01360b5403d8033000200dc1f68005001e0514028800709b2197c4e8400785b224b2002c00500a2001c002801b0002115c26b80050005001e00d8f25000200640039117127a069c0e185e904d60a12003c0770012001c6fa4009800a01dc00c80710006015c003c0050006000416a82ce800b006c03b82d5000e001404d818b1bea0b54002818b0036000406e809b000e))) (q (ReplayFast.packedGroup 3 0xa402e80411e4a3e92001c0290032017402080031e4a0e1a001c01921ba001401d8f7d00324374002802900ba010401e84b11dde0042000c0010005001633382d500c63cd4014866d0076009480d4003805600dc00080b7003200040028003003a001c02580b1081e439c1d4400780d2082a001c019000600fc16a807b000210445ad80cb083e005a002c001003213b47888003007e0b5403d801d0386003c028880f1eaa038c049804f0b3e012c1cf4003807e19ac29f40018002001400380030ec1001632f8004800f001432f800a80070034002801b0032002400980310006001c03b800100320b5401082251bea) (q (ReplayFast.packedGroup 2 0x403433580018002000a002c03f0007000c1274001800a001c33186650012001c3318000800b001c00280730065001e005866f000e02b2005c00b000e1cfa005c2c5000f199c33687ef049e17dc792800700063c52003c6670cde001a000c001014500260008054800f000420c4005800201fa001c0030032) (ReplayFast.packedGroup 0 0x619c40004003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21474 : (runProg 6 (evenMask 217) (s21474,get4 s21474 0) p21474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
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
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4921 u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z996 u18 18),(R Z5417 u86 86),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z1948,(R Z6717 u88 88),Z1948,Z1948⟩,⟨(R Z3014 u90 90),(R Z7518 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z244,(R (R Z5022 u76 76) u102 102),Z244,Z244⟩,⟨Z1260,(R Z5577 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2152 44),Z6841,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3395,Z7687,Z3395,Z3395⟩⟩,⟨⟨Z455,Z5146,Z455,Z455⟩,⟨Z1478,(R Z5791 u102 102),Z1478,Z1478⟩,⟨Z2360,(R Z7006 u116 116),Z2360,Z2360⟩,Z3758⟩,⟨⟨Z715,Z5308,Z715,Z715⟩,⟨(R (R Z1761 u100 100) u102 102),Z6023,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2636 113),(R Z7307 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4944 u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5463,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u36 Z2037 36),Z6742,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3127 63),(R Z7546 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5042 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1307,(R Z5621 u102 102),Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z6879,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3524,Z7717,Z3524,Z3524⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5186,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1507,(R Z5808 u102 102),Z1507,Z1507⟩,⟨Z2384,Z7070,Z2384,Z2384⟩,Z3827⟩,⟨⟨(R u15 Z741 15),(R (R Z5332 u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1825 36),Z6311,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2768,(R Z7400 u88 88),Z2768,Z2768⟩,Z4810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4964 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z5505,Z1154,Z1154⟩,⟨Z2076,Z6781,Z2076,Z2076⟩,⟨(R u128 Z3216 128),Z7584,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z365,(R Z5059 u90 90),Z365,Z365⟩,⟨Z1394,Z5707,Z1394,Z1394⟩,⟨(R u44 Z2249 44),(R Z6943 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3613,Z7752,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z622 15),(R Z5208 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,Z5832,Z1536,Z1536⟩,⟨(R u128 Z2494 128),Z7112,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3875⟩,⟨⟨(R u15 Z768 15),(R Z5359 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1892,Z6539,Z1892,Z1892⟩,⟨Z2871,Z7442,Z2871,Z2871⟩,Z4852⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4989 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1192,(R Z5535 u90 90),Z1192,Z1192⟩,⟨Z2135,(R Z6804 u88 88),Z2135,Z2135⟩,⟨(R u128 (R u127 Z3292 127) 128),(R Z7649 u116 116),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R Z403 u88 88),Z5098,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1410,Z5739,Z1410,Z1410⟩,⟨Z2318,Z6978,Z2318,Z2318⟩,⟨Z3670,(R Z7800 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z694,(R Z5259 u102 102),Z694,Z694⟩,⟨(R Z1630 u64 64),Z5861,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2541,Z7131,Z2541,Z2541⟩,(R Z4740 u76 76)⟩,⟨⟨Z940,(R Z5393 u86 86),Z940,Z940⟩,⟨Z1929,Z6623,Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4928 u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1010 82),(R Z5427 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2004,Z6722,Z2004,Z2004⟩,⟨(R u63 Z3025 63),(R Z7522 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z263,(R (R Z5026 u76 76) u102 102),Z263,Z263⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5582 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2156,Z6846,Z2156,Z2156⟩,⟨Z3418,Z7693,Z3418,Z3418⟩⟩,⟨⟨Z475,(R Z5160 u102 102),Z475,Z475⟩,⟨(R Z1494 u95 95),(R Z5796 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2364,Z7012,Z2364,Z2364⟩,Z3762⟩,⟨⟨Z719,(R Z5316 u86 86),Z719,Z719⟩,⟨Z1784,Z6063,Z1784,Z1784⟩,⟨(R u36 Z2667 36),(R Z7319 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,(R (R Z4790 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4948 u76 76) u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1080,(R Z5479 u102 102),Z1080,Z1080⟩,⟨(R u36 Z2042 36),Z6764,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3183,(R Z7551 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z320 15),(R Z5046 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5629,Z1341,Z1341⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,⟨Z3546,Z7732,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z551 79),Z5190,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1511,(R Z5812 u102 102),Z1511,Z1511⟩,⟨Z2393,(R Z7085 u88 88),Z2393,Z2393⟩,Z3832⟩,⟨⟨(R u79 Z747 79),(R (R Z5336 u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6375 u88 88),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2777,(R (R Z7408 u88 88) u116 116),Z2777,Z2777⟩,(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5510 u90 90),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R Z2080 u102 102),Z6786,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3220,Z7616,Z3220,Z3220⟩⟩,⟨⟨Z378,(R (R Z5074 u86 86) u90 90),Z378,Z378⟩,⟨Z1398,(R Z5721 u102 102),Z1398,Z1398⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6949 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3617,(R Z7763 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z647 79),Z5220,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u90 90),Z5843,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2511 49),Z7117,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3881⟩,⟨⟨(R u79 Z792 79),(R Z5365 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z6557 u116 116),Z1897,Z1897⟩,⟨(R Z2880 u64 64),(R Z7450 u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4857⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5000 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1196,(R Z5541 u90 90),Z1196,Z1196⟩,⟨(R u44 Z2140 44),Z6819,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7657 u116 116),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5104 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1414,Z5743,Z1414,Z1414⟩,⟨(R (R Z2342 u111 111) u125 125),Z6982,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3682,(R Z7815 u116 116),Z3682,Z3682⟩⟩,⟨⟨Z702,Z5267,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5867,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z7136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z4751⟩,⟨⟨Z950,(R Z5400 u86 86),Z950,Z950⟩,⟨Z1933,(R Z6643 u116 116),Z1933,Z1933⟩,⟨Z2981,(R Z7503 u88 88),Z2981,Z2981⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4935 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,Z5440,Z1046,Z1046⟩,⟨(R (R Z2028 u111 111) u119 119),Z6729,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3086,(R Z7527 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z272,(R Z5031 u76 76),Z272,Z272⟩,⟨Z1291,(R Z5586 u90 90),Z1291,Z1291⟩,⟨Z2171,Z6854,Z2171,Z2171⟩,⟨Z3465,Z7698,Z3465,Z3465⟩⟩,⟨⟨Z484,Z5165,Z484,Z484⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5800 u102 102),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2368,Z7018,Z2368,Z2368⟩,Z3769⟩,⟨⟨Z723,(R Z5323 u86 86),Z723,Z723⟩,⟨(R Z1815 u100 100),(R Z6091 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z7359 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4952 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1090,Z5491,Z1090,Z1090⟩,⟨Z2046,Z6769,Z2046,Z2046⟩,⟨Z3197,(R Z7563 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z335 79),(R Z5051 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1367,(R Z5654 u102 102),Z1367,Z1367⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z6899,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3563,Z7740,Z3563,Z3563⟩⟩,⟨⟨(R Z562 u76 76),(R Z5196 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,(R Z5816 u102 102),Z1515,Z1515⟩,⟨(R Z2399 u102 102),(R Z7094 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3854⟩,⟨⟨(R u15 Z759 15),(R Z5341 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6399 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7424,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4976 u76 76) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1184,(R Z5519 u90 90),Z1184,Z1184⟩,⟨Z2108,(R Z6794 u88 88),Z2108,Z2108⟩,⟨(R Z3228 u125 125),Z7639,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z386,(R Z5081 u86 86),Z386,Z386⟩,⟨Z1402,Z5728,Z1402,Z1402⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6956 u88 88) u116 116),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3632,(R Z7767 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R Z5231 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5850,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z7121,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R Z4415 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6579,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u64 64),(R Z7471 u116 116),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5005 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1200,(R (R Z5557 u90 90) u102 102),Z1200,Z1200⟩,⟨Z2144,Z6827,Z2144,Z2144⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7669,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5113 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5747,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2348,(R Z6989 u116 116),Z2348,Z2348⟩,⟨Z3701,Z7839,Z3701,Z3701⟩⟩,⟨⟨Z706,(R Z5284 u102 102),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5871,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z7159,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z4765⟩,⟨⟨(R Z966 u81 81),(R Z5406 u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1937,(R Z6691 u116 116),Z1937,Z1937⟩,⟨Z2989,(R Z7508 u88 88),Z2989,Z2989⟩,(R (R Z4907 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4939 u76 76) u86 86),Z35,Z35⟩,⟨Z1065,Z5458,Z1065,Z1065⟩,⟨Z2032,Z6736,Z2032,Z2032⟩,⟨(R u128 Z3110 128),(R Z7532 u88 88),(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R Z294 u86 86),(R Z5038 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1298,Z5605,Z1298,Z1298⟩,⟨Z2181,(R Z6866 u116 116),Z2181,Z2181⟩,⟨Z3510,Z7708,Z3510,Z3510⟩⟩,⟨⟨(R Z507 u76 76),Z5177,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1503,(R Z5804 u102 102),Z1503,Z1503⟩,⟨Z2377,Z7036,Z2377,Z2377⟩,Z3814⟩,⟨⟨(R u15 Z730 15),(R (R Z5327 u86 86) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),Z6143,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R Z7392 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4801⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4959 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1101 u18 18),Z5497,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2050,(R Z6776 u116 116),Z2050,Z2050⟩,⟨(R Z3201 u64 64),Z7567,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5055 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5676 u102 102),Z1381,Z1381⟩,⟨(R u44 Z2245 44),(R Z6932 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3575,Z7746,Z3575,Z3575⟩⟩,⟨⟨(R u44 Z585 44),(R Z5204 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1519,Z5821,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3866⟩,⟨⟨(R u15 Z764 15),(R Z5351 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),Z6495,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2814 63),Z7433,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4835⟩⟩,⟨⟨⟨Z179,(R (R Z4982 u76 76) u102 102),Z179,Z179⟩,⟨Z1188,(R Z5529 u90 90),Z1188,Z1188⟩,⟨Z2115,(R Z6798 u88 88),Z2115,Z2115⟩,⟨(R u63 Z3241 63),Z7644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z397,(R Z5087 u86 86),Z397,Z397⟩,⟨Z1406,Z5734,Z1406,Z1406⟩,⟨(R u44 Z2261 44),Z6971,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3641,Z7792,Z3641,Z3641⟩⟩,⟨⟨Z688,Z5236,Z688,Z688⟩,⟨Z1617,Z5857,Z1617,Z1617⟩,⟨(R u113 Z2530 113),Z7127,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5386 u86 86) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1925,Z6599,Z1925,Z1925⟩,⟨(R u49 Z2920 49),(R Z7489 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4886⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5009 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,(R Z5569 u90 90),Z1205,Z1205⟩,⟨(R u44 Z2148 44),(R Z6836 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3357,Z7677,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z447 65),Z5135,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5751,Z1447,Z1447⟩,⟨Z2356,Z6997,Z2356,Z2356⟩,Z3742⟩,⟨⟨Z711,Z5297,Z711,Z711⟩,⟨(R u36 Z1723 36),Z5991,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7170 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z4773⟩,⟨⟨Z976,(R Z5413 u86 86),Z976,Z976⟩,⟨Z1941,(R Z6707 u116 116),Z1941,Z1941⟩,⟨Z3003,(R Z7512 u88 88),Z3003,Z3003⟩,(R Z4917 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4923 u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z998 82),(R Z5418 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨(R Z3015 u90 90),(R (R Z7519 u88 88) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z247,(R (R Z5023 u76 76) u102 102),Z247,Z247⟩,⟨Z1273,(R Z5579 u90 90),Z1273,Z1273⟩,⟨Z2153,Z6842,Z2153,Z2153⟩,⟨Z3397,Z7688,Z3397,Z3397⟩⟩,⟨⟨Z459,Z5147,Z459,Z459⟩,⟨Z1479,(R Z5792 u102 102),Z1479,Z1479⟩,⟨Z2361,Z7007,Z2361,Z2361⟩,Z3759⟩,⟨⟨Z716,Z5310,Z716,Z716⟩,⟨(R Z1762 u100 100),Z6027,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2664 36),(R Z7309 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4945 u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),(R Z5475 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2038,(R Z6745 u116 116),Z2038,Z2038⟩,⟨(R u63 Z3128 63),(R Z7548 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5043 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1310 u18 18),(R Z5623 u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2187,(R Z6881 u116 116),Z2187,Z2187⟩,⟨Z3525,(R Z7727 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z512,Z5187,Z512,Z512⟩,⟨Z1508,(R Z5809 u102 102),Z1508,Z1508⟩,⟨Z2386,Z7072,Z2386,Z2386⟩,Z3829⟩,⟨⟨(R u79 Z742 79),(R (R Z5333 u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6323,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2769,(R Z7401 u88 88),Z2769,Z2769⟩,Z4811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4965 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5506,Z1167,Z1167⟩,⟨(R (R Z2077 u100 100) u102 102),Z6782,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u128 Z3217 128),Z7587,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z366,Z5061,Z366,Z366⟩,⟨Z1395,(R Z5717 u102 102),Z1395,Z1395⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6944,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z634 15),Z5211,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5838,Z1542,Z1542⟩,⟨Z2495,Z7114,Z2495,Z2495⟩,Z3876⟩,⟨⟨(R u79 Z786 79),(R Z5361 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,Z6543,Z1893,Z1893⟩,⟨Z2872,Z7443,Z2872,Z2872⟩,Z4853⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4990 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1193,(R Z5538 u90 90),Z1193,Z1193⟩,⟨Z2136,(R Z6805 u88 88),Z2136,Z2136⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7650,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R Z404 u88 88),Z5099,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1411,Z5740,Z1411,Z1411⟩,⟨Z2319,(R Z6979 u116 116),Z2319,Z2319⟩,⟨Z3672,Z7801,Z3672,Z3672⟩⟩,⟨⟨Z695,Z5264,Z695,Z695⟩,⟨(R Z1631 u64 64),Z5862,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2542 49),Z7133,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z943,(R Z5394 u86 86),Z943,Z943⟩,⟨Z1930,Z6627,Z1930,Z1930⟩,⟨Z2965,(R Z7499 u88 88),Z2965,Z2965⟩,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4930 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5428 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2007,Z6723,Z2007,Z2007⟩,⟨(R u63 Z3037 63),(R Z7523 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z267,(R (R Z5027 u76 76) u102 102),Z267,Z267⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5583 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2167,Z6847,Z2167,Z2167⟩,⟨Z3420,(R Z7694 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z478,(R Z5161 u102 102),Z478,Z478⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5797 u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2365,(R Z7013 u116 116),Z2365,Z2365⟩,Z3763⟩,⟨⟨Z720,(R (R Z5318 u86 86) u102 102),Z720,Z720⟩,⟨(R Z1812 u100 100),Z6071,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z7329 u116 116),Z2700,Z2700⟩,(R Z4792 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4949 u76 76) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1084,(R Z5480 u102 102),Z1084,Z1084⟩,⟨(R u36 Z2043 36),(R Z6765 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3194,(R Z7553 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z328 79),(R Z5047 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,Z5636,Z1362,Z1362⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z6890,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3547,Z7734,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z555 79),Z5191,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,(R Z5813 u102 102),Z1512,Z1512⟩,⟨(R Z2395 u102 102),(R Z7091 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3842⟩,⟨⟨(R u79 Z748 79),(R (R Z5337 u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),(R Z6379 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2778,(R Z7409 u88 88),Z2778,Z2778⟩,(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4972 u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5514 u90 90),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R Z2081 u100 100),(R Z6790 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3221,Z7617,Z3221,Z3221⟩⟩,⟨⟨Z379,(R Z5076 u86 86),Z379,Z379⟩,⟨Z1399,(R Z5722 u102 102),Z1399,Z1399⟩,⟨(R u44 Z2254 44),(R Z6951 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3618,Z7764,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),Z5221,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5847,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z7118,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3884⟩,⟨⟨(R u79 Z793 79),(R Z5366 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R Z6559 u116 116),Z1911,Z1911⟩,⟨(R Z2881 u64 64),Z7451,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5001 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1197,(R (R Z5554 u90 90) u102 102),Z1197,Z1197⟩,⟨Z2141,Z6820,Z2141,Z2141⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7660,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5106 u90 90) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,Z5744,Z1425,Z1425⟩,⟨(R (R Z2344 u111 111) u125 125),Z6983,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3684,Z7817,Z3684,Z3684⟩⟩,⟨⟨Z703,(R Z5278 u102 102),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5868,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7142 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R Z4752 u86 86)⟩,⟨⟨Z951,(R Z5401 u86 86),Z951,Z951⟩,⟨Z1934,Z6647,Z1934,Z1934⟩,⟨Z2984,(R Z7504 u88 88),Z2984,Z2984⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4936 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,Z5441,Z1048,Z1048⟩,⟨(R (R Z2029 u111 111) u119 119),Z6730,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u44 Z3087 44),(R (R Z7528 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z273,(R Z5032 u76 76),Z273,Z273⟩,⟨Z1292,(R Z5599 u102 102),Z1292,Z1292⟩,⟨Z2172,Z6855,Z2172,Z2172⟩,⟨Z3498,Z7701,Z3498,Z3498⟩⟩,⟨⟨Z492,Z5168,Z492,Z492⟩,⟨Z1500,(R Z5801 u102 102),Z1500,Z1500⟩,⟨Z2369,Z7020,Z2369,Z2369⟩,Z3771⟩,⟨⟨(R u15 Z726 15),(R Z5324 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z6099,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z7361,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4953 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1091,Z5492,Z1091,Z1091⟩,⟨(R u36 Z2047 36),Z6771,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3198 u64 64),(R (R Z7564 u88 88) u116 116),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5052 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨(R (R Z2241 u111 111) u123 123),Z6900,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3564,Z7741,Z3564,Z3564⟩⟩,⟨⟨Z579,(R Z5197 u86 86),Z579,Z579⟩,⟨Z1516,Z5818,Z1516,Z1516⟩,⟨(R Z2400 u102 102),Z7096,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3859⟩,⟨⟨(R u15 Z761 15),(R Z5346 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z6423,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7427,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4977 u76 76) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1185,(R Z5520 u90 90),Z1185,Z1185⟩,⟨Z2110,(R Z6795 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3237 63),Z7641,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z390,(R Z5084 u86 86),Z390,Z390⟩,⟨Z1403,Z5729,Z1403,Z1403⟩,⟨(R u44 Z2258 44),(R Z6957 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3635,Z7768,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z659 79),(R Z5232 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5851,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z7124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R Z4416 u90 90)⟩,⟨⟨(R u82 Z906 82),(R Z5372 u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1920 u102 102),Z6587,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u128 Z2899 128),Z7472,(R u128 Z2899 128),(R u128 Z2899 128)⟩,(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5006 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R (R Z5558 u90 90) u102 102),Z1201,Z1201⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨Z3317,(R Z7670 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z5114 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5748,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2350,Z6990,Z2350,Z2350⟩,⟨Z3703,(R Z7852 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z707,Z5294,Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5872,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7162,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R Z4768 u86 86)⟩,⟨⟨(R Z967 u81 81),(R Z5407 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1938,Z6695,Z1938,Z1938⟩,⟨Z2990,(R (R Z7509 u88 88) u116 116),Z2990,Z2990⟩,(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4940 u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5460,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2033,Z6737,Z2033,Z2033⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7536 u88 88) u116 116),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5039 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1300,Z5606,Z1300,Z1300⟩,⟨Z2182,Z6867,Z2182,Z2182⟩,⟨Z3517,Z7710,Z3517,Z3517⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5179,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1504,(R Z5805 u102 102),Z1504,Z1504⟩,⟨Z2378,(R Z7054 u88 88),Z2378,Z2378⟩,Z3817⟩,⟨⟨(R u15 Z731 15),(R (R Z5328 u86 86) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),Z6155,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2750 u119 119) u125 125),(R Z7395 u116 116),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4960 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z5499,Z1129,Z1129⟩,⟨Z2064,Z6777,Z2064,Z2064⟩,⟨(R Z3203 u64 64),Z7571,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5056 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5679 u102 102),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u44 Z2246 44),Z6935,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3578,Z7747,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z619 15),(R Z5205 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1520,Z5822,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7109,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3868⟩,⟨⟨(R u15 Z765 15),(R Z5352 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6507,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u63 Z2815 63),Z7434,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4836⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4984 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1189,(R Z5530 u90 90),Z1189,Z1189⟩,⟨Z2130,(R Z6799 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3244 63),Z7645,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5088 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1407,Z5735,Z1407,Z1407⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6972,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3661,(R Z7794 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨Z1627,Z5858,Z1627,Z1627⟩,⟨(R u113 Z2531 113),Z7128,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R Z4736 u76 76)⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5387 u86 86) u102 102),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1926,Z6603,Z1926,Z1926⟩,⟨(R u49 Z2921 49),(R Z7490 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4887⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5010 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1208,(R Z5571 u90 90),Z1208,Z1208⟩,⟨(R u44 Z2149 44),Z6837,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3375,Z7683,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z449 65),(R Z5139 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z5752,Z1452,Z1452⟩,⟨Z2357,(R Z6998 u116 116),Z2357,Z2357⟩,Z3745⟩,⟨⟨Z712,Z5299,Z712,Z712⟩,⟨Z1737,Z6003,Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R Z7171 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R Z4775 u102 102)⟩,⟨⟨Z977,(R Z5414 u86 86),Z977,Z977⟩,⟨Z1942,Z6711,Z1942,Z1942⟩,⟨Z3005,(R Z7514 u88 88),Z3005,Z3005⟩,(R Z4918 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4924 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z999 82),(R Z5420 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2001,Z6720,Z2001,Z2001⟩,⟨(R Z3016 u90 90),(R Z7520 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z261,(R (R Z5024 u76 76) u102 102),Z261,Z261⟩,⟨Z1274,(R Z5580 u90 90),Z1274,Z1274⟩,⟨Z2154,Z6844,Z2154,Z2154⟩,⟨Z3399,Z7689,Z3399,Z3399⟩⟩,⟨⟨Z471,(R Z5158 u102 102),Z471,Z471⟩,⟨Z1481,(R Z5793 u102 102),Z1481,Z1481⟩,⟨Z2362,Z7008,Z2362,Z2362⟩,Z3760⟩,⟨⟨Z717,Z5311,Z717,Z717⟩,⟨Z1765,Z6043,Z1765,Z1765⟩,⟨Z2665,(R Z7310 u88 88),Z2665,Z2665⟩,(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4946 u76 76) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1078,(R Z5477 u102 102),Z1078,Z1078⟩,⟨Z2040,Z6746,Z2040,Z2040⟩,⟨(R u63 Z3140 63),(R (R Z7549 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5044 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R Z5624 u102 102),Z1311,Z1311⟩,⟨(R Z2188 u108 108),(R Z6882 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3531,Z7728,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z531 15),Z5188,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R Z5810 u102 102),Z1509,Z1509⟩,⟨Z2387,(R Z7083 u88 88),Z2387,Z2387⟩,Z3830⟩,⟨⟨(R u79 Z743 79),(R (R Z5334 u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6363 u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2773,(R Z7404 u88 88),Z2773,Z2773⟩,Z4812⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4966 u76 76) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5507,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6783,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u128 Z3218 128),(R Z7594 u116 116),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z370,Z5070,Z370,Z370⟩,⟨Z1396,(R Z5719 u102 102),Z1396,Z1396⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6947 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3615,(R Z7756 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z645 79),Z5218,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5839,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7115 u116 116),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3877⟩,⟨⟨(R u79 Z787 79),(R Z5362 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,Z6547,Z1894,Z1894⟩,⟨Z2875,Z7444,Z2875,Z2875⟩,Z4855⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4991 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1194,(R Z5539 u90 90),Z1194,Z1194⟩,⟨(R u44 Z2138 44),(R Z6815 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7651,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R Z405 u88 88),Z5100,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1412,Z5741,Z1412,Z1412⟩,⟨Z2326,Z6980,Z2326,Z2326⟩,⟨Z3675,(R Z7812 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z696,Z5265,Z696,Z696⟩,⟨(R u128 Z1645 128),Z5863,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2543 49),(R Z7134 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R Z4748 u76 76)⟩,⟨⟨Z948,(R Z5397 u86 86),Z948,Z948⟩,⟨Z1931,Z6631,Z1931,Z1931⟩,⟨Z2977,(R Z7501 u88 88),Z2977,Z2977⟩,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4933 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5429 u90 90),Z1023,Z1023⟩,⟨Z2010,Z6727,Z2010,Z2010⟩,⟨Z3071,(R Z7524 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z270,(R (R Z5028 u76 76) u102 102),Z270,Z270⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5584 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2168,Z6849,Z2168,Z2168⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩,⟨⟨Z481,(R Z5163 u102 102),Z481,Z481⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5798 u102 102),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2366,Z7014,Z2366,Z2366⟩,Z3764⟩,⟨⟨Z721,(R Z5319 u86 86),Z721,Z721⟩,⟨(R Z1813 u100 100),Z6075,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),(R Z7350 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4950 u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1085,Z5481,Z1085,Z1085⟩,⟨Z2044,Z6766,Z2044,Z2044⟩,⟨Z3195,(R Z7556 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z331 79),(R Z5049 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5647,Z1364,Z1364⟩,⟨(R (R Z2237 u108 108) u111 111),Z6891,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3553,(R Z7738 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z556 79),(R Z5193 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,(R Z5814 u102 102),Z1513,Z1513⟩,⟨(R Z2396 u102 102),(R (R Z7092 u88 88) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3847⟩,⟨⟨(R u79 Z751 79),(R (R Z5338 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1831 36),(R Z6387 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2779,Z7416,Z2779,Z2779⟩,(R Z4819 u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z4973 u76 76) u90 90),Z158,Z158⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5517 u90 90),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6791,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3222,(R Z7631 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z380,(R Z5077 u86 86),Z380,Z380⟩,⟨Z1400,(R Z5723 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2255 44),(R Z6952 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3619,Z7765,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),(R Z5223 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5848,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z7119,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z6563,Z1912,Z1912⟩,⟨(R Z2883 u64 64),Z7452,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5003 u76 76) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1198,(R (R Z5555 u90 90) u102 102),Z1198,Z1198⟩,⟨Z2142,Z6822,Z2142,Z2142⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7663,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5108 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1429,Z5745,Z1429,Z1429⟩,⟨(R (R Z2345 u111 111) u125 125),Z6984,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3686,Z7828,Z3686,Z3686⟩⟩,⟨⟨Z704,(R Z5282 u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5869,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z7150,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z4753⟩,⟨⟨Z952,(R Z5402 u86 86),Z952,Z952⟩,⟨Z1935,Z6651,Z1935,Z1935⟩,⟨Z2986,(R Z7505 u88 88),Z2986,Z2986⟩,(R (R Z4905 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4937 u76 76) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,Z5451,Z1063,Z1063⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,⟨(R u44 Z3091 44),(R Z7529 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z275,(R Z5033 u76 76),Z275,Z275⟩,⟨Z1294,Z5601,Z1294,Z1294⟩,⟨Z2179,(R Z6860 u116 116),Z2179,Z2179⟩,⟨Z3500,(R Z7702 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z503,Z5174,Z503,Z503⟩,⟨Z1501,(R Z5802 u102 102),Z1501,Z1501⟩,⟨Z2370,Z7032,Z2370,Z2370⟩,Z3810⟩,⟨⟨(R u15 Z727 15),(R Z5325 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1819 36),(R Z6115 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),(R Z7367 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4955 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,Z5495,Z1092,Z1092⟩,⟨(R u36 Z2048 36),Z6773,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3199 u64 64),(R (R Z7565 u88 88) u116 116),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5053 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5660,Z1370,Z1370⟩,⟨(R u44 Z2243 44),(R Z6918 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3566,Z7744,Z3566,Z3566⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5199 u86 86) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1517,Z5819,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7100,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3861⟩,⟨⟨(R u15 Z762 15),(R Z5348 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6455,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7430,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R Z4825 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4978 u76 76) u90 90),Z162,Z162⟩,⟨Z1186,(R Z5521 u90 90),Z1186,Z1186⟩,⟨Z2112,(R Z6796 u88 88),Z2112,Z2112⟩,⟨(R u63 Z3238 63),Z7642,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z392,(R Z5085 u86 86),Z392,Z392⟩,⟨Z1404,Z5730,Z1404,Z1404⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6959,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3637,(R Z7779 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z660 79),(R Z5233 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5853,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z7125 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z4693⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z5382 u86 86) u102 102),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1922 u102 102),(R Z6591 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),(R Z7486 u116 116),(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩,Z4876⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5007 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R Z5563 u90 90),Z1202,Z1202⟩,⟨Z2146,Z6832,Z2146,Z2146⟩,⟨Z3324,Z7671,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z441 65),Z5127,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1445 u76 76),Z5749,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2351,Z6993,Z2351,Z2351⟩,Z3735⟩,⟨⟨Z708,Z5295,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z7168,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z4769⟩,⟨⟨(R Z969 u81 81),(R Z5408 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1939,Z6699,Z1939,Z1939⟩,⟨Z2991,(R Z7510 u88 88),Z2991,Z2991⟩,(R (R Z4912 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4941 u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5461,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u36 Z2035 36),Z6738,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3125 63),(R Z7539 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5040 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1301,Z5607,Z1301,Z1301⟩,⟨(R Z2183 u108 108),Z6873,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3519,(R Z7715 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5181,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1505,(R Z5806 u102 102),Z1505,Z1505⟩,⟨Z2380,Z7058,Z2380,Z2380⟩,Z3823⟩,⟨⟨(R u15 Z732 15),(R (R Z5329 u86 86) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6159 u116 116),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2753,(R Z7396 u116 116),Z2753,Z2753⟩,Z4807⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4962 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z5503,Z1130,Z1130⟩,⟨Z2065,Z6778,Z2065,Z2065⟩,⟨(R u128 Z3214 128),Z7576,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z353,(R Z5057 u86 86),Z353,Z353⟩,⟨(R (R Z1392 u95 95) u123 123),Z5697,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6936,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3589,Z7750,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z620 15),(R Z5206 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1529,Z5824,Z1529,Z1529⟩,⟨Z2454,Z7110,Z2454,Z2454⟩,Z3873⟩,⟨⟨(R u15 Z766 15),(R (R Z5354 u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z6519,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7437,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4846⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4987 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1190,(R (R Z5533 u90 90) u102 102),Z1190,Z1190⟩,⟨Z2133,(R Z6800 u88 88),Z2133,Z2133⟩,⟨(R (R u63 Z3247 63) u64 64),Z7646,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z401,Z5091,Z401,Z401⟩,⟨Z1408,Z5736,Z1408,Z1408⟩,⟨Z2295,Z6974,Z2295,Z2295⟩,⟨Z3665,(R Z7795 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z690,Z5247,Z690,Z690⟩,⟨(R Z1628 u64 64),Z5859,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2534 113),Z7129,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z917,(R (R Z5388 u86 86) u102 102),Z917,Z917⟩,⟨Z1927,Z6615,Z1927,Z1927⟩,⟨(R u113 Z2946 113),(R Z7491 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4888⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5011 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5573 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2150 44),Z6839,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3376,Z7684,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z450 65),Z5144,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z5789 u102 102),Z1470,Z1470⟩,⟨Z2358,Z6999,Z2358,Z2358⟩,Z3746⟩,⟨⟨Z713,Z5301,Z713,Z713⟩,⟨(R (R Z1759 u100 100) u102 102),Z6015,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z7172,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z4781⟩,⟨⟨Z980,(R Z5415 u86 86),Z980,Z980⟩,⟨Z1943,Z6715,Z1943,Z1943⟩,⟨Z3012,(R Z7515 u88 88),Z3012,Z3012⟩,(R Z4919 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4926 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5422 u90 90) u102 102),Z1004,Z1004⟩,⟨Z2002,Z6721,Z2002,Z2002⟩,⟨(R Z3017 u90 90),(R Z7521 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z262,(R (R Z5025 u76 76) u102 102),Z262,Z262⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5581 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2155,(R Z6845 u116 116),Z2155,Z2155⟩,⟨Z3417,Z7690,Z3417,Z3417⟩⟩,⟨⟨Z472,(R Z5159 u102 102),Z472,Z472⟩,⟨Z1490,(R Z5794 u102 102),Z1490,Z1490⟩,⟨Z2363,Z7009,Z2363,Z2363⟩,Z3761⟩,⟨⟨Z718,(R (R Z5313 u86 86) u90 90),Z718,Z718⟩,⟨(R u36 Z1770 36),Z6059,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R (R Z7317 u88 88) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4947 u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5478 u102 102),Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z6747,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3177,(R Z7550 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z309 15),(R Z5045 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),Z5628,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2189,(R Z6887 u88 88),Z2189,Z2189⟩,⟨Z3536,(R Z7730 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z550 79),Z5189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5811 u102 102),Z1510,Z1510⟩,⟨Z2390,(R Z7084 u88 88),Z2390,Z2390⟩,Z3831⟩,⟨⟨(R u79 Z744 79),(R (R Z5335 u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1828 36),(R Z6371 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2776,(R Z7407 u88 88),Z2776,Z2776⟩,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4968 u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5508,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6784,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u128 Z3219 128),Z7596,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z377,(R Z5073 u86 86),Z377,Z377⟩,⟨Z1397,(R Z5720 u102 102),Z1397,Z1397⟩,⟨(R u44 Z2252 44),(R Z6948 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3616,Z7758,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z646 79),Z5219,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5841,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),Z7116,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3878⟩,⟨⟨(R u79 Z788 79),(R (R Z5364 u86 86) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,Z6555,Z1896,Z1896⟩,⟨Z2878,Z7446,Z2878,Z2878⟩,Z4856⟩⟩,⟨⟨⟨Z194,(R (R Z4993 u76 76) u102 102),Z194,Z194⟩,⟨Z1195,(R Z5540 u90 90),Z1195,Z1195⟩,⟨(R u44 Z2139 44),Z6818,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7653,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5103 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5742,Z1413,Z1413⟩,⟨Z2330,Z6981,Z2330,Z2330⟩,⟨Z3680,Z7813,Z3680,Z3680⟩⟩,⟨⟨Z697,Z5266,Z697,Z697⟩,⟨(R (R Z1653 u88 88) u95 95),Z5865,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2544 49),Z7135,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R Z4749 u76 76)⟩,⟨⟨Z949,(R Z5399 u86 86),Z949,Z949⟩,⟨Z1932,Z6639,Z1932,Z1932⟩,⟨Z2978,(R Z7502 u88 88),Z2978,Z2978⟩,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4934 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5430 u90 90),Z1025,Z1025⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6728 u116 116),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u44 Z3085 44),(R Z7525 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z271,(R Z5029 u76 76),Z271,Z271⟩,⟨Z1289,(R Z5585 u90 90),Z1289,Z1289⟩,⟨Z2169,(R Z6853 u116 116),Z2169,Z2169⟩,⟨Z3456,Z7696,Z3456,Z3456⟩⟩,⟨⟨Z483,(R Z5164 u102 102),Z483,Z483⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5799 u102 102),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2367,Z7015,Z2367,Z2367⟩,Z3765⟩,⟨⟨Z722,(R Z5320 u86 86),Z722,Z722⟩,⟨(R Z1814 u100 100),Z6087,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z7353,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4951 u76 76) u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1086,Z5490,Z1086,Z1086⟩,⟨Z2045,Z6768,Z2045,Z2045⟩,⟨Z3196,(R Z7562 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z334 79),(R Z5050 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,Z5650,Z1366,Z1366⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z6893,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3557,Z7739,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5194 u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R Z5815 u102 102),Z1514,Z1514⟩,⟨(R Z2398 u102 102),(R Z7093 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3848⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5339 u86 86) u90 90),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z6391 u88 88) u116 116),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2800 u102 102),Z7423,(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4975 u76 76) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1183,(R Z5518 u90 90),Z1183,Z1183⟩,⟨Z2104,(R Z6793 u88 88),Z2104,Z2104⟩,⟨Z3223,Z7636,Z3223,Z3223⟩⟩,⟨⟨Z383,(R (R Z5079 u86 86) u102 102),Z383,Z383⟩,⟨Z1401,(R Z5724 u102 102),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6955 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3620,(R Z7766 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R Z5224 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5849,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z7120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4413 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),Z6567,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2884 u64 64),(R Z7458 u116 116),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5004 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,(R (R Z5556 u90 90) u102 102),Z1199,Z1199⟩,⟨Z2143,(R Z6826 u116 116),Z2143,Z2143⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7665,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5112 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1438,Z5746,Z1438,Z1438⟩,⟨(R (R Z2347 u111 111) u125 125),Z6985,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3697,(R Z7830 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z705,(R Z5283 u102 102),Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5870,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),Z7157,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z4761⟩,⟨⟨Z960,(R Z5404 u86 86),Z960,Z960⟩,⟨Z1936,(R Z6663 u116 116),Z1936,Z1936⟩,⟨Z2988,(R Z7506 u88 88),Z2988,Z2988⟩,(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1064,(R Z5455 u102 102),Z1064,Z1064⟩,⟨(R u36 Z2031 36),(R Z6734 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z3093 u64 64),(R Z7530 u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z284,(R Z5036 u76 76),Z284,Z284⟩,⟨Z1295,Z5604,Z1295,Z1295⟩,⟨Z2180,Z6861,Z2180,Z2180⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5175,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1502,(R Z5803 u102 102),Z1502,Z1502⟩,⟨Z2375,(R Z7034 u116 116),Z2375,Z2375⟩,Z3813⟩,⟨⟨(R u15 Z728 15),(R Z5326 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6131,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2733 113),(R Z7374 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4800⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4957 u76 76) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1096,Z5496,Z1096,Z1096⟩,⟨(R u36 Z2049 36),Z6775,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3200 u64 64),(R Z7566 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5054 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z5661,Z1375,Z1375⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6929 u116 116),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3572,(R Z7745 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u44 Z581 44),(R Z5201 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1518,Z5820,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7107,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3862⟩,⟨⟨(R u15 Z763 15),(R Z5350 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6467,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7432,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z4827⟩⟩,⟨⟨⟨Z173,(R Z4980 u76 76),Z173,Z173⟩,⟨Z1187,(R Z5525 u90 90),Z1187,Z1187⟩,⟨Z2113,(R Z6797 u88 88),Z2113,Z2113⟩,⟨(R u63 Z3239 63),Z7643,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z394,(R Z5086 u86 86),Z394,Z394⟩,⟨Z1405,Z5731,Z1405,Z1405⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6960,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3639,Z7780,Z3639,Z3639⟩⟩,⟨⟨Z671,(R Z5234 u90 90),Z671,Z671⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z7126,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z5383 u86 86) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1923,Z6595,Z1923,Z1923⟩,⟨Z2912,Z7488,Z2912,Z2912⟩,Z4879⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5008 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R Z5564 u90 90),Z1203,Z1203⟩,⟨(R u44 Z2147 44),Z6835,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3325,Z7672,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R Z5129 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5750,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2352,Z6994,Z2352,Z2352⟩,Z3739⟩,⟨⟨Z709,Z5296,Z709,Z709⟩,⟨Z1712,(R Z5975 u88 88),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7169,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R Z4770 u90 90)⟩,⟨⟨Z970,(R Z5412 u86 86),Z970,Z970⟩,⟨Z1940,(R Z6703 u116 116),Z1940,Z1940⟩,⟨Z2994,(R Z7511 u88 88),Z2994,Z2994⟩,(R Z4915 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5462,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u36 Z2036 36),Z6739,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3126 63),(R Z7544 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5041 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1304,(R Z5620 u102 102),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R Z6878 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3521,Z7716,Z3521,Z3521⟩⟩,⟨⟨(R Z510 u90 90),Z5183,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1506,(R Z5807 u102 102),Z1506,Z1506⟩,⟨Z2381,(R Z7065 u116 116),Z2381,Z2381⟩,Z3826⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5331 u86 86) u90 90) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1824 36),Z6255,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2767,(R Z7399 u88 88),Z2767,Z2767⟩,Z4809⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4963 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1153,Z5504,Z1153,Z1153⟩,⟨Z2066,(R Z6779 u88 88),Z2066,Z2066⟩,⟨(R u128 Z3215 128),Z7581,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z359,Z5058,Z359,Z359⟩,⟨(R (R Z1393 u95 95) u123 123),Z5704,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u44 Z2248 44),Z6937,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3596,(R Z7751 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z621 15),(R Z5207 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,Z5828,Z1530,Z1530⟩,⟨(R Z2478 u64 64),Z7111,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3874⟩,⟨⟨(R u15 Z767 15),(R Z5356 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,Z6535,Z1873,Z1873⟩,⟨Z2859,(R Z7441 u116 116),Z2859,Z2859⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4988 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1191,(R Z5534 u90 90),Z1191,Z1191⟩,⟨Z2134,(R (R Z6803 u88 88) u116 116),Z2134,Z2134⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7648,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R Z402 u88 88),(R Z5093 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1409,Z5737,Z1409,Z1409⟩,⟨Z2300,Z6975,Z2300,Z2300⟩,⟨Z3666,Z7799,Z3666,Z3666⟩⟩,⟨⟨Z691,Z5257,Z691,Z691⟩,⟨(R Z1629 u64 64),Z5860,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7130,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R Z4738 u76 76)⟩,⟨⟨Z938,(R (R Z5389 u86 86) u102 102),Z938,Z938⟩,⟨Z1928,(R Z6619 u116 116),Z1928,Z1928⟩,⟨(R u113 Z2947 113),(R Z7497 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4890⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5021 u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5576 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2151 44),Z6840,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3380,(R Z7685 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z452 65),Z5145,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z5790 u102 102),Z1471,Z1471⟩,⟨Z2359,Z7000,Z2359,Z2359⟩,Z3756⟩,⟨⟨Z714,Z5307,Z714,Z714⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6019 u116 116),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),(R Z7304 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z4782⟩,⟨⟨Z989,(R Z5416 u86 86),Z989,Z989⟩,⟨Z1944,Z6716,Z1944,Z1944⟩,⟨(R Z3013 u90 90),(R Z7516 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4920 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21474 ok21474)
