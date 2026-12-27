import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s39049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007727) (lf 8560280123490093989908) (lf 57349)) (node (lf 221207) (lf 837759151089598488) (lf 8117504252211544850506) (lf 221207)) (node (lf 68723570860085) (lf 116558433779736) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 747678908379611156) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5033287691) (lf 3326231) (lf 882796790993518630) (lf 5033287691)) (node (lf 319525) (lf 878304193998700596) (lf 319525) (lf 319525)) (node (lf 1663051) (lf 6641611587432091074604) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 127550328922172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87970662170764) (lf 3260743) (lf 945853783786012720) (lf 87970662170764)) (node (lf 1062944631225090188) (lf 5756068777307456864272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410819158163) (lf 9298140893534214635566) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943823) (lf 765688905688498188) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 3408241) (lf 8707755013380910923826) (lf 12282175639)) (node (lf 4094074901) (lf 9297996761853464100880) (lf 4094074901) (lf 4094074901)) (node (lf 121510733439179) (lf 131955623329876) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147447) (lf 8707610881700160389140) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597575) (lf 2105473) (lf 8707628904894762926116) (lf 1597575)) (node (lf 999887088542466190) (lf 878296495806578716) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1507488) (lf 8265123213309972791320) (lf 1507488) (lf 1507488)) (node (lf 1925315) (lf 891802892548751396) (lf 1925315) (lf 1925315))) (node (node (lf 15944059559941) (lf 3227941) (lf 990883183661121574) (lf 15944059559941)) (node (lf 860217) (lf 1135007172595253302) (lf 860217) (lf 860217)) (node (lf 8634058124478159274122) (lf 8264961094718503436332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1044943972181205062) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3342673) (lf 114354578489392) (lf 12013707411)) (node (lf 96218677297294) (lf 85771570872336) (lf 96218677297294) (lf 96218677297294)) (node (lf 6241820741) (lf 138550545711156) (lf 6241820741) (lf 6241820741)) (node (lf 111225898279995991999184976) (lf 1062926485121531916) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10805780629) (lf 3506553) (lf 7748515317645549535288) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 9298122862643030704144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 138554572243056) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034745) (lf 891794094777827348) (lf 8658034745) (lf 8658034745)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 8560090981101837107236) (lf 4630683653)) (node (lf 1335331) (lf 1080971123422527516) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 8855220867485170778140) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6778560549) (lf 6375833648) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3522863) (lf 93462515286058) (lf 702640716170477700)) (node (lf 6862972516324592599178) (lf 15033983072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297806) (lf 8043735273822407524396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144620) (lf 1062977062656868447) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83417800140907063963435012) (lf 3178845) (lf 1044943972181000240) (lf 83417800140907063963435012)) (node (lf 32439284441139) (lf 8043555114444149587984) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 116560447045686) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153054011597586640) (lf 1044912086343712780) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8043618171440365453450) (lf 107212047671312) (lf 936857579513495612) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 8855139800492854706200) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 9298167936022699835476) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 8707664924895688933396) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 7674755351953225105444) (lf 13355835527)) (node (lf 1026919682631049378) (lf 1080958479508570156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 123155772080156) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118569510) (lf 936846585403932722) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13892706443) (lf 3522875) (lf 7748515309948968140842) (lf 13892706443)) (node (lf 33538393350181) (lf 1008923975214694486) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 8855247898978539700270) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399366828) (lf 738667307924226060) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283269) (lf 3309923) (lf 828760191998033970) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 7896017190651223769104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761433) (lf 131953878499386) (lf 1761433) (lf 1761433)) (node (lf 8389599347) (lf 738671705970737172) (lf 8389599347) (lf 8389599347))) (node (node (lf 85837127663781805736230924) (lf 927848735286345744) (lf 7748524331441874059332) (lf 85837127663781805736230924)) (node (lf 33539064487963) (lf 98966247473176) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 765688908842614796) (lf 778319) (lf 778319)) (node (lf 8389501021) (lf 8117450179329202356244) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 155655) (lf 909407) (lf 6567788577942053109796) (lf 155655)) (node (lf 188431) (lf 927848735823216664) (lf 8707854109065387671632) (lf 188431)) (node (lf 33538661785629) (lf 131951596797976) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 81368088805396) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3375389) (lf 990883183661023270) (lf 9597722763)) (node (lf 7046832167) (lf 963877534721294388) (lf 7046832167) (lf 7046832167)) (node (lf 12175328519692063694914) (lf 7895990184446622285868) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145189) (lf 909834881834975295) (lf 16175145189) (lf 16175145189))) (node (node (lf 114359947894924) (lf 3195211) (lf 101159096746032) (lf 114359947894924)) (node (lf 1433647) (lf 6715299469142098378768) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 9150666020136072118318) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 8117333081340843999244) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642887) (lf 3506545) (lf 8117504239017405317170) (lf 14429642887)) (node (lf 101716973740181) (lf 119856431841296) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 123159664394326) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 7231889370199221420052) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 882795691481890852) (lf 1335443)) (node (lf 6509830173) (lf 819744752848519196) (lf 6509830173) (lf 6509830173)) (node (lf 17181376672) (lf 9150593950447406153752) (lf 17181376672) (lf 17181376672)) (node (lf 1597603) (lf 990882084351082532) (lf 1597603) (lf 1597603))) (node (node (lf 9887652990688889487364) (lf 3162407) (lf 7748515307749944885286) (lf 9887652990688889487364)) (node (lf 58827831894059) (lf 981891933633462330) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028331806791) (lf 8855274919476792344620) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 3277139) (lf 129749620326448) (lf 12013756563)) (node (lf 1071952929991475342) (lf 8264843985735028801552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832804051) (lf 8265096207105371308084) (lf 14832804051) (lf 14832804051)) (node (lf 111225898279995991730552880) (lf 7748434228663000907788) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3959660571) (lf 3375485) (lf 8117504242315940200504) (lf 3959660571)) (node (lf 101717107859607) (lf 8855446040869469945872) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 8265105228598277226574) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 990873288056373268) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 8560118002699601379364) (lf 13221601413)) (node (lf 417827) (lf 1135014318951071772) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 8264952078723155656732) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 111057050353712) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907479523460) (lf 3309875) (lf 1044928579018031146) (lf 774704907479523460)) (node (lf 8633913991695749628042) (lf 16644595832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 9298113870836938735660) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 6567707499954620760076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 1044946171204288560) (lf 83418980840616371454885892)) (node (lf 92487031319405306755432466) (lf 9297933711458680799248) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 136351656640566) (lf 14430134471) (lf 14430134471)) (node (lf 942163) (lf 7674728317161321299980) (lf 942163) (lf 942163))) (node (node (lf 33537051025421) (lf 123156241842243) (lf 936859778536783932) (lf 33537051025421)) (node (lf 8120639513) (lf 6641602569237720039448) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 9298140915524447191126) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 7748461254658811691028) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 891803995751956615) (lf 3326221) (lf 8707800041680603316260) (lf 891803995751956615)) (node (lf 1368103) (lf 878304193596047406) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8043735265026314502172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 882806688410271800) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 3326269) (lf 8117504234619358806058) (lf 7600842263877932630150)) (node (lf 59927477755949) (lf 1135024766928781398) (lf 59927477755949) (lf 59927477755949)) (node (lf 16174948497) (lf 8855256906177794457646) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 7674584201973245181964) (lf 7584211023) (lf 7584211023))) (node (node (lf 7822230218758660702340) (lf 3539303) (lf 936846584397135922) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 6863008529720864587792) (lf 33538930286643) (lf 33538930286643)) (node (lf 1745049) (lf 8265123232001670463546) (lf 1745049) (lf 1745049)) (node (lf 8389599317) (lf 7231862348601457147924) (lf 8389599317) (lf 8389599317))) (node (node (lf 88521223348365) (lf 1008913528579162128) (lf 8707773037675025088580) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 100065759117336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 828739303625916428) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 7748524305053594992660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1106053) (lf 2105591) (lf 7674593222366639472676) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 1008895936929988632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11658900734477227950124) (lf 7896161310237346398232) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990885) (lf 909808494965243924) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3522845) (lf 7231925408891845099558) (lf 11476787339)) (node (lf 3825606693) (lf 1135014320561684532) (lf 3825606693) (lf 3825606693)) (node (lf 99740291233317385788735498) (lf 9297942734051098345516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 990899676537126980) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3359055) (lf 936849882931986480) (lf 3422724115)) (node (lf 61026049777679) (lf 8264825971336519286800) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 102266661453876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946257) (lf 828739301008605196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910037) (lf 3228021) (lf 8707809056576439468082) (lf 1677910037)) (node (lf 101167217918100) (lf 138548129792016) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191345281055680184474) (lf 123159932829786) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 7748398204264028389396) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 106501) (lf 17249050865) (lf 945846087204601892) (lf 106501)) (node (lf 10805813401) (lf 10940022812) (lf 10805813401) (lf 10805813401)) (node (lf 614467) (lf 9298275989428408090648) (lf 614467) (lf 614467)) (node (lf 860261) (lf 1044926379995160614) (lf 860261) (lf 860261))) (node (node (lf 86321394720907) (lf 3162411) (lf 7674737338654227218470) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 1135009371618508858) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 119858310889516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 990906273606893648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3408215) (lf 945863679390810160) (lf 1220629)) (node (lf 3288719377) (lf 6420241635954756255760) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 9298140896832749518900) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419347177) (lf 828739301277106188) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537361547) (lf 3539325) (lf 891820483057057852) (lf 10537361547)) (node (lf 1107986675685277846) (lf 9298239956233342550032) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 105181121531399715726983196) (lf 8855446074954330406990) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018041) (lf 801722101559345172) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 882795696851353733) (lf 3318163) (lf 945846087204700196) (lf 882795696851353733)) (node (lf 1466531) (lf 819749701120606252) (lf 1466531) (lf 1466531)) (node (lf 12027736550504854511682) (lf 7822239228152575868956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 120952655151152) (lf 1892455) (lf 1892455))) (node (node (lf 5301723147) (lf 3424567) (lf 8707664936990316838954) (lf 5301723147)) (node (lf 26941055131661) (lf 1080977173353726030) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271053890756686) (lf 8855446056262632734764) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057823917) (lf 7453151215494289850380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670547) (lf 3473761) (lf 1044949469739221040) (lf 117108525670547)) (node (lf 133603213615283) (lf 95667175669776) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 8855446061760190873654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332403) (lf 8707745985290935238668) (lf 8255332403) (lf 8255332403))) (node (node (lf 51131384602653) (lf 774708755769425936) (lf 990906273405468732) (lf 51131384602653)) (node (lf 12416639129) (lf 9150359763266782461976) (lf 12416639129) (lf 12416639129)) (node (lf 9298167940976811344028) (lf 9298167939321234718810) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298289549712696230074) (lf 945837291111677972) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 204817) (lf 3424531) (lf 8707908128071660404772) (lf 204817)) (node (lf 100617059360903) (lf 13087653934) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712327) (lf 9298113862040845713436) (lf 1712327) (lf 1712327)) (node (lf 16577781927) (lf 107756703440956) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 3195205) (lf 8707854088174666743850) (lf 2214731789)) (node (lf 59926403915789) (lf 1117015863829921888) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026216531) (lf 116559910174766) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449927759) (lf 8707601870102859120652) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691192343) (lf 3195245) (lf 1062947375842558002) (lf 3691192343)) (node (lf 29140480991253) (lf 8855256889685120040976) (lf 29140480991253) (lf 29140480991253)) (node (lf 2039961) (lf 117661569302606) (lf 2039961) (lf 2039961)) (node (lf 8389304373) (lf 747678905225494548) (lf 8389304373) (lf 8389304373))) (node (node (lf 720662262378037388) (lf 1134996725959720976) (lf 8707800059272789360708) (lf 720662262378037388)) (node (lf 138001260109995) (lf 9150404799263056248856) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 891789698409218060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946156) (lf 8560199058696801173524) (lf 140754468946156) (lf 140754468946156))))) (node (node (node (node (lf 1597573) (lf 2056431) (lf 765702099828031524) (lf 1597573)) (node (lf 1826977) (lf 1116999920173121560) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 8043744270026546003992) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1044916484390510612) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3490079) (lf 8560118003799113007142) (lf 13624500363)) (node (lf 860197) (lf 981884785264377910) (lf 860197) (lf 860197)) (node (lf 1053962173398212802) (lf 8855247897879028072492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570453523) (lf 3211601) (lf 1062950674377408560) (lf 5570453523)) (node (lf 91277957943849737030778894) (lf 6346382602065745772560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 119858847760436) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084186193) (lf 936825693676109836) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094462613) (lf 3252619) (lf 936849882932019256) (lf 101715094462613)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 131956428636256) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 801722100888240148) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409392645) (lf 2105593) (lf 6789203550022498926628) (lf 1409392645)) (node (lf 1319065) (lf 981891931620196380) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 8855211860285916020764) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 936842187357421610) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3359023) (lf 8560235097389424853030) (lf 95117487743109)) (node (lf 102815948431499) (lf 14362632278) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 138550008840236) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792478765) (lf 1044950569250971730) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 29139004497941) (lf 3359067) (lf 909835981346619440) (lf 29139004497941)) (node (lf 7583703085) (lf 94567664025616) (lf 7583703085) (lf 7583703085)) (node (lf 14295802005) (lf 102266795671606) (lf 14295802005) (lf 14295802005)) (node (lf 1153054011731837160) (lf 882782497342455820) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14698111123) (lf 3441023) (lf 990899676335603772) (lf 14698111123)) (node (lf 3825655861) (lf 6715317487938654404632) (lf 3825655861) (lf 3825655861)) (node (lf 123709890978005) (lf 8265105231896812109908) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 7674647256766074994708) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 581639) (lf 3227913) (lf 7674728330355460833316) (lf 581639)) (node (lf 99517413499013) (lf 11543273516) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 113260167282716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 97860763222066) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3359035) (lf 1062942977796046890) (lf 9731956871)) (node (lf 59926403964965) (lf 1008922877850550356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756624) (lf 9298239971626505338924) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9298240007368016167084) (lf 8559955859918876213260) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525703317) (lf 3162467) (lf 1062964968028782640) (lf 117108525703317)) (node (lf 133602945163411) (lf 9297942718657935556624) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843415) (lf 9298239977124063477814) (lf 1843415) (lf 1843415)) (node (lf 16846315731) (lf 8560280119092047478796) (lf 16846315731) (lf 16846315731))) (node (node (lf 51131384569869) (lf 878301992559493136) (lf 1062970465587003452) (lf 51131384569869)) (node (lf 16711622809) (lf 8264925054926368129048) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 7305793440084505690132) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1812045835) (lf 3227925) (lf 8560054953404329705510) (lf 1812045835)) (node (lf 1035927981531652258) (lf 1080971124630487086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638077637) (lf 8855446047466539712540) (lf 15638077637) (lf 15638077637)) (node (lf 66528037642343) (lf 114355585286204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3342661) (lf 882803388063301680) (lf 5436219409)) (node (lf 130303739125901) (lf 1117024662070427760) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 138550143057966) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 7231871351402665394188) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838921751) (lf 3342701) (lf 8707746006181656166450) (lf 5838921751)) (node (lf 3825639461) (lf 7896044212248988041232) (lf 3825639461) (lf 3825639461)) (node (lf 67626206978131) (lf 138552290541646) (lf 67626206978131) (lf 67626206978131)) (node (lf 13724936099872574701620) (lf 7674593213570546450452) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 990878240020267148) (lf 878296495538143256) (lf 8560280149878373056580) (lf 990878240020267148)) (node (lf 137451504222362) (lf 8855274908481676066840) (lf 137451504222362) (lf 137451504222362)) (node (lf 17248821469) (lf 990868890211549196) (lf 17248821469) (lf 17248821469)) (node (lf 140754468831452) (lf 8560226080294565445652) (lf 140754468831452) (lf 140754468831452)))))) (node (node (node (node (node (lf 90117) (lf 1007711) (lf 8707908119275567382548) (lf 90117)) (node (lf 221199) (lf 878304192119652376) (lf 8117513262709334491216) (lf 221199)) (node (lf 33539064438813) (lf 117657945423896) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 81370236190740) (lf 876645) (lf 876645))) (node (node (lf 5033385995) (lf 3375385) (lf 891803990382477350) (lf 5033385995)) (node (lf 7046750245) (lf 13087703092) (lf 7046750245) (lf 7046750245)) (node (lf 50033081278475) (lf 6715398563727063498796) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145191) (lf 129749620351036) (lf 16175145191) (lf 16175145191))) (node (node (lf 936836693155233932) (lf 3293511) (lf 990889780730806320) (lf 936836693155233932)) (node (lf 129753983303820) (lf 6346364587667236257808) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 8855446057362144362542) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 765688906493804556) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 3441009) (lf 7674755359649806499890) (lf 12282159251)) (node (lf 3557072917) (lf 113259361976336) (lf 3557072917) (lf 3557072917)) (node (lf 138003542139091) (lf 136353669906516) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986798647) (lf 765693303735009300) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 8658067577) (lf 801730896981262372) (lf 1204363)) (node (lf 1318945) (lf 878297595318222876) (lf 1318945) (lf 1318945)) (node (lf 2097336) (lf 8855419023669752184856) (lf 2097336) (lf 2097336)) (node (lf 1925283) (lf 909817291058266148) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3260709) (lf 1044926379994873894) (lf 24740957921293)) (node (lf 10920940896786848202788) (lf 1135014320695902262) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1695823) (lf 8855256905078282829868) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 3162451) (lf 115454224334896) (lf 14161191059)) (node (lf 130853629149350) (lf 7822122127965194256400) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995510293) (lf 8265069185507607035956) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991999184944) (lf 801717703512834060) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12416393365) (lf 3539321) (lf 8560172056890246201400) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 8265123208911926280208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 138555109113976) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121032761) (lf 909808493555744788) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 828752495416639524) (lf 4630814725)) (node (lf 303139) (lf 1116982328255512604) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 98966515908636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 107756703440944) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3162419) (lf 882798990016774186) (lf 774698310208405636)) (node (lf 8633913991695816810658) (lf 16107724912) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125265038) (lf 8265096202707324796972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314407980) (lf 6051198665889813790732) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980732527781374738436) (lf 3244381) (lf 1062958370958917680) (lf 83418980732527781374738436)) (node (lf 63225878470707) (lf 8264916043329066860560) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834326425623) (lf 117659958689846) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 1062926485121630220) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 107212852977692) (lf 945864778902454332) (lf 1286173)) (node (lf 3825639449) (lf 9150287705672744402968) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 9298276022413756923988) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 828743699323617300) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 7748569349845961801764) (lf 11208417415)) (node (lf 1026915284114751620) (lf 1116987276527599660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 131951865233436) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 1044932977064665138) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3178813) (lf 8117450191423830261802) (lf 11745222791)) (node (lf 26941055082509) (lf 1008923977362178134) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595473) (lf 9297969756748374245422) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 6567779557548658819084) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 3342691) (lf 882803388063383602) (lf 6641530511650192507012)) (node (lf 8929061900174174208146) (lf 8264952072126085890064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843413) (lf 136351925076026) (lf 1843413) (lf 1843413)) (node (lf 8121114709) (lf 6567779561946705330196) (lf 8121114709) (lf 8121114709))) (node (node (lf 86322065875085) (lf 954870333050617872) (lf 8117459212916736180292) (lf 86322065875085)) (node (lf 67624059232307) (lf 8855247886883911794712) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 76972189679628) (lf 1843423) (lf 1843423)) (node (lf 8389500989) (lf 8560172037099036901396) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 155659) (lf 909375) (lf 6789149506826970382372) (lf 155659)) (node (lf 516119) (lf 963859940656201752) (lf 8707908158857985982556) (lf 516119)) (node (lf 68723570810925) (lf 136349643374616) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 81370236289044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3391773) (lf 1044926379994775590) (lf 10403029131)) (node (lf 466983) (lf 1008905283517022260) (lf 466983) (lf 466983)) (node (lf 12175256455500754599946) (lf 8264925065921484406828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016101) (lf 909834883244310596) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3244363) (lf 882806686598234160) (lf 1204243)) (node (lf 26941189349415) (lf 83572547584016) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 9298239972726016966702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 8560054939110678544396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429905047) (lf 3539313) (lf 8560226096787239862322) (lf 14429905047)) (node (lf 99517816152213) (lf 123154966773776) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003407855819) (lf 131955757547606) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 7305676346494193844244) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 891802890870849572) (lf 1597587)) (node (lf 2214797329) (lf 878301993364799516) (lf 2214797329) (lf 2214797329)) (node (lf 1597507) (lf 9298167903037351002136) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1044925280483532836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997286160605194) (lf 3375401) (lf 8117450189224807006246) (lf 9887652997286160605194)) (node (lf 90067113590792198824411146) (lf 1008908582051905594) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523106831) (lf 113261241024556) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161240211) (lf 3293523) (lf 891820483057057840) (lf 14161240211)) (node (lf 3288719405) (lf 8855139796094808195088) (lf 3288719405) (lf 3288719405)) (node (lf 14295916741) (lf 8855392017465150701620) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279994892218925104) (lf 8117369110137863028748) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6107144219) (lf 3391869) (lf 8707800052675719594040) (lf 6107144219)) (node (lf 135802102669479) (lf 9150593946049359642640) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 9150548944137946316878) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130745) (lf 1044916484390125588) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 891802890870947876) (lf 11074183301)) (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 8855247889082935050268) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 114354578513968) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3326259) (lf 1062942977795948586) (lf 1171471)) (node (lf 1417261) (lf 16913031292) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 8265105209906579554348) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 666609714691473420) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840616371656237060) (lf 3375457) (lf 1062960569982206000) (lf 83418980840616371656237060)) (node (lf 102816619602099) (lf 6641611572038928285712) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650899) (lf 138550679928886) (lf 16577650899) (lf 16577650899)) (node (lf 942131) (lf 7748515293456293724172) (lf 942131) (lf 942131))) (node (node (lf 18143888187405) (lf 878285499884830736) (lf 990902974870536252) (lf 18143888187405)) (node (lf 12416639157) (lf 94568200896536) (lf 12416639157) (lf 12416639157)) (node (lf 139103053717661) (lf 9298167937122211463254) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 882786895388966932) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1677860871) (lf 3457297) (lf 8117513238520078680100) (lf 1677860871)) (node (lf 3691372583) (lf 11677319203) (lf 3691372583) (lf 3691372583)) (node (lf 14027382981) (lf 8265096193911231774748) (lf 14027382981) (lf 14027382981)) (node (lf 16040911047) (lf 945857083193573432) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3350935) (lf 8707800044979138199594) (lf 1187857)) (node (lf 59926672416781) (lf 1008926176385433690) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069898670224) (lf 102266258800686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 7748371178268217606156) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957683957892) (lf 3211625) (lf 945853783786094642) (lf 7822230220957683957892)) (node (lf 3825639475) (lf 100065222246416) (lf 3825639475) (lf 3825639475)) (node (lf 2040033) (lf 8855446063959214129210) (lf 2040033) (lf 2040033)) (node (lf 8389599285) (lf 7674584206371291693076) (lf 8389599285) (lf 8389599285))) (node (node (lf 121506840682645) (lf 1080953530431176720) (lf 7748569367438147846212) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 7896026202248525037592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 76972189777932) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8707754996888236507156) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138821) (lf 2105583) (lf 8117315080136474017828) (lf 1138821)) (node (lf 1319067) (lf 1008913529116033048) (lf 1319067) (lf 1319067)) (node (lf 11658900734477227950108) (lf 8043735262827291246616) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876163) (lf 936830092729516052) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3359007) (lf 8117369124431514189862) (lf 13624270987)) (node (lf 401445) (lf 878304194132918326) (lf 401445) (lf 401445)) (node (lf 129207314800843) (lf 98967589650476) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 1044942872669577284) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3490127) (lf 945857082320945200) (lf 5570207763)) (node (lf 91277957943850287122169894) (lf 8855121781696298680336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 7822257255745224917044) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 76969840869388) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2214797333) (lf 3277173) (lf 8560280139982768406578) (lf 2214797333)) (node (lf 828761849185206420) (lf 8265069165716397735952) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 131956025983066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 8117333085738890510356) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 172037) (lf 17249050849) (lf 990882084149395492) (lf 172037)) (node (lf 10805813393) (lf 13087506460) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 6420241642551826022428) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 93464864096298) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3244331) (lf 8560199068592405823526) (lf 95117487743115)) (node (lf 102816082665643) (lf 1135014320964337722) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300615) (lf 123156845821996) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 1044949469739343952) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 3424599) (lf 990899676335603760) (lf 15944596496403)) (node (lf 7583703087) (lf 6641602564839673528336) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 8855446060660679245876) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 7674674273965792755724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550643867) (lf 3359103) (lf 909834881834975292) (lf 12550643867)) (node (lf 1107986675685179542) (lf 9298275985030361579536) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861148) (lf 9298167932724164952142) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712016057) (lf 7231925398996240449556) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 3326211) (lf 990882084149493796) (lf 1105927)) (node (lf 1351717) (lf 837764099630121004) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 8264961085922410414108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 127550328660016) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723143) (lf 3473719) (lf 882798990016872490) (lf 5301723143)) (node (lf 59926672416811) (lf 1117005970372755534) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513262256791076880) (lf 9150593961442522431532) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104396091565) (lf 7674512144379207122956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283283) (lf 3490145) (lf 1062963868517138480) (lf 117110136283283)) (node (lf 133602810945683) (lf 8264925050528321617936) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101255893) (lf 9150593966940080570422) (lf 15101255893) (lf 15101255893)) (node (lf 7718199347) (lf 8117504218126684389388) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537050976269) (lf 878296495001272336) (lf 1044949469739221052) (lf 33537050976269)) (node (lf 16711622839) (lf 9297933715856727310360) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 9298239996915272777818) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 990873288056471572) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188963496839135236) (lf 3490067) (lf 765703199339659302) (lf 1188963496839135236)) (node (lf 127005875364007) (lf 963877534318641198) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077639) (lf 8043744272225569259548) (lf 15638077639) (lf 15638077639)) (node (lf 15503777959) (lf 107758515421244) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 3227973) (lf 8707908131370195288106) (lf 3288473613)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618214931) (lf 123156980039726) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927727) (lf 6272640659568023879692) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838675991) (lf 3244397) (lf 7674728338052042227762) (lf 5838675991)) (node (lf 3557187621) (lf 9150404794865009737744) (lf 3557187621) (lf 3557187621)) (node (lf 1117015867253227672) (lf 123159127523406) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13724936103172049240148) (lf 6567788569145960087572) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 8117288054694580748428) (lf 734172511369134104) (lf 8117513256112264724548) (lf 8117288054694580748428)) (node (lf 102816283967642) (lf 9297978751853001097240) (lf 102816283967642) (lf 102816283967642)) (node (lf 106390194929471084095471648) (lf 909804096918732812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 140754468946140) (lf 8707773011286746021908) (lf 140754468946140) (lf 140754468946140))))) (node (node (node (node (lf 1138823) (lf 2023663) (lf 765702100633337892) (lf 1138823)) (node (lf 1269911) (lf 1134996726496591896) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 8265105198911463276568) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1062930883168428052) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3522847) (lf 882796790993616934) (lf 7453250302387237781643)) (node (lf 466993) (lf 1008906383028650038) (lf 466993) (lf 466993)) (node (lf 981897982089117834) (lf 9297969755648862617644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 936857580520210502) (lf 7449960491) (lf 7449960491))) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 107756703416368) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 6420169578360718196752) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 123157382692916) (lf 5704933445) (lf 5704933445)) (node (lf 70926084186161) (lf 945832893065068556) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893333) (lf 3375481) (lf 990893079265771576) (lf 10268893333)) (node (lf 30239992635415) (lf 8265105194513416765456) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 136354475212896) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147497) (lf 828743699055116308) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 2483134469) (lf 17248952545) (lf 801730897652367396) (lf 2483134469)) (node (lf 1319057) (lf 1008895937198424092) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 6641611578635998052380) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1044928579018416170) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3440943) (lf 8560280133385698639910) (lf 95118293082253)) (node (lf 129205167038635) (lf 14362894422) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8265069181109560524844) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 1062964968028889170) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3391835) (lf 936857579513495600) (lf 46731190542357)) (node (lf 62125695672337) (lf 7600833256674315042832) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 8264979114614571089974) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 891789696731414540) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550627467) (lf 3473791) (lf 1044942872669356092) (lf 12550627467)) (node (lf 66524279136309) (lf 85772107743256) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 8265123246295321624660) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 7748434233061047418900) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 7748515306650433257508) (lf 4764852231)) (node (lf 125906229502117) (lf 13087637548) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101703) (lf 116558702215196) (lf 14430101703) (lf 14430101703)) (node (lf 7449927751) (lf 97862910705714) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3391803) (lf 7305793452179133595690) (lf 11745239183)) (node (lf 33538124898317) (lf 1117009268907638868) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 9298276000423524368428) (lf 15101206735) (lf 15101206735)) (node (lf 1080994218402152620) (lf 8707529812508821061644) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 3195235) (lf 1044956066809086000) (lf 99516339626117)) (node (lf 133603213598867) (lf 6862999522521609830416) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950551) (lf 9298276005921082507318) (lf 16711950551) (lf 16711950551)) (node (lf 16846315699) (lf 8707854071681992327180) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 837759150552727568) (lf 1062977062656868412) (lf 85837127537679366701088780)) (node (lf 1116994424628740248) (lf 8855220865286147522584) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 68727732019261) (lf 7453367392674450538516) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2885787659) (lf 3277077) (lf 801731996492890150) (lf 2885787659)) (node (lf 1035923583015338118) (lf 1116999921649516590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1908933) (lf 9150593952646429409308) (lf 1908933) (lf 1908933)) (node (lf 8121032807) (lf 115455096930364) (lf 8121032807) (lf 8121032807))) (node (node (lf 82209907429036952849072140) (lf 3162439) (lf 891810587452260400) (lf 82209907429036952849072140)) (node (lf 130303739076749) (lf 1135039058432458864) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438020456222074355730) (lf 8265069182209072152622) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194343) (lf 8117315066942334484492) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 3211631) (lf 7453376416366379712562) (lf 84023517546404981246148614)) (node (lf 3825639445) (lf 8264979093723850162192) (lf 3825639445) (lf 3825639445)) (node (lf 51133398278171) (lf 117661971955796) (lf 51133398278171) (lf 51133398278171)) (node (lf 13724936103171109584948) (lf 7748380189865518874644) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 990879889489035404) (lf 878297595049787416) (lf 8707854102468317904964) (lf 990879889489035404)) (node (lf 1126002723126591642) (lf 9150422813661565763608) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304993) (lf 1044912086343999500) (lf 15101304993) (lf 15101304993)) (node (lf 1056887) (lf 8707800032884510294036) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 155653) (lf 974959) (lf 6272640672762163413028) (lf 155653)) (node (lf 516123) (lf 10939990040) (lf 8560235120479169036368) (lf 516123)) (node (lf 68723570860077) (lf 119856968712216) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 801722103908155412) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3424537) (lf 936839987327270950) (lf 5033517067)) (node (lf 3825606695) (lf 927848737702264884) (lf 3825606695) (lf 3825606695)) (node (lf 58829174300683) (lf 95669054717996) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712016103) (lf 129749620613180) (lf 16712016103) (lf 16712016103))) (node (node (lf 936836693155233932) (lf 3342663) (lf 1044932977064558640) (lf 936836693155233932)) (node (lf 1062944631225090188) (lf 6420151563962208682000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410953375891) (lf 9150593962542034059310) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 7231889365801174908940) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 3457393) (lf 8707773027779420438578) (lf 14429642899)) (node (lf 93089501971846011145191444) (lf 116557896908816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733439131) (lf 138552693194836) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986667575) (lf 6567806583544469602324) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 8658067569) (lf 828752495148138532) (lf 1335435)) (node (lf 2214830105) (lf 810737553593761820) (lf 2214830105) (lf 2214830105)) (node (lf 17181376672) (lf 9298140881439586730008) (lf 17181376672) (lf 17181376672)) (node (lf 1990851) (lf 936838888822538276) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3309861) (lf 1062940778772791334) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 13087752250) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 9297978762848117375020) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 936859779543466058) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3195219) (lf 120952453562416) (lf 12013723795)) (node (lf 130853629149326) (lf 7895909104260166680592) (lf 130853629149326) (lf 130853629149326)) (node (lf 6241820693) (lf 8855364995867386429492) (lf 6241820693) (lf 6241820693)) (node (lf 111225344864161882050265136) (lf 7305712370893166362636) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416458905) (lf 3187075) (lf 7674755362948341383224) (lf 12416458905)) (node (lf 101717107957927) (lf 8855419019271705673744) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 7896161339924160348238) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259417144) (lf 936830091722620948) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 319523) (lf 1116999920441557020) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 7822230220953321111580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 107758515421232) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907479523466) (lf 3227955) (lf 936842186350526506) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 16643981347) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092016033906830) (lf 8855392013067104190508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 6272559594774731063308) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237074) (lf 3277149) (lf 936859778536783920) (lf 83418980840616371656237074)) (node (lf 92487031319406406334308386) (lf 8855211853688846254096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672278) (lf 123157516910646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974963) (lf 7305793435686459179020) (lf 974963) (lf 974963))) (node (node (lf 15944730714125) (lf 107214061027363) (lf 990900775847247932) (lf 15944730714125)) (node (lf 8120639541) (lf 9297861658262689251352) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8265123247394833252438) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 7231952420594004721684) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3260685) (lf 8117504231320823922724) (lf 13355901063)) (node (lf 1026919682161262724) (lf 1135001675037114412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 136349911810076) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1062947375842582578) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3244349) (lf 8560172049193664806954) (lf 13892706439)) (node (lf 59926672416805) (lf 1080981571400237142) (lf 59926672416805) (lf 59926672416805)) (node (lf 16175079633) (lf 100067235512366) (lf 16175079633) (lf 16175079633)) (node (lf 7584211051) (lf 738667308729532428) (lf 7584211051) (lf 7584211051))) (node (node (lf 7822122132367603810436) (lf 3424615) (lf 891810587452342322) (lf 7822122132367603810436)) (node (lf 8929061901273685835922) (lf 8855247882485865283600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950549) (lf 138550948364346) (lf 16711950549) (lf 16711950549)) (node (lf 8389550133) (lf 6789140490831622602772) (lf 8389550133) (lf 8389550133))) (node (node (lf 121506572230805) (lf 963877532305375248) (lf 8707755023276515573828) (lf 121506572230805)) (node (lf 67624059232299) (lf 9297969744653746339864) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 801717703714160652) (lf 1827035) (lf 1827035)) (node (lf 8389369917) (lf 8707745989688981749780) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 548875) (lf 115457138689183988937637950) (lf 747687702123823140) (lf 548875)) (node (lf 778263) (lf 963877532842246168) (lf 778263) (lf 778263)) (node (lf 68723570810909) (lf 138548666662936) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3440925) (lf 1062940778772693030) (lf 11476770955)) (node (lf 7046897703) (lf 1008913530995081268) (lf 7046897703) (lf 7046897703)) (node (lf 12175328513094792527882) (lf 8855220876281263800364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712081641) (lf 936856481008582724) (lf 16712081641) (lf 16712081641))) (node (node (lf 1543675923) (lf 3293515) (lf 891813885987192880) (lf 1543675923)) (node (lf 26941189349391) (lf 7822104113566684741648) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929188018558074372242) (lf 8855256909476329340980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 8707628891700623392780) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 3178869) (lf 8707800049377184710706) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 131951059927056) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 136353804124246) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 7453250299084138692628) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 909817289648767012) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 837759151358033948) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 9150666008041444212760) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1062939679261450276) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997285959254020) (lf 3506473) (lf 8560172046994641551398) (lf 9887652997285959254020)) (node (lf 90068884532267570048622626) (lf 1080971125435793466) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 116559775957036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 1062960569982378058) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161436819) (lf 3342675) (lf 909834881834975280) (lf 14161436819)) (node (lf 26941189365777) (lf 9150287701274697891856) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916693) (lf 9298113875234985246772) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107241) (lf 8560090967907697573900) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6107389979) (lf 3416479) (lf 8560280143281303289912) (lf 6107389979)) (node (lf 828762948696850582) (lf 9298167898639304491024) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718556701) (lf 9298122896727891165262) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018089) (lf 1062930883168043028) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 909817289648865316) (lf 13221666949)) (node (lf 1368227) (lf 878297596391964716) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 9297969746852769595420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 114355585286192) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 3424565) (lf 801734196187250730) (lf 3154255887)) (node (lf 26941055131685) (lf 963883583041880142) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434513) (lf 9298122878036193493036) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 7231790286609372577804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657363) (lf 3408225) (lf 945870276460675120) (lf 86321931657363)) (node (lf 133602945179827) (lf 6715398548333900709904) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134423) (lf 8265096208204882935862) (lf 14430134423) (lf 14430134423)) (node (lf 7986896947) (lf 8117450174931155845132) (lf 7986896947) (lf 7986896947))) (node (node (lf 33537319477269) (lf 734172510832263184) (lf 1044946171204288572) (lf 33537319477269)) (node (lf 101717107974297) (lf 8264916047727113371672) (lf 101717107974297) (lf 101717107974297)) (node (lf 1135030266232520916) (lf 9298239994716249522262) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 909808493555843092) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 139271) (lf 3490065) (lf 8560280132286187012132) (lf 139271)) (node (lf 56628540203047) (lf 11678277678) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630405) (lf 8855392004271011168284) (lf 1630405) (lf 1630405)) (node (lf 16040911015) (lf 990893079467360312) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 3547567) (lf 8707809052178392956970) (lf 1140973581)) (node (lf 33538124849165) (lf 1080987066810892384) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 8264979110216524578862) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 8117306059743079727116) (lf 7449960527) (lf 7449960527))) (node (node (lf 7822230220957885309060) (lf 3309929) (lf 990889780730888242) (lf 7822230220957885309060)) (node (lf 33538661834773) (lf 7822239221555506102288) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843353) (lf 9150593969139103825978) (lf 1843353) (lf 1843353)) (node (lf 8121000021) (lf 7748371182666264117268) (lf 8121000021) (lf 8121000021))) (node (node (lf 121506840682637) (lf 1080971122617221136) (lf 8117504248913009967172) (lf 121506840682637)) (node (lf 94905178124557991190806554) (lf 8264961083723387158552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695248) (lf 882782497342480396) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224653533) (lf 7674755343157132083220) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 2105567) (lf 8560036937906308562980) (lf 1204357)) (node (lf 1319063) (lf 1080953530968047640) (lf 1319063) (lf 1319063)) (node (lf 95509714816837451367415836) (lf 8265096191712208519192) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3408159) (lf 8560090982201348735014) (lf 11476885643)) (node (lf 7046832165) (lf 13087719478) (lf 7046832165) (lf 7046832165)) (node (lf 120410416439435) (lf 7822230229749414133804) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 1062957271447273535) (lf 8255283307) (lf 8255283307))) (node (node (lf 3422740499) (lf 3539279) (lf 990893079265738800) (lf 3422740499)) (node (lf 91277957943850287122169870) (lf 9150269686876188377104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 116560312827956) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695761) (lf 882782497342357516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 3309941) (lf 8707854092572713254962) (lf 3825410069)) (node (lf 99517749035156) (lf 7896161305839299887120) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029609626) (lf 136354072559706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 8560054943508725055508) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 303109) (lf 2105597) (lf 1044925280483147812) (lf 303109)) (node (lf 1319069) (lf 927848736091652124) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 6641602571436743295004) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 882798991828877354) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3260715) (lf 8560226090190170095654) (lf 95118293049483)) (node (lf 96218878664843) (lf 13826023502) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967755) (lf 131952938975276) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930667) (lf 1062963868517261392) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29138736029715) (lf 3490135) (lf 1044942872669356080) (lf 29138736029715)) (node (lf 62125695688721) (lf 6715389541134645952528) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804037) (lf 9298167918430513791028) (lf 14832804037) (lf 14832804037)) (node (lf 141303419347153) (lf 8560117989505461846028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698127515) (lf 3383707) (lf 936856480001851452) (lf 14698127515)) (node (lf 1107986125593821334) (lf 6420169582758764707864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492372788973043740) (lf 9150666037728258162766) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315186360) (lf 7305712375291212873748) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 122887) (lf 3178761) (lf 1044925280483246116) (lf 122887)) (node (lf 3557138469) (lf 11543085091) (lf 3557138469) (lf 3557138469)) (node (lf 12027736546106338197510) (lf 9150404801462079504412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 127550328922160) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301985295) (lf 3506487) (lf 990885382684377130) (lf 5301985295)) (node (lf 33538124898341) (lf 1135020368882270286) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052884099088) (lf 9298167914032467279916) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104127590573) (lf 7748299120674179547148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657349) (lf 3514795) (lf 990907372917112880) (lf 86321931657349)) (node (lf 102816619585683) (lf 8855220860888101011472) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761493) (lf 9298167919530025418806) (lf 1761493) (lf 1761493)) (node (lf 16577880275) (lf 8707800028486463782924) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237020685) (lf 878297594512916496) (lf 1062963868517138492) (lf 51129237020685)) (node (lf 12416622745) (lf 6715398552731947221016) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 9150666047623862812768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615725) (lf 1044916484390223892) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1138699) (lf 3178773) (lf 765703200144965670) (lf 1138699)) (node (lf 127005338427527) (lf 1008901984982138926) (lf 127005338427527) (lf 127005338427527)) (node (lf 1908935) (lf 8265123215508996046876) (lf 1908935) (lf 1908935)) (node (lf 9076870068535266164902) (lf 108858027065404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957261) (lf 3260741) (lf 828760191729549360) (lf 5435957261)) (node (lf 95119232770189) (lf 1135030262339436640) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020456222141603906) (lf 131953073193006) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 747674507178983436) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838659603) (lf 3260781) (lf 8117450195821876772914) (lf 5838659603)) (node (lf 3557187605) (lf 9297978747454954586128) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 131955220676686) (lf 1794139) (lf 1794139)) (node (lf 13724936103172049240116) (lf 747678906030800916) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 990879889489084564) (lf 878287699444989976) (lf 8560235113882099269700) (lf 990879889489084564)) (node (lf 137451504287914) (lf 102264782405656) (lf 137451504287914) (lf 137451504287914)) (node (lf 12987084341976450596896) (lf 936825694683004940) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606910172) (lf 7748569341049868779540) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1204359) (lf 1958111) (lf 7674611236765148987428) (lf 1204359)) (node (lf 1269903) (lf 1135014318682636312) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 8855401009271242670104) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 90166329212964) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3178789) (lf 891803990382575654) (lf 1155085)) (node (lf 7046897713) (lf 1080963977066709046) (lf 7046897713) (lf 7046897713)) (node (lf 1053955576127045770) (lf 100067101294636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 3260753) (lf 108856349261872) (lf 10134659219)) (node (lf 131403384971431) (lf 6641530507245635469328) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 131953475846196) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722499121) (lf 990868890009862156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393367) (lf 3424633) (lf 1044936275599523896) (lf 12416393367)) (node (lf 93694038668630720082395158) (lf 8855401004873196158992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 138553498501216) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147449) (lf 81367887380500) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 4630618117) (lf 2105585) (lf 7674647265562168016932) (lf 4630618117)) (node (lf 15100813457) (lf 1008913529384468508) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 95667980976156) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 101159298072624) (lf 827461) (lf 827461))) (node (node (lf 95118293049477) (lf 3457327) (lf 8707908129171172032550) (lf 95118293049477)) (node (lf 102816082649227) (lf 14631329882) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 8855364991469339918380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 1044956066809110620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46732801155093) (lf 3440987) (lf 945864778902454320) (lf 46732801155093)) (node (lf 7583703057) (lf 7822194185559232315408) (lf 7583703057) (lf 7583703057)) (node (lf 990909030104334484) (lf 9150422830154240180278) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837136) (lf 936825693676208140) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14698111115) (lf 3506559) (lf 1062957271447273532) (lf 14698111115)) (node (lf 3825655833) (lf 8043483061248158040088) (lf 3825655833) (lf 3825655833)) (node (lf 123709890977949) (lf 9298140914424935563348) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 8117369114535909539860) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 8560172045895129923620) (lf 4765048839)) (node (lf 125906229436549) (lf 963864889196724268) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 117658213859356) (lf 15503843527) (lf 15503843527)) (node (lf 7986798663) (lf 882803389875388466) (lf 7986798663) (lf 7986798663))) (node (node (lf 13892722831) (lf 3440955) (lf 7453367404769078444074) (lf 13892722831)) (node (lf 59927477723179) (lf 1135023667417153620) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948559) (lf 98967723868206) (lf 16174948559) (lf 16174948559)) (node (lf 1135039063399415980) (lf 6125057699778824273932) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117108525670533) (lf 3228003) (lf 1062970465587003440) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 98965710602256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101255833) (lf 117660227125306) (lf 15101255833) (lf 15101255833)) (node (lf 16309182643) (lf 8707908114877520871436) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 7453376426261984362564) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9150368770466037219352) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 666609717040283660) (lf 778331) (lf 778331)) (node (lf 8658067565) (lf 7674728321559367811092) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 5033271307) (lf 3293461) (lf 828753594659766310) (lf 5033271307)) (node (lf 1035927981061849222) (lf 878301994975412276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1908945) (lf 9298167905236374257692) (lf 1908945) (lf 1908945)) (node (lf 8121098345) (lf 120952655151164) (lf 8121098345) (lf 8121098345))) (node (node (lf 114908697059469) (lf 3211591) (lf 909824986230177840) (lf 114908697059469)) (node (lf 95119165653132) (lf 1135039060579942512) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410953392339) (lf 8265096203806836424750) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 8560036924712169029644) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893331) (lf 3285391) (lf 7748524321546269409330) (lf 10268893331)) (node (lf 33538661720085) (lf 8855274904083629555728) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 119860995244116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 8117315071340380995604) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 878300893584719896) (lf 8707908145663846449220) (lf 270359)) (node (lf 33539064504365) (lf 9297996766251510611992) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474257) (lf 1062926485121916940) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056879) (lf 8117513229723985657876) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 90119) (lf 974943) (lf 747687701318516772) (lf 90119)) (node (lf 778267) (lf 13087473688) (lf 8560280156475442823248) (lf 778267)) (node (lf 68723570860061) (lf 123155503644696) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 828743701672427540) (lf 942183) (lf 942183))) (node (node (lf 80396297311661228071944203) (lf 3490073) (lf 945847186716229670) (lf 80396297311661228071944203)) (node (lf 401447) (lf 954870335466537012) (lf 401447) (lf 401447)) (node (lf 58829979607051) (lf 7822203208151649861676) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803301) (lf 891820484734795844) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114359947894926) (lf 3162443) (lf 1062947375842476080) (lf 114359947894926)) (node (lf 129753983254668) (lf 6641512492847125954576) (lf 129753983254668) (lf 129753983254668)) (node (lf 133605361344659) (lf 9298167915131978907694) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911023) (lf 7674611223571009454092) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 3482023) (lf 7748569357542543196210) (lf 12282159239)) (node (lf 101716973740197) (lf 117657408552976) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139083) (lf 119861129461846) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 765693304540315668) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1597579) (lf 8658067553) (lf 90163980402724) (lf 1597579)) (node (lf 2214830097) (lf 878300893853155356) (lf 2214830097) (lf 2214830097)) (node (lf 2097312) (lf 8855446045267516456984) (lf 2097312) (lf 2097312)) (node (lf 1990819) (lf 945846088077295652) (lf 1990819) (lf 1990819))) (node (node (lf 9887580933094851559428) (lf 3326245) (lf 7674728331454972461094) (lf 9887580933094851559428)) (node (lf 32438747504683) (lf 927848738104918074) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139599) (lf 102266124582956) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3227987) (lf 127550328635440) (lf 14161207443)) (node (lf 130853629116558) (lf 8043483056850111528976) (lf 130853629116558) (lf 130853629116558)) (node (lf 5704818709) (lf 8043735278220454035508) (lf 5704818709) (lf 5704818709)) (node (lf 111225898279995991998988336) (lf 7674647252368028483596) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269787) (lf 3219847) (lf 7748569360841078079544) (lf 1269787)) (node (lf 101717107957911) (lf 9298140877041540218896) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 8265096221399022469198) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130793) (lf 945837291111579668) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8117396144929766834212) (lf 11074117765)) (node (lf 352291) (lf 1134996726765027356) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 7896017197248293535772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 108858027065392) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3277107) (lf 990885382684278826) (lf 774704907278172292)) (node (lf 8633913990596238000266) (lf 16643981379) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 9150539918246993887276) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314358828) (lf 666609713886167052) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980840614172431630340) (lf 3293533) (lf 990902974870536240) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 9150359758868735950864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 131953610063926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007731) (lf 7453367388276404027404) (lf 1007731) (lf 1007731))) (node (node (lf 33537051025429) (lf 1597475) (lf 1062958370958917692) (lf 33537051025429)) (node (lf 66524279119897) (lf 6420241640352802766872) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890928797) (lf 9150566962934502342742) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 7674674278363839266836) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 8560226089090658467876) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 878301994572759086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151111) (lf 138548935098396) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1062947375842844722) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3277117) (lf 8707746001783609655338) (lf 13892968591)) (node (lf 33538393350157) (lf 1117010368419266646) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206673) (lf 8264961095818015064110) (lf 15101206673) (lf 15101206673)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957885309074) (lf 3506535) (lf 909824986230259762) (lf 7822230220957885309074)) (node (lf 1482805) (lf 9297969740255699828752) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 8265069188806141919290) (lf 2040021) (lf 2040021)) (node (lf 8389599333) (lf 738671706776043540) (lf 8389599333) (lf 8389599333))) (node (node (lf 121506572230797) (lf 1008895936393117712) (lf 8560199085085080240196) (lf 121506572230797)) (node (lf 32439015923739) (lf 6863008534118911098904) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 801717705861644300) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 7674737328758622568468) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105595) (lf 7231871364596804927524) (lf 77978150488493595035746308)) (node (lf 778255) (lf 981874339165716504) (lf 778255) (lf 778255)) (node (lf 68723570745373) (lf 8855364980474223640600) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3490077) (lf 801731997163995174) (lf 13624254603)) (node (lf 860199) (lf 1135006073083625524) (lf 860199) (lf 860199)) (node (lf 12175328519691862294538) (lf 9150368781461153497132) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 945863680263340100) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812111379) (lf 3342667) (lf 909828284765110320) (lf 1812111379)) (node (lf 61026049810447) (lf 7895891089861657165840) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929206032956583854226) (lf 9297978767246163886132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129856946281) (lf 801717702841729036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3195253) (lf 8560235103986494619698) (lf 1253401)) (node (lf 101167217918116) (lf 136349106503696) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956933029675210) (lf 138552827412566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 7674611227969055965204) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 17249050873) (lf 936838887815643172) (lf 1089541)) (node (lf 6509830161) (lf 878304192388087836) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 9298239960631389061144) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 882796792805621798) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997286160605188) (lf 3522857) (lf 8707745999584586399782) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 1116999922454822970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 117659287601196) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 945870277333106768) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 936856480001851440) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 9297861653864642740240) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785989) (lf 8265123228703135580212) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107217) (lf 8707664920497642422284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361555) (lf 3506557) (lf 8707854095871248138296) (lf 10537361555)) (node (lf 1107986675685277862) (lf 9150666003643397701648) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839492374438441861204) (lf 8265123242996786741326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956185273) (lf 6789203541226405904404) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 936838887815741476) (lf 13221798021)) (node (lf 1400995) (lf 810742501865848876) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 115455096930352) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5301739535) (lf 3359031) (lf 8560090984400371990570) (lf 5301739535)) (node (lf 33538393350187) (lf 1008919579315667022) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 8265123224305089069100) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 7305577262904345001996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626131) (lf 3440993) (lf 990906273405468720) (lf 99516339626131)) (node (lf 102816485367955) (lf 6862972500923845558288) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650887) (lf 8855401025763917086774) (lf 16577650887) (lf 16577650887)) (node (lf 8255332435) (lf 8560172032700990390284) (lf 8255332435) (lf 8255332435))) (node (node (lf 33537319477261) (lf 878287698908119056) (lf 945870276460675132) (lf 33537319477261)) (node (lf 136901614297269) (lf 8855211858086892765208) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008927827197329564) (lf 8855446081551400173658) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 936830091722719252) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 204807) (lf 3522833) (lf 8707854084876131860516) (lf 204807)) (node (lf 88859811120685952352403462) (lf 11677491246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995717) (lf 9150539909450900865052) (lf 15637995717) (lf 15637995717)) (node (lf 16577781959) (lf 1062950674377728056) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3178821) (lf 8560280135584721895466) (lf 26939175854093)) (node (lf 59927477723173) (lf 1080987068958376032) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 113261375242286) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960495) (lf 8560027917512914272268) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 3178861) (lf 1044932977064640562) (lf 1237015)) (node (lf 4094074931) (lf 8264961079325340647440) (lf 4094074931) (lf 4094074931)) (node (lf 16711950489) (lf 116562057658446) (lf 16711950489) (lf 16711950489)) (node (lf 8120868917) (lf 8560027921910960783380) (lf 8120868917) (lf 8120868917))) (node (node (lf 121506572181645) (lf 1116999919636250640) (lf 8560226106682844512324) (lf 121506572181645)) (node (lf 102816351084699) (lf 8855256894083166552088) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600452128) (lf 882782499154460684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060609606910172) (lf 7748542319452104507412) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1335429) (lf 2056439) (lf 8707610890496253411364) (lf 1335429)) (node (lf 1319055) (lf 1080971123154092056) (lf 1319055) (lf 1319055)) (node (lf 11658900734476825231388) (lf 9298113859841822457880) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351))) (node (node (lf 13624369291) (lf 3440927) (lf 8707664934791293583398) (lf 13624369291)) (node (lf 466981) (lf 963877534855512118) (lf 466981) (lf 466981)) (node (lf 129206509461643) (lf 8264952087519248678956) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 1062957271447494724) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422773267) (lf 3178833) (lf 1044936275599491120) (lf 3422773267)) (node (lf 91277957943850287122137102) (lf 9297843639466133225488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 117659824472116) (lf 6241820755) (lf 6241820755)) (node (lf 62129722695729) (lf 891789696731316236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330428900450345598996) (lf 3342709) (lf 8707908135768241799218) (lf 10330428900450345598996)) (node (lf 101167217803412) (lf 8855391997673941401616) (lf 101167217803412) (lf 101167217803412)) (node (lf 9224371956382669815962) (lf 138553095848026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 8707628896098669903892) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 565253) (lf 17249018097) (lf 1062939679261065252) (lf 565253)) (node (lf 15100813469) (lf 963877533110681628) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 94568469331996) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 909820589593149482) (lf 893029) (lf 893029))) (node (node (lf 86321394720901) (lf 3326251) (lf 8707800042780114944038) (lf 86321394720901)) (node (lf 129204361732267) (lf 14228676692) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300559) (lf 136350985551916) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722712109) (lf 990907373118521426) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944596496389) (lf 3539287) (lf 1062957271447273520) (lf 15944596496389)) (node (lf 3288702993) (lf 6862963493724590800912) (lf 3288702993) (lf 3288702993)) (node (lf 14832803989) (lf 9298239976024551850036) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107210014928) (lf 8707691942095406694412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 3408255) (lf 945863679390810172) (lf 12550627475)) (node (lf 1515577) (lf 6641530511643681980440) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 8043744303011894837332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056315) (lf 7453286327881157722132) (lf 2056315) (lf 2056315)))) (node (node (node (lf 319495) (lf 3211529) (lf 1062939679261163556) (lf 319495)) (node (lf 88255274414894044026257412) (lf 11544059948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 102265050841116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 129749620613168) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3522871) (lf 1044928579018129450) (lf 9731956875)) (node (lf 24741897609229) (lf 1008922875703066708) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 9150666019036560490540) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135039063399416036) (lf 8117234002149041668108) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 99516339658901) (lf 3539297) (lf 1044950569250865200) (lf 99516339658901)) (node (lf 133603213631667) (lf 9150368766067990708240) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868629) (lf 9150666024534118629430) (lf 16711868629) (lf 16711868629)) (node (lf 16577880243) (lf 8117513225325939146764) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569877) (lf 878300893047848976) (lf 1044956066809086012) (lf 51131384569877)) (node (lf 16711622837) (lf 95667712540696) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 9298240000213807661152) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615677) (lf 1062930883168141332) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1006739467) (lf 3195157) (lf 7231889380094826070054) (lf 1006739467)) (node (lf 819750800901554310) (lf 1008913530592428078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712325) (lf 9298140883638609985564) (lf 1712325) (lf 1712325)) (node (lf 1908841) (lf 111057050353724) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3293509) (lf 97860561813552) (lf 44533509398541)) (node (lf 130303739125925) (lf 1135030264486920288) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 136351119769646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110620845065368920025317422) (lf 747674507984289804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838659591) (lf 3309933) (lf 8560172053591711318066) (lf 5838659591)) (node (lf 4094107701) (lf 102264245534736) (lf 4094107701) (lf 4094107701)) (node (lf 51133398278219) (lf 136353267253326) (lf 51133398278219) (lf 51133398278219)) (node (lf 13724918085474065219636) (lf 7231871355800711905300) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 990879889489084556) (lf 774708756306296856) (lf 8707809066472044118084) (lf 990879889489084556)) (node (lf 137451504287898) (lf 8264979098121896673304) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101305041) (lf 945832893937762316) (lf 15101305041) (lf 15101305041)) (node (lf 139105000063196) (lf 8117504222524730900500) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1335431) (lf 1153058960071049438) (lf 8117333094534983532580) (lf 1335431)) (node (lf 1237135) (lf 774708756574732316) (lf 1237135) (lf 1237135)) (node (lf 17248493729) (lf 9150548914451132366872) (lf 17248493729) (lf 17248493729)) (node (lf 1990891) (lf 882795693293994020) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3195173) (lf 936839987327369254) (lf 15944059559947)) (node (lf 860209) (lf 1116999922186387510) (lf 860209) (lf 860209)) (node (lf 1053962173196812426) (lf 7822239236948668891180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 990900776048754758) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3293521) (lf 111055640952880) (lf 10403094675)) (node (lf 131403384971407) (lf 6715317483540607893520) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 136351522422836) (lf 5704933397) (lf 5704933397)) (node (lf 62129454063665) (lf 1044912086343614476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715631349909) (lf 3449251) (lf 1062950674377441336) (lf 101715631349909)) (node (lf 93696104730989123407855654) (lf 9150548910053085855760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 136355548954736) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034793) (lf 882786895388868628) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 2483200005) (lf 2105569) (lf 8117369123332002562084) (lf 2483200005)) (node (lf 1843361) (lf 1080953531236483100) (lf 1843361) (lf 1843361)) (node (lf 1459221260487139394) (lf 7822203199355556839452) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 827429) (lf 4228350000) (lf 827429) (lf 827429))) (node (node (lf 6346382602072256233604) (lf 3506479) (lf 828755793683021866) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 15033720928) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 7896161321232462676012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 1062970465587028060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 46732801187861) (lf 3490139) (lf 990900775847247920) (lf 46732801187861)) (node (lf 1466419) (lf 7895981161854204739600) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 113261912113206) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804368) (lf 990868890009960460) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14698373275) (lf 3539327) (lf 909835981346619452) (lf 14698373275)) (node (lf 8120639543) (lf 8264843990133075312664) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 9150593983432754987092) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 8560090972305744085012) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3440907) (lf 8707745998485074772004) (lf 11208351879)) (node (lf 810742502000967812) (lf 1008900885470511148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165191) (lf 119857237147676) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 909824987639660594) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3506491) (lf 7674728333653995716650) (lf 11745222795)) (node (lf 59926403964941) (lf 981902379597906006) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448465) (lf 7822230230848925761582) (lf 14027448465) (lf 14027448465)) (node (lf 1135037413930598572) (lf 6272631652368769122316) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136348821) (lf 3260771) (lf 1062977062656868400) (lf 117110136348821)) (node (lf 8929061901273753084066) (lf 7822230214356251344912) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040023) (lf 123157785346106) (lf 2040023) (lf 2040023)) (node (lf 1126035163082014898) (lf 6125057704176870785044) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 85837127663781805736280076) (lf 13087408144) (lf 7674737355146901635140) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 6715425574329711493144) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 738667311078342668) (lf 778327) (lf 778327)) (node (lf 8658067517) (lf 7748515297854340235284) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 2885804043) (lf 3326229) (lf 91263492030502) (lf 2885804043)) (node (lf 8486322024707295297670) (lf 837768497676632116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557309087940) (lf 9150666010240467468316) (lf 127557309087940) (lf 127557309087940)) (node (lf 13282196226605860044900) (lf 127550328660028) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114909770817677) (lf 3227975) (lf 936846584397054000) (lf 114909770817677)) (node (lf 129753983303844) (lf 1135043458626453624) (lf 129753983303844) (lf 129753983303844)) (node (lf 133605361361107) (lf 8855401021365870575662) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194287) (lf 8707610877302113878028) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893319) (lf 3375473) (lf 8117459203021131530290) (lf 10268893319)) (node (lf 4094074917) (lf 9150422809263519252496) (lf 4094074917) (lf 4094074917)) (node (lf 104576584825608357357895706) (lf 123159530176596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 8560036929110215540756) (lf 8121147479) (lf 8121147479))) (node (node (lf 778273) (lf 878301993096364056) (lf 8117513257211776352326) (lf 778273)) (node (lf 33539064504349) (lf 113259898847256) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101206689) (lf 738671709124853780) (lf 15101206689) (lf 15101206689)) (node (lf 1056863) (lf 8560235087493820203028) (lf 1056863) (lf 1056863)))))))
set_option maxRecDepth 524288 in
private def p39049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26764cf899ca723176c11485a90be14e3e334868ea67b193499e538d918623ba9c5c42d0082051c99f84448a1b1d742865389836202d40f8538790621b4c3f8450d825a14329c2cc650b52366a9c1c4390d5e18aa9c0c04705f6032277dcf7d1df6074c850537f985201c45d5537d8c36008413e537b8ac2142245bc69900f6182c157896311d622da9bcc04f08994dde091850ea6eb06ec1fc53738ce219b440f434784920d1a9b8c2e905e63b829b7c43b024614329b6c7c507ed4afe41892be884b20d4212536b8876143242dc94910b54da6126866904f14d9e11c8424a6cb033420d86eb105a133c96692578e5222e692b88b8a6c7033418b53618f8a0fe29afc1b303ed4d763578099058d4d6e11a8420a6b34d647868f0305a63d0a786d20f059e3c329accf011e260b74790523185ce48c29abc24500ae09ba9aac32326a71c1c381862a888310b42205351848e01ec158534f8c6611129a6c04b02c53bf614f82871df94d2e840828f22694d2601e8446a68f091c04282b0888f18e422348f7929223da9a2c64d009e099243ec94910f94d0e023825e84cf011c1335341885a075494092b5267f23e443fc8eb10fd4cf602780c88fa3185c30c87d0a47f19cc91f533b827e077299cc83f25754cde41a87f4a66b20fc999c23f084d4cc6375841d066a033418a4981935626b44c0532f906a109a996c6eb0d761c9a995c5db105a133c2f953298476109a3fcc0bb016a1fe402f802ca64f10b431c8442a64b03d45c552af8c6e00d4957532380f64a82990c6370fc61b1298fc8c310e94c76971882f103d4c6e11e92da8f531ea43d7881ea633021415748c3934a230a98bccb30d76367298ac24b071a012c13253138c7e18dc82f531185260a1c807530fa0520a04840530d8c7a47b2985c12d0a210e8620d83a0a61300dc2218073260f215c47853058c8e0322981c03708854c0621b806101ce11a297fc3a5247d0d66016924306b20ec297ec64725f70bd497cc04701914bde047849aa5eb06d40d8849aa5e7133c2648b82a5e326d445c52ef9ec20a047b852ed8bb617cc0ed92eb929a4ba64d6888aa5cf1ca4972d25712214b8e3e087bf0c554b8661b92df8b3e32c296ec23b25b7036c0834263a05e0a0484240c98496098a062c0c50026032213dc24d04f54b66047849ca47f093491f52d790720f4c21452d5850241a2969c4370476041c03080dd08d1042611d8108a5a306ac2bf52cf8dd60ccc39452cd8dd609ac18b44c18bd2039c26052cb811e127a964c7c709fe164a963c6430d461b6a4a9c95512a54b1611d81068413106c13586eb062e08241d152c3808a497c01652c18f7a06b41f452bf8df2207a95ec5e50f9e207a95dc23f08514ae63ae812d06c14ade06d81fb847604020fcc1f9042607ea94dc60b25361b1295ac3750a4e04440a452b38cbe017422b489f913e215e4d38856a5631bfc39e52af84864ab61bf82ef04ad4aae3e2881ea55325cc45052a7832e4a9649789b511054a8e3f086c4a54300c407a80a8a53f210c477529d8c164a6e4b789a512b14a663f085250ef14a5e121803b05e2095a94ac6970d814a4e121837f05aa095a948c69905be1b02947c7e30c054a3605f81e303d20882945c44325131b14943c8f312e726644b952858fc61de2426c84d13261de2941c79503160ec2483c907134a23ba940c63d0082149c223527f8e621cb440f527d8eb61f3c1b1527b8a3e044c0a452798c7e0e0c12b5277845208442f88893136a252a93ac4330e92044c27c487b92fa21ea939c1d5015d49c64438955134149be37e873ca4db1bfc193526b883605c43c083a324d31e94933c8cf136a266a931c7c30b2505b6323826082cf05b400a81668f5b023405f47a78f4e1eb440f46c78872498a361c6690752018c13e46038d8e180c36147418e82067c0b14741a4be08840cc81628e771cec4098740a4cb1a5c36252638d5e026424e525ba4b63c52930c7cd07e9497e08f811d04414976125838d04bd496e17d913689831c2426052158bd21c2426247f983c607a405a8221023a48523fbc7f7101e1fe290ac24d018200b40f181e9242924362f484c09207252448148b1921a22c292cc80d0e5226cc92bc9b512fd23ee4d289069087210c47d5255934a22c2929c8fd1211494634c869721b924a6426892892d7195c22a4847908e25aa463c84d118d23f642388fca49f1b14926c907121b26944b7485190a22432454c9a51151492e46288b3933222ca924c24b04cd491e091852d02d549163d2877290d72544370c98710d506160c2818900591b76370860f0db9490e0c38183005949062f280dd01b200b428085930b221aac24e417d82fe05f4016523f80ce09f291ec235084d26a646c89b5135148ee1c4812106c148e615a8324a46f48d478082f1219548d617282e3059a3c32919cee1206e0b7c80c523185d60b4486c522f836206d424f522d8c621e8c3b9522b842e08740fb5229849a18641ab827ea43f0ddc90f5227957a13bc55d5225901e488e0d983f6a443409c1b990f6a43f0dfc812521da43a1c7438a9126a43b44a438f91daa437486c883871f232d486e38e87152209486640a921780be48560318220a42701242265211808a05aa761c033006200d4761520f85e60ba416e8f00a41b0b7417482ef2031) (ReplayFast.packedGroup 6 0x4f9e47b8880a7ab012c9e0c64704c94ebe4ae894aa6f7217c4a5537188d211fa9b2c23508514d8e4278880a69f190c347498b84222582437c0fb0e4e21bc4c553418dfa130a996c63d27814c8e321938ea6331ee44b55311904e4c3e2d593e4a613146c7cf53039e3e457c16f90c8a5db25ec39352d18dfe0c8a966c8e112ad4afe096875d06c54ad6008801d02d54a8e31b87e88ff301143fc524181ae4902946c045251922de12388b6a53310ec9bd52778bb649da945c42d25154a4e12693d483fb1dfc0fe527984524bb2939c42d261108261998208a4d709349d74f0d85ce3c324dfc33d26c926f6988930e8be320ac2f849bb904a4cb24dcc03924e526de31b9298936b18dc95149b386664b324d6c3c124d524ee2f2893a935700dc9a749a78f824afa226c439089926961779370933f10749b14447885a111a4ccc42d2605264e0209340930f1a7498c498585be4c8a4bec83d0e7925ae2ee92d092ab10bc4b54949807e49e249fc63f252523b602092b4862b107418a42ad848e0ab2158c24705610abe12382ae892310c424845f38bb617ca228c42f08a1115e21784568747106c1d1426f848a09ba18bc41d062d1236218848c873f106c1cf439d88360e7218cc41d06310c4e20e83128557091c15542578486095a1a4c24906910d161248344888710b4221443f885a10fa27bc43309ed114e217845288ab10bc22a4459885e116227ac43309e913ee21984fa8aff17742bf44b18bc212c2439c8ed10e5238647688e091af23b446b48c191da2302457c8ed115d21be476886e84232554108411b92aa046a447c955111d244e4aa891291d7255449f486d92aa21b2443c955110d05ee475817a801f23ac00748e991d623a2453c8eb114d21a6475886890bb23ac42e48cb91d6232a427c949109d251e4a48946923f252448f48679292219a495c949125525ee4c38984917b261c45e495b933e256a429c99f10a523364cf88cc9267267c4994969935a26aa46dc9ad11b525764da895c90bf26d442f4939936a24e2497c9b5125d24464da891091b326d446c48cf936a233a4b3c97d132525164be894491cf25f447349439332250a48dc9991235242e4cc890a91cb266447248639332218a37bc9a70ded24664d38918912f269444b4841934a2102491c9a5124520364dd880c92cb26fc4064963936e20324b0c9bd1019257e4dc880c92bb26cc40646f792f61bda330c9690cc1256e4b2866092b3259c330460b92be182a44dc95d0c1522664ad860a912f2564305489392c6182a440c9610c15084644c821090e7226c1084871912e084242fc893042105ee440817a823721cc08d485390e2046a043c85f010d003e429800e909f213c007484b9096003a424c849001d2116422800e90832104007488b8452176c2f9894d135a222c0d481dd0f76252c4da88d906ea0fa2956c2430c6e4ab229dc04d0a764eaa1f6c41907d90fa620c83e887d710641f5457d8bba15f22a2c5df0a89151e2ef8546891710c4245448f8862123a244c431091113e621984f8a7cb176c2f845ed8bb617b22f7c5db0bdd4eb621a93aca4c717949315213886a484a9bcc43526f14e0e1279382a6ef10ec9bb536787aa4d9a97fc67325fd099e1258266a687092c9a1532b845e4caa9a3c69d268d4bd621c92f4a5ef10e497b530b8eba4c2a965c43925954a062169280a52f18ec94b527d84a249f2960c419258105b6125816ca5b310e496c52b3885e4aca964c5e525914976025925c84cb092c132425f8496097a130c24b04c113162f484c48583093c16042c5849e0b12161c24f05854f8e21c92128b1f17942c753ab886a1132250c4390941126e21c849a893310e424c523b84a248ea25fc5e9097d12f62f484bc898717a426145098876142213ec24d04f909e6126827884ff093413f42c7849e0b1a1aec25106b90d8612883608a2310ec288450b8876142a13bc24d04ed15462f3855086cb09441b2435f84a20d7a1b1c25106c50b2612782c888d310dc234449d8872127224fc439093d143e21d850e8b2f17942cb45938bca164a2c8c5e50b2116562f28594a45f10e491746018bc618029c0c43727554df63259380a6bb093c9ae46298c524df29a2c24b26894f8611a932ea573094495c46c3849a1b0a9efc52720514f7623b8108a7b704441a3931f02914f66083805f04f54f5e0cb894f110b267c44253d584ee09f43368324a7a71f8481953d1824605aa44ac89504214f3e0208444a79b05249e5d33f088924d64aa893491a3267c46853c98dfe1ce29e3c2b307e54f160d981f0a78709dc13c80110c1a09929e0c777277f11149dec8f713294eee088938aa773074c77f53b78a6e059a9dac239084d4ece0f881b50b994ec643e8994a75f017c9d3827aa75b192422653ab80ce19cc23453a984a21f143df8364a74f038c06f802ca74b4bac9c84445885a11129d1c0190c2603229d0c61b004209ea7bdcfa9224a074c78e450d887614327bbcf771ef6149c8544f778a3e146c7bb539f849619a4982801104f94e6e28f91f2a3eb149c28f91f4927706f406b822083fb20ac2ef939b09de24e449d89b5135a252c49885f103fa15129cec22912ae0774448c8ed11214e6e0d687bd09de15f29ccc7c507e917d62ed85f4a72f1bec37c862aa72b06041d65393929e)) (q (ReplayFast.packedGroup 6 0xa7c14c9024aa6754cca938827045a08ec06d952b04d20a941e5953b2a7208ec06d952b063a50aca9b553b845a547c46a89530bea131c96e5539aa7234e42038c4eaa6b253c4a8899d12f654d43d25539989e209c2d593e512962364a218d38aa6f08eca3380db256e54ac1e583b72a4e209c11682692a6e0044023827d25ba19a426385f5129e2344a8f8d47045a209c2fa895112f6253c4ce867d0f4a201439087290fc60a4c82a5537a56e0234a9980c6aa6b201439055338476036c95b808d2a5602dc9ad80bb084e0f2ca4d81af0366078c163860f0c3e4beca97c3650729526e3148815101e4864110827d2936545aa93d52f2a4d54c62fa951f11ae255aa97c23b1042109aa93c23b01b654ac13495272a5b0f2c210552b864e54a64098426aa4f036c11d842710260c9ca94923f2a0220e4a33947f1b46549c6bc84c91b4154a611d8427107251fca945527845a17d44a788d12a4d54a6263822d0bea253c4688da32a4f547c6a5552584fa004406352c3811a093c9615523811a031a6aac9ad1aa954862d285a31b81502611481ab0b3e50249f2551f878205c43c083a2aa3b547417882eb2069547678f82e51ddd4c5e98b8d98a937093c15e949b07ed546e33e89aca7ff19f49ff5519831615425e2c59d1789545e30b82c6824f04ac0938220a0df0bac8375515981a16ac5dd55138d763022a88cc2d18622f445fd86bb06721014894550f996e367c6b18c0b1b461aec3dd8405045a507aa86cbc31862103c5e8550b8d7632daa38ccd304761f4c20794671baa1aeca3855098022006c063550783660882a48c0e50dfa5242a82c1b307f1540e2648d76aa031c2407384c2a9ff4ef43b954fda04e3c4c16b90c0a99b05e4a6654fb8716517aa7cc08d29ef1a9416254238f7a508a9afd35f171d53d60d9936ca6bf366c2678d9e846f172411b935ea9e70cdc0518ee0a98353040ef5473899e20b42d49472a9e3033c11384cb289e21ae43580fa90df20b4117886ea6f7176c0b9937b0be9534638494d0a9df11c426254ed8f721fa2a75c3350e4d53a644388d4a9cf53040ee54e59b36538e2d58c64a4fb0d8c93e875d0b255386090835ca9bf169c97654dd91ae2592a6dc5110a7953663529128a83f209ca0f54d7864e09c41ed54d5a74e0c9aa69c43b08721642a68c0e7064d533e0d981f4a99b1e141d054cb89824d749fc54c9803a058a48ac8731229531e0bc8785131553160dc8220a987165410e890ca983223c46f489183521eec44881dea97f22144385427a84e0772a5ec1a302cd4bb635d833b099e209c99593ef12a22004976536380ae19649b154bb808a1eb2a5bc045017d222e2d5888a8aff0faca5b857ea973106446c885f07d205bc19f83b0a96f23ac46f54b5843a16529fcc0e727f152ce05494b190d223e2a57c84711e152b60a88572a87f08dca1f54ab907e1802a54c0492759529e22d84bca7db4fb49f254a5843a041aa51c6d30e79528622f84bea93f4ba40ef549d8bca06d4110549b824a00b2a4cc1bf07ed50a616282c10d5e50a2a4bd4870db95256065885ea9130ae4a4454939266253aa48c45f098521be37480cf10dd523e8a982ef205d506e419941aa897012c1325447a8960acc2138213042e511aa46c217084d522e497894b0be952261aa802ca90f20f499454858262065aa20c1a92881520e37589b311721c9aa40c1af036200b2a20c407288151fe11d932ea8fb06d40fb547b83664d82a3cc1af02a207d2a3bc6c528eb21a44bc5473a8924caaa38c6dd225151be3c6881ea8db1bd4258546b8f920fdc3abc757103d51a611a9467907a109aa32c6f50629518e9f086dca8c308d49af545f80964922a2ec813064d516e01e80aca8b31ab416447cd8f9a0fe2a2bc0cd0dd621baa2ac2b3285608749b05453844e513c379c4070de5514617c80c4a89f16ac41385f2a89b20d49da544b8566203c40983f9043a50aaa24c95112f6252c978833d0dd64b3c147899ea88f50aca22c81907f1510e0d494418f760faaa1fc83b0c0150f635282c29e0f0b8c7834155907a1cfa0a6c155029a00b29f7c82d27de4caaa1dc321064e1c0c1635401914e23e2101c5ab04051b863e78596840708a4267833b01464caca00895104061b8407d54398da218aaa1bc0b9016600b2a1ac5970b2a13f42eb54338f0a05e42a346f38f7606a420c85ab104e08a42ed894b129a2364974896907d60fa40ee81df0fd24a8c03d86990e960444360896f24aa230c44b82af068e1e0c379895ca863230c44b83470f061b9c4ae54078dd2501aa17cee91e0e0b3478c542d808a0302a15c2b3064950a60df8594a84f4ba444a48918fd222444d8542581ba041aa11c1ad0afd50860c083b2a83f4fbc2f9541d8cd209eaa0dc2370b921802a0cc64b04c1505e0da8594a82b1ba42585413835616943dc857ea8231ba414c8728a81718ec178929725521b12a00c22928151ff63dd89bb0dd60a9c4bf92f111b2500418a472b837e1f3c2ca47258e561ff4392540f845217caa06c0db0649502e9959409a5d6077aa03c0cf096150160d481dea807023c063540184060faa9ffc6e90e514ff64a98988a7f71bfc19253f98e120c929fbc6f5062d4fd649488f4a7e71ee42be53f18dd21c829f7c7e927db25a44a653eb851e40d29f4c4c70be5) (q (ReplayFast.packedGroup 6 0x1f543ee95b992ba266c3d255b78046030a446c1df0f4a267444655b582321d4c27c5569aad22582ad9c00b069156c64b3897491270d24465889291c7230c47155af8a6e52f2ad6d3bf0ef156ae47b9280ab5317542b185d2ab4f210443a55a58d321b02ad1c01b0185568600a80230181567e22292870d8156762cb85d2a50b147c3a49284ab3715dc247493790e624dc5e65253a4a61232accc61f05914c1e9838444ab2f0c1c17e86a5059156564818880ab27213448055918c2e1b7aac7c011019156364688870ab17185c36b55898bee13aaac3c119108149c69388196a9d70cd4a7588b9133d561635192d8ab0716042845581802205a29ddc527277555fe008801d02d155f61af835d0c32007413f557b811a0b22abcc2ff018555de30b865125b2128c22a557580f602a2ab9c8f7088555c63578099059155be34c8896aadb1a74246556b92522402ab4c5e101aa0842ab3c8fd1089559635192caaac718ec12b92a924c9558600d80c0aabf227445288a111f6219c4b9848d01521334360555d89661b1a228c65708a1556e2c092caaab3021434e848eaaaf01f4950555580fa02b2aa9c657112d554646a8887032d553e29a93acaa9b228c4b38774aa97208c4d65549825a1d741b255478d461b5aaa2c9730d7d550e0a393b10eed550632582fb04cd4a2e31c928aaa7f0f7c34c9350a42307bc908553d811a0b02a9dc6572a73016422b552b8a924dbaa92c753023213daa8dc12302d1544e3a58776a9d71baca7544e389c64d02a88c4190f762572a86c24f049a0c8a3abc75b0ead538e3dd87e8a47300b49d39238a8db0354a3654d99022206c39c54ab8efe05cc2a3549b84721082a38c77f02e620ac116819711062214443892f129e26842a385f50f4a113c263867708fd510e0df87cf0b254fc606b80d900594fa60d487bb07d1376611f94aa9adb1e4c1da4d6b904e16742f94d678f0a05e41d14d55864e34ee409923c9953103c15394429943103c2038ca884bb08ec06d825d2a520c925fbc5ab03bd2f360b9877f0a89097611d950f256e51fc06d82a52a5609a4a43825d179a02eca239335084e108441083d507962fdc6ea8dd718f235ac6138ca11aa12fde6cd8bf718c2357c6a28c071943101ca21951f18a7234446e4bf79aaa30aa5e6cbcd04ba521ca3f9335262d2f36a43825d179a4cd46cc4bcda8fe4adc12e8bcd0176511c99a823b084e208421083d501b654ac1e582f505f2543c13492dd17a22fdc6298407185635546ec4bf7898e2fdc69d8d6d2a3e19f426f88d31ace25ec9f84c5398a62efca8d8c7a97a3415c1499128979b08ec5e683d508412f3699a93e92a660f2c12e823b01b64adc046952b2a1e2f346698339084e51c4a6c8c7b17a235b25e6d2b70476543c04680db2a56521c5e693e9104a54cc1e58427102a19f4a4d82c729c60974134947f0dba3282a71c0db04761b0ca839524994319f48af8339135a3282a4dc60f0d4a54f29f4c23b08422f3412e823b2a1e036ca95826928fe0f2c99a84271bb220846aac67d1aa92f3612e947f179a4cd46154bcd847654b411d950f290e036c95b808d2a5651fc5e693e9058e1a94a8853e984ba08ec06d92b7011a54ac99a8427177e2f4605b81b329352f3612e823b2a1e036c95b808d2a56070ca92933518522f3433e8339081e449a12ec23b2a660f54a8794e328fe09745e893e9181a1aec5e553e9aa7208a40e1953307aa08eca8794e3256e0a9404e947f288e54549f48c0ca9830cfc1ca53e9a9822fd25e8d539045254cc1ea823b2a1e538ca4382a5256e0274a3f8c2f0b562f44a2394c117f12f46a9983d50476543ca4394e328fe30bca898bce84bb54e411481c32a660f2c1ea823b2a1e538ca4380db256e0234a95831d013a51fc12e8c2d185e20ac2d5889117f250aca928bcf081e4fa402386dd2a7654dc14a905684bb54e411481c30476036c95b952b2a660f2c1ea950f29c6521c04e947f105a109c40a825d05ea511ca8a8bd10cfa54349c786c30cd21844110827d034e007496e8365098e0e540989278aa1b0bd417c953697a330c44488bfa84bb54e40e1823b01b64adc046952b2a660f2c1ea950f29c6521ca3f95250dba070c12e867d2a1a2f4419c9128aa4b19a4a92425d83860234a9b80c704ba4beaa88c08d058e5444307867d2a7b4bec9c79536aa7354cc1e583d50476543ca71948701b64adca95947f084e303411d9539177553661ee840529b20b1aa9cc08d01b602dc05d86dd293606d40d981e7058e544430792fb271e54e4a898bcaaa7354dc33e8bcf17f2308c202859d23b154de8af829320e154ce11d8420aa4f0a5c81a550f87ae542e41c8428a9c754cca9392b7054a0274a8580bb288e3194a71822d1ac653060d48407298122462038890aa1754dca87950b290e54cca93822d0bd608ec06d92b72a5651fc21083cb29ca0234a9c8c7f067254ee06386dd0022011c81b827d053219a48af5539904e023404e840f27d20044023827d0dba415c334829923b54fa611d842701b6526c0d381df25d225349f492dcaa6f54cc65b550fa90e54cca93818f0476036c95b808d2a5651fc05b935b084e0f2ca4d81b503664b74263950f0b3a3652a85d4872a66549ca858d9ea9835304a215533847654cc2105049aa6e41241499116aa6f) (ReplayFast.packedGroup 6 0x3bc86b96af0e370a1c85140efa4ba3f5494088f910d2010407793431e8203ccaba40ef9d0239fc1b3838701de45ba1f3c33d169103be088874b0d32091c38d871d0a4e010421687e10faa4a0447788f9118650c444b887f2cd20d244a588890f0623b40a383e70be625840b881df042203bc5a14ca199425b42b56c7812b711c8639087a52d5326744c14ca1853e5b4c65082cf2d524084b5796d6ad530b3c173860f0c8e3d7487996a92989328640c88130fe20a7cb6996ad2da63284b6bc287202d5b564a8897b0e41328640c88132d5e109c10983f919415ab640c88130fe2191cb568287217956aead588c8ad5b204cb5656d3a3b6191c82b56d19026108ab67c31d0e155b3606d8233020d5b2e04680c2ad93569c0a456c78ee21dbc66d56c58426087408056c3846607c2b60c4b525b15afe02085270e964cb2b56d6ad19415af63a5811106915ab6308860f10325abcb5683f9074a0e1c0948360ad775aec17482e71de15aee77282eb20ad5abe307860d2d5d5ae61c383f6ad6f08cc08056b5822259a2b54c81910264d0c1c396a8ad67084c21356b1a47a30e2b57c31d04f6006c16256ad90320fd41fb831d2d5702541624ca1884e48f4650833d04762c6459b840716915aa621396a784260fda650cc3919423362b52c6110c1a0e94ae7801d06c91fe612687f8a4830874920565588665952b17c51f2c5d48e6a869238a6f708b49bd54d781c6535aa2bc33528ad22de16f88b686b318941ac56618a325982b29c6372ca54a161c09284aba718dcae955e38062578aa75c6eb29d521be266886e97ef08a45fb47fd880a1ff2445c40111155a5e1989696ad4718e421f4a0d84522832435c22f10d558663209618a79f18cc9e755fb848657eaaf8c0392be15a8601e8444ad3f18e4932553f85ba54faa90c59f2a41080e2078202a787092c9e145f18bb617c24ddc32f137526ce20e89b2ad3b20ac4d656998c825a62b4dc83d08512f1637e8bc4a7d3101c9f4552b8a5a54aaa27c229289d4d262169348935710b44d54987848e261a4a4c243129108261df8781041153e617c94f889c70374271549189ba52429b3c83526cd5a660218442ad2f0cac4e8500f9ebe149c80756958c662662b35c51f2cd55a4e34c82aead23160424f568fa8760b020b5d25f02d55a363318665103d0e863c083a0ad170accb0156898b7a50fab43c08d01120c92b42c023002a03fc0f680c0ad0706d42c95681903620643af939680c30184110552785360a84a93567f84660364110567d8a42149c800567b86e60e0c7df56798eae0d8a2f4c5e901ba0882b3bc24d086e19cc9714a0d8b3e4f92505ca0b141a18aab3ac5b52ce7250c49356719a0a03345d5566f8e0218aa435c335019a133c435932aacdb025c2c4849eac33010cb0c54c5811a0b1a960c1a907fe20ac114859f27ca252c4a688d925d24b041ba81dc8bcb1794a6255ff907257fab35c03f070658bab34c74b068d522e415822d29162f32b33c59d181931ae17c80c286e304441b8938a98d331a463555f9877a0d1aacdc92f1335502641594088aef15dcafc959aacc30e04b305665824205aab31c51f0eed59860eb87e52c5d597e020844511de230c08883472a3e4e2ab2ec8f312e61af2b2dc61f0c221b7ab2cc08d0589595e29b85ceaadf091c317956eacab04643a98892aca71f843b954afa95e110ab28c02302c5593e0908162a6f319349bc564d82320d22b25c4a52c6156f61ff95bca9631114a5880acac93070cb23c7d30ba159163c0895cac871a9416356418a6a173a48ac915096158fe03880a6ac7b04841b1563b809a4eb2b1cc8fb2c6f23bc22156358d4a1b62b19d3fd0e4d572632095c8ac63017432f8454ac5f1d24610927aac5b08b4b15c82b27ca58a69c987a4ac4f016c4205625926621c2b11c173045a209c9eb93e4ac43213447a55918c1a5642b0fcd1b1886167c68c561d8c7a4e2ab0dc2cb0159586622294012b91585e1e88428a763026435784a08a87150c2a084af095a262a069c4c91811034606880d3108130ae4ce87a4984b051c610d3b10ef12ef65de8c2b184216ac6124c2b8b3e1694615546581aa5192b0ad30b0a79584eb0785f29a871e046a15611905a133c995960fa7fa1ca2b06c8631091582e325944a902b205410c8426ac1304849a656078246142aae0c74b0222111447788f911ea230c43f95c0a61710ec98556058c96517a638c6a3093131a6638859d18d1580e3e781bf07f1567e34b86392b3d58063a887bb069157fe11c83d908512f1626e84c2977b2ef45e28bbea55720c4955531fa63e0d22afec6692b9d566e03e959aabf70bc44a455f98c1213e2aafc07d0d2e557aafbc14910f62192495c92b119157d640d8736abe70dfc1768256abe30e040e9927aabdf1f0c2c755ed8d4a1b6aaf5c6a3093957a616295e78c2e09eaaf2c6af093d578e07a80aeabc301f405455df8b9a06d42eb55dd8b9a175caedc1b50b2d57660798fa4abaf53741d1448d80fa1a5c24655d58cae016422a55d387024a140e9899510fa49eaae8c69905be4d42ae7c3a504f957363e287f0ab970e941b0492d925a21fc0a355198f2a5462ae4c04304ad493e03e8697249e1232ae3c2b903760fcaae2c023018d570e2c09376ab83259cadfc34911da56f62038778ab77)))) (q (q (ReplayFast.packedGroup 6 0x8040ed80f3166e5b9c4e957a79032204c2cc87f2af4b0f9c648579188e21542643d791190d59561249654a67706a41ff933aaf4716ac0ee57a1808a058abcfc69f0db15e760d9834b07ed5e6e354965883bb08949f2894f129a221497481dd032d198e331868eaf3316b4a73d3e9080e06a4a73575dae3a5d72bcbc69f0db559be382966eaebb0f9c38696f8aea70d441fb574d83165d34a8c574f8032009c063568389fe5a0aba6c75d07695bf60228164adf7094421d875d0c5527e64fb89f90c555bbe0f380c68f071e140bc8819103624cc4688782add308b4bbf975f129d4f5e116813b27ae4e42b73c35707ed1e0e2a294cd09da0cfc3af43e790264ca41f38813047210a41ea86ff2bfe1e0c2b496fa8f07335c3c1876f19311e0e66b876f2ea50f9e99a83e70ace0f9c37f87832dcd0f9e37f870701de0f9c347881319431ecc21149d393a6274431547838dfe5bbc384822d2dfa335cbbf894f133a20ac1e485550f060cf46508b3f0e071dfc3d243e787ce1c0cb8d43e78dfe5bbcb7396fb07ce157c3c187090dfe5bf419e8b3f02e620b4116881310365d743da9753076e5ba21f3c6ff2dde5bec66b87830ed20f9a381c6ff0e065c3607786daadfb5d3c19e974caddf5bbc5e756e7adfa334266bd6e719ad5beeb7d8cc4a1d743acb865795836a143abc9c33706562d5abc8c33116795deebbd8b38af1f0244162578d9b461dbc690578b8b2e086c2a850eb85ca43aabbac22d02e25dd2bc4c7711a3d43ae87582cd20d15e1e2b38cf0af0b15549c053eda7da538ababc5290b2d03be07794872ead4b4e0d49700a46b11fc2aa92d2a02b0a7c143829320293bc691a8ef0af07170ca0b578199e6132c677576982725da2bbfc82b0be95df6a3480c4aef7132c6555779804600740745777996615646575775a7ae17babb9c18b07695dae13589acaeaf03bc37f97572ed55d9ebb38b38aee31654bb7c5972edb14a42eb576b967203bc37f9766aed310340f0576786623212bb1c33706562d2ababc33706562d42645cb430662322a5e3cb0306622f1a647cb3306623202619cb470662323a58ccb19066230ca648cb4906623242077c0ef2e7f204c9da40efaec65cfc5e780ef2eae09741958bdaaeaf0cdc58940ef90264ca4077570989ce3762077d73f2ec62f8c5e780ef2e121c2499a8c0f16262f3c61384cb0dba4f84bab8bc0addf0ce4b77576582f21512bb1c81326520ce4b9f8813276a5bbab9fd3352e7d5d8619b8bb09a5734acbb08c4a9a5704e409d8d2aaec304f4636575f933a0a7c615575d9026206cbadc3d70f695d6640983cb08455cfeb8e96f92e7e5c74ba88cb4aeaf102405180c509d63cf26bac4cb1ae95cfe384973ea73b4e742f95755899e5d32ba9c33d16655cfeb8e80ef0d661b8c19c833d16862cec14f973eaea30cdc5c6574f997a2d1261ccc39066e2caaba6c4c916755d1619c96e69edf0a7cba28f6eae9719f4b9f5749866e2ebaba3d47f0db95d161ba838320815d0e20d878529ba359aba0c2330bd15cfe26496d5845a5b52b9ec34b26d95cee149905cae670a7cb99573984360ed2b9bc17107415016114840328095cd62ca858f03724daab99c29320cd54c6415822d2a615cc641685f4acf705c40cb4f6facf63dba390c8290e415cbe2dd8594ae5b23441d1572b80861112b94d25f03195c9e3c083c10f495b5641696d50be95c9622d870aa97f52fc0cb57238cbe1162b90c1bf036e143ab8fc18b076549a69348d66ae3b204c994571b9032204c3f840ef852603ba0eec20103b907862d5944f25d60782b8ccc99066e2d92b87d23d0189336619c8cd8adf32d54b7c8b4506623232445c827111534ce9c09301064134966928b65099634ca84cc29f050e4262778d70f1de15c5e04780c296ab0ce45aa5715a0d20bac77457139b021aec6c2571180ce09eab7ac0632de93bc681082d11de15bb606f96ec972f0cdc5cb570f85d60b4c76f570da0d20b4c80e570b82e605c46a74b55866e0cac5aa570996260cb45ed5703876a0f6a7fcd7031ff15c1e1a083a0ae0b59f47f157038e3e1c748014ff99ff61c5c7fc529da53a1afab80c78102e2262ab7fc82b045a17d2b7ec33d16855bee19e8b3cadf30ccc19e8b3092bb1ee44ae56f7a50e111ab7ac3a904f95bce273931aade303444c656ef867a2c0ab76c08d06415bae9eb85f4add317d409e93d6adcf0cf45a352a7a54e151ab72c56b19a15b8e0908360adc3497c0b156df8b960312b6ec21f02015b6e11d8428adb31c2427553af8f7a4ebab69c13928e1463627583412319171e2e384eaad5f3254664876b198d3a0601180be99430cf433e8b4681df204c14f8ca101de108a73fc4b50d8d336619e8b1881df206440987f119b203ba615c7810f4902be4a78781185502ae057800301553366174881319b2109c11c823b1cfd336617488130fc63a02077c0ef20aa3364b5d8813084e48f411d80c4a8634f9c9404e81a6520f9a66cccd9196932f62658cbc99b31c7423e904e81df206440987f10c8e1934307925d01de0bac17482d31e8246ec7ea90d7268653141b3838707ba45bc3a581112b560d22077c813084e08ec07787e307ce3362077c813084e08ec11c80ef1cff2f3c3c1c071168903be323864d2376204c213823b04464cd431686e307ce) (q (ReplayFast.packedGroup 6 0x198ac17d23305b248da96ac299206d42de96a90b69f933f2485e828120e13f2614c8fc8b05b1484222556d810a55b2c15c2ed05aa3bcac14c18b0ae5609e11d8424b04b1924bcb5823a0da0a3c809559f9b0235fc2648d6ea02f00dcacf4fc9a02e0a3c8384fc59f8a146c7e45821822614749c55401ab925004b4c581f872e0e941ca489f806a01cc44f8256b03b007413e581b8c7218cc83846358c6a18ec32091fcb03319b413d58178a4e3eb2c0ac0372659604e29697a8a343149c28f91a0b0231d2c3bc580f808a14c4bd453ebb01e4fac803580f85320a04845580d91de23ec247580b8a3e149c89855c5802a5712c04c7490ef1601ec039055051e4032c03c2810532428a82dd05b0a3e3da2c02d15305b24312c01c70125965e4a833c5c50c014046833828f05324042833d067050242d2c00c31d2d055ffe00e850eaffb0104293932ca107016402b9082ae471d74b9157f98d320b7c03d9477015142c602c805721615c56b8a82e51eaa0b8cb8a520da05e0bc478c50cbaff2483486582d5206d5fee86082df2251483e16d920f21955fe6860912905b2409abfbc82d2c1d5fd62cf8d7cafe7005c01280c6afe33ff428d8fe0afdf206440d875e873f1e041cf5309a6123e9abf6d3fd0e495aa61d188d3062558ceb1985eea9cb5aa43914103842a087c08152cda89e4b34a204dc3a9ca4e146e1576383725d8abf5c5f32a07540c6cf57e989fe175ab92c66b2e495f9e29a9378afcb1a9c25a8498903b207435482c92f62024411057e3849e092c17e57e1842610a2a5cd4b912955f7e0af81f8a61f208c98757dd8efe262abedc3c7166d26a64d49440afb3116c2a857d7819e033467d48d3917a234abeac08d05fd5f4e10a8426afa31acc44857cf8d3e1b5abbfc22f2efd5f3640c881305f61fc2be5c6d50c555f26369971a990720ac64157c7ab425e82b91c12d0a1d4b4e1a592d307ed017602e9722af8b1dac3b78b98af87084c300446788ce01a2be0c2ff084e02341099760af7f005c01280c0af7b117c034556180225582b26c74b2c995eee0ec8b2eaf7307dc29b81f0af6f053c0f8578b9032206cbc5431981aa0c62bdac34129cd5ece1fc8362a7db16ac9f657b1812a5d62bd7c71d24155eb6a728da2af57413c1b99168af53048c0b24ce78832339a1cec1710739077609c81dcaf4f19ac23451d3a3aa1c5c8e95763aec6165abc9c0dd097d5d8e2ca85010bad5d8640c83f72eb15d7696683ecaeb31aa41645751846602ec08056dd842a5b728b0cfc306ea4582598c21516615d26181974587ee0b220f0c22903c15cfe2d28d90a99b206440e881329995c66353849caddf174c29e56e58116022411056d1a7c2031258cc813276a2c62b58c08b2ddd5a0e35482c4ac53025411054cda6e609faa52c17916994ebe1b183b4a723084ca5252d384360ec258cd71d163149c600982c49a0f008c0b24ced8a525a02645c13b0b5a209c0ee4b1984020cac6458b19160a0cdc10049a99352538a58ccc8b04025e4c99a8b1899cf176c9d78a0c963308041958b18990f167468c4b4d8b3e06ac93b4b1999162c64a3f8201066e2d4258cc81326522c641db96d09633321c645820110262c645a6946924e12d3691e8c409633533410080ef0dc60894b7c86fd27225ea458c8b531a0e33ec6738ced10461eec2f080cf08364b4a58cc82b044a0cdc5ac8b1916995336bac820127235d8c3b5833716b149c619b8b1aa4631dfc0b99223a4e21e9266cc6bb1a41331691893589947140ca8c4c8f86a2488a646c5c12d05322e409932904021bfcba88c8786720802641d77f0efe58a261cc5990a79221e1d088d512a6221c2f88525032d2f1e19c9718972f336461c4b3fae8a5d22526c3392ec10f9e19c8b96840308042b883e7290e29324e9c26b1acd0f9e10083e713a615ac64549d387ce2f1c1008c8d13a6159c64349d39026108c10083e7190605c411683b707ae323c09e81971106233c49783b7149a274c313862504020f9c077855f167e1e14a6697a70a89323652682011026206c1e9868d0f6929361008571149a159c1004bcf85264042526d75d179e33149c883e72eba323410088132db60edc1eb83d31932328c13596e502e204f4116819711062214467894f07461fec526539187ce5be2933d2671855320e641833116693226b0185ce84035cfc1004a4da7225ac2525c6190c3e1c2a4e9c0ef0df21bec4e983e7149a292a59fcb3f06623222100d3350401292e37d86f907ce03bc4e98a4b272d5e9e276833f2d015e962df92c891c7238c20a57a39032204c3f9549986a25262b55d2f9021132461d883af030e09ea619c3f516775aac1fb4201ae3a080259bc82702725e8a598c21f020d2c662d5975f129e4f92100c3e718660f9c64588130846204c91e83e72f4a080458c822d076e20ac2ed83e701de5be464786fd07965ea46488b31166a2cdc59d97af083a05c40d480d510e132461f3822d10565eb464897a72f555ea640996b32f515ebebaf8b34af5b20ac11685ab2f574f944a783312ebe320a526c3311499292e1988a4aaf531be440c83f707f209441a882c5004e4e5abd2c3e7178d08061f38b1910561dacbd28367076e0f9cb7c83db0df61be409c822d01de2064a3382132f4e07749f283ff129e253444292e9032e) (ReplayFast.packedGroup 6 0x81e2289281087e146c735411b853201b2043c5e10bba62aa036ceab0c86191cc6098a111e2246447788fb0c1e18b42f085db006e62f471598ad09a6134407a80f900da377c713955b1c4501b6036803711f2229c956859910fe201c10381ff0ffe021c1c18949052e1aec038877b111a6312043c5df11de210c2f08453048603ac47d98ad0c5a00dcc5e88f512ce23e4453842d0c22081c106820f10a60a5c14082ad0c0e1d2cc648e01010e210408d895905963814922808f011a38da156c8dd0bbe210c2f08453114e4ab412188c3085a18b440488071006081c10682ad06e6572416c86b707d6225cc61866111ae0e8a156c8bb041e202418b88dd0bbe210c2f08453114e4ab412188fb315a18b4c5e9255085a200c103820d07d2256c4ac811b001e021c34c82ac92b3202440389a112b2380a4adc2431012201c103820d041e0b6435b8087112e210408d895890a703ac4ce85df10861784229824311f662b43168037317a229c21686111012201c103820d052e0a044ad8e0305961adc44b874b10a6003c03a8e01248a38166fb95c31be538067078e071c0a4bfc700524583de52da735cdf7248e3772701c2430c5a62f421686112b92380c1b398c7112e1ad492285131cd637dc923d52b1be139ae02281ef297a491c7355245900e1ffc92258c78c12631ac64c24311f2229c477842d0d320b6444b95c9318f1d9494558c58a4e0e0c0a258c38e960dcc1a258c18c5a2662c5dc5213165628647788430c2218b42f085df006e62f4c5085210a4e3adc70b952b314a3a7ac50c8f5128a18b471598b3317603e47284e2b9c56628407c8e569d5718b47558ebd0a4262ec07c8e549d5718b401b98bd1d72184471d98c11c32149c29498c29c7717842ee85db0b023aac4cc88ef11e223ec48c98ad0916134c2688ec100fa0214075870d1bf638ec17c80c50b861b72c61c5dd0bbe176c6db85591b7563062989376ab8714c4ae158b38bba176cc594e03ad3223e445389491c0562f628d98c09c5762f4760864b1c55630622293f509e962fe75f8dfd1d5a556c75d44f58bba177c3a484f4b17b190c3238e2cb17717842ed84d3310210fac5cd2851ce505fe3a486150c2617742ef84fb09ea042c08985131c1a01140f7802d018205940bf81a10bd162de07b8e44ace717742ef87490a2e62dcb3984f4b16f17742ed87e10a2e16bac5ac71d1c8962c62ee85df0a361d24c588446b1671f842d758b1a7ea13d2c57c089011e2432c56c5e10bba1a5c24444518bc2177c22858ab80fa122ac54c8fb1281629e421953ab14b016422958a38a7258eac50c5e10bb65a64c4084d2b10f17842ed9886b13f1d4c1a3589d906a108ac4dc2f729ed626634b848ea927013c32692488a8f5cc4a498546b12f20b42f958958fc618dc35f546d81aa51b2691c4cf099a348a615d571121922be1358c2b054622bc4d154398d9650e2c44c6a50dbd579604c95e4ab6f20ec37e8601042e130a90bc0152b6d09fe90b827e95bb1bfc936988906452b6e3ab835e950f2a1c56e8aff0ede2a42543d78915b61dac543589381c609f2c48c01b01be09f493657898ed25e223aac7590eaa207ac47c78d103e1d642a8506b8a42146c835588d9b0a34543b58d82b11757ac36380df0649622606f82c6b10f5a64c4084d0b10b19a413e5883844a089c5855881923623cac3fc15102ba4e9ac3ec0710ad2306ac3dc14f02b64e9a9fbc0d527ed61e637a826b133d4a9609d8197254a15123c3c7890f0e18aabe5c6cd2f9561de41c83d726c961d641c96da8d171a14345575b906a5d6ac39c04b04bd61b6416986c8d171a2c971587188b65402c37c67d1052033496788b9136561b611784cf0be9141e2838596b0d71494940980b0b6961a631e88ed0e963082337c66f103d613641f923ca8db1bd4a36984d062d619e30f923ab07f60fc89985271f51619630686170db1618e3558498b0c30f549b2585f8b961fdac2ec819101e1ce2c2dc6830d124b8ac2cc2390849615eabd82feb0ab02741815853a43a4482c28c819101e1cf2343c6870d024b8ac27c5990be1613648988be829720dc39f4145829600140a2584b8c86185c35087a90d1d584e41682292c2559ae0ea81d91f3942d632486d69b9f10dcc254c799b9e375c2d28c78853b149cb0c4285850a0a7485a55d38c7e59aa942c637250948ce01c95d28ffb0cbc3fe41fd8b3607f2778cef124654dd615c9374ad9f1aa4b67581b8c82606ac07c1ef301d419e4199066ac130e2cb04572f8f865cbab9bc3c12e6d5d363ca974ca9331f3ca4c4c8d8f8e3232647c7c9191d5e0e3e19782ae3f1e54b8f57118ce65c42b60c6a72d81150e2f08542a8230cf4a0849158bc22452449c2491125520e20e9482afef5fdcb98584b8cd618aac17c6bd246f4a1c21f5233a46660bc91b82d71e4161266558cb3099232d2c23d02f2c3244bac22c6430db5610e2d7980b928623ca9dfcc5104d630fa802c51f1e953b7676e82db20093db628d85271ed91dee31e80410a4e4efc3bd5309b0164c22c20c64b019160fe29285211f3d60f648c89710c0560ee43489790c051c863c0867d0e41608ec118299050242eab19c66d04f14fae4169632a02b40549f558398a5e4de2c1bd5190ae560d629593aaad9f19b4b675833a22e0a3c83e58318c8e))) (q (ReplayFast.packedGroup 6 0x5fc2ad82410b02214c293851b1c2a3ae44908df70872176c55f888d098e272422d81029393176c992492183de01142eb891da8fe0302429c5db1afd09062ac824084db004c68342418aa60904036817f0b02214c154855b087209b2154c53b08f63ae428f8e1884db116c2af817f00da17842ee85df098e3a4c7478e870e9201642298901125213ec08c8e5d04a222342a8821f0cc6130a081c1030aa10906429855b02fe01b426385610abe154c28985890b0e160421c87ff0bbe176c22d95192a022f1410f85510f1a1e449c1862b002e09041288af11392284453a8a9b089a0fec3b68763135a38d47438aab04da4acc154959490a716042ac855510a52236332878d0c55214e2af85e10bb6369c0bf87ff098e36fc2b0845b182a5464a808d4d2ed633f22adc8030926154e2f085db1ae6154c2dd855b1ade35e43b48d76900715642d9c5dd0bb63642268c8310fe10ab62a485290b025a4430f850882ff13440bf82ad1cd51346236817f055a1c542f085db09a2214c74344d182fe1c54703880300da17842ee85db111a134448b891d108625142288e9f1d321f849f185b31be2076473a488d82fe1c542f085db0a2614ac446891709a1200e0bf82ad0c6201b47018e870a6a200c9bc89211c41380e0bf87150bc2176c429c45111fe246c2684803a4264de4429448b8092023c06042ad8c6241ac15643e98bba177c2ed88031b6d0c5e2f085dd07d105fe0bf848b062d25c6b3784bd0986023c072802c911b210c491845109ea3a72404c6a10d46163a245c48b0a264de4a5488530916144c23693790bc2176c14c8e2101ea1144269891b11fd122e03685df0bb6122c9d585630aaa3622245c44b10110c5e0bf806d062e3afc446848b124a23f42288970911b144c29293ab009a386a245c4f51d7614ac404431782fe14d49bc8e0282ff18c42ee85df1cd605fc245803d091262f42218ead1d7623bc18b88431d7e11442c08ea30a92361a245ce6b02fe18c42458dfd1d760c5c75f85291012149c70d980f03460a8473748098bb6223440443178c6216642908317087d05fe0bf80370c6217842ed844311f223c4453891909a6134438f924501ea378a922c2fb05f2390470e893f1c653aae47e8450891300f4b1c808684870dfcb0c4207a9f638420bfc06d0bc2177c2ed84c702fe3aac12184d309a203ac38686db2f2e1a4430f86a30912031410380a318b2529c62e44898bba176ca0d97831b21081e31885e10bba37cc244890911f623f44778206a0d7246447889989d5718c403685e10bba176c36f86dd0d22187c351870d09a2245c48c884311f623c42288489250210fc74c8e110a3654ac7534e6b853e3912727c5e10bba021434e84909c8f17842ee85df0bb6371422d8dae9c5715642344e058c2e1b6a485c1ef018d135ec5698a9316501b6036864d1216381426b82991c39381e2f085db315a13444b6c9191211135e38a85e10bb60a5407c896d09ad3816324864d1c070a647164e01803a05926ffc12102d125c62368ea292db245c421845108da3882490c5e10bb61c5417884d11242246448f88a712e225b494b86c10c0618143b5867e921701b432286491d82131c39d8e550bb61c742ef8d8b0ab23662107d2af1ce5046e07c8e4480db01b408d864b1c3e190c1078e9282ff177c2ed97768237046c03685e10bb63a5c485817f122e62d4268495b85de4c820bfc60f11f6248cc568e8b011e556c96c849f1d1e16240bf490b80da242c6f7495985e64a3a485c06d1d2e176c2f0890b09a6245c47d98ad1d16248443489230236183c2ee85df130a00c471a80992d223a3c3a484fb001602a41798e72921701b4c5b48d7a49e1dc494b411b80da046c74986431d2e191c70f8e910fc239142f085db0e3a0b94c1e84d0823701b408d488d8ab235fa08dc6111d22046c74b864b0c5b387c107c2951c89046e2f085db0e2a59cc2688e8f122e2474421894508a262cc74385252a563832036c62d00da046c107888d0082235c290843f11de0c5c49184f491af18443168ebf1c2e0ab448b8919108623c4228843f1d3e146ca958eb6911b083c31698bd08860c5e47788f11086246422882ad1d7e3aec75185210a922022156c5e10bb61c54268420f8c9618b415688ef1086114410742adad3210fc2908e28841f192c1078e21310e1c7c723420f8c5a192c107831720d60ab471343178086621cc5e871f1c9d083e32586110a92083c14c831690a70a646ef48098bbe083c6bd48038ac63712330c5e10bbe176c2b18da8841f177c2ed85631b11046e03686110c5a17842ed811b041e00f4c5e844311de23c442188fb1232114404384d10e2a200c3258e271c42198471148039d763a8c75686618b0215242948508841f18b4107848b8a360ab627a892911ea10fa107c06d0236083c308860f0c5a17842ee82ad0c96389caad8e230a520c5c710845107d323fc421890b11de122c0018442862f177ca9585491bfe149c6bd42ad80da16642f085df0bb60c5c22882ad0a4e4a04478891909a21c5475d8ea30a9214a46bd43178c1e18b42f085dd0bb623fc421891b121623bc26884430e2a000c24598be855b18442f085db0486134438a8ebb1c3654ac7514243923223c4b4a420f8c2218b42f085db1bbe192c6fe871509a2245c48c884311e2) (q (ReplayFast.packedGroup 6 0x20441da587daec6174abcfc32724da03bcbcf576b8d4a5daab4cc61f2d31615610b8326b07b5a1c06157ed8082110abeac0dd01ae1272be1c74b06915e66418873eaf1b02d4136578bafaa0c1abc1c2f52cb15dde1849710838f071c0878148aee7204440d873e861b0c344c555b387be56cc158576bac860b0c0488326892f125c48657538082148c9e6572f8dfa5e9a9e5c0db064d260635282f929891c8e4c08722a41f4f2c0a24f0da6b23c3490749a5934a0b84b5d49a5934a40dc1768f20ae53080439c47958f2a5dcab8fc5812e455a6615b9354abcf127cb1c95e68b0f1aac2c3849eac7357949fc849aac6f024c25b849aac53161cc3145898b1207942e7560f84fa4da4af9c05f0649569625195d4ab1b1604287558186e60dfc1c18fb0aad7149c8dc555f82e25634b9b5257a4ae4cc2aa1c2dd0d8a22c49a341df8352101c0ef54b58a425a82a37c61f0a1d179e2f3946e97ef49b410b9466911f51040d492cd11be131c4478105013a2fdaa59c2a50d666152a53c75706c952962898167307d4f8e30886d6a7071d240899542a64b18fcaf952bba17e43d41ef9108a51f08cc0fa5247883605c443940d381a62ffa922c83907ae108a911d4ef0981468641594a4a0fb0a2c14787a4a0d720f42114fc58996513a73ac7c92ea539be41c93289cbb20e42134e47ac664da439f4e3b907248f271ac40b25d9388626797ed26551f2e41c87ca9c330b0404896289c0f0f2cb8f4e03852e41f21a2c74b07be0d126e4c3350dd6371e416986d099e583a6e2c5830a1113f631d84fc9b7f46847e24db98c2e187c1b18c909b5b0f0c1e48d1e9b576234bc4978c9b535c8ca8c4a07940e28140164da58232627a6c6c6a3093d35e6b9482209ae35c8c1c74d5d8c86353436b44fd80760bc427e4d4d8c2e183c3474d178c36184c3474d078c3a18543474cfd8c46185436b4c738c42184c36b4c1ba72e1ce260cc0f30151305601c81d3015930464bc9320972b1a643624af1acd63b1c0eb8f1295c7316c6c285ab1afd2b86025930495b3091c03d884095af52cc4cc4abf8226147c55cc74909f12a6e293851b1f7529d63249546939320f439c4971842a10a2490c13d045a065a446c707103d201e9cb873e820706f4081417f8ae6116c0bf84c29007116c26147cb87a64d92249c20d0c56124c2ca46e1837e1f3c1fb468592de5692120c21503e107fe02693aa820706e4016406d8bc217742ef85db098e040c0ff806d1b8a36bc1208549097a12fc154c81329190906263810303fe17842ee85db00da36bc2ef8dc51c8e12f425f881b02ff087c2a8406d820605fc26382a900da200c25e84bf103208742cb406d8552040c2638241097a0aa421d81ff00da176c3428503157e59ba120c24102fe11d42368e930c7a148471d8ebc8d0b177c2ed8d888cc31f0c2cb45d982765e622dcc4bd097e2064a5a44fdaabe4a5a1f4c1bf0dc10aa62f085db03fe35ca120c1ff020601b426382a90bc217742ed85551b4e2b5c6dd8ad908b60904bc585032cdd0aa60ff810302fe01b42f085dd0bbe176c2638ae31b8a36a45708db905522064b3784ff1006165c10e84be8553177c2ed81ff1b7215a460d85e11b52040c263890d042e0aa20ffc56b0ab205fc2ee85df098e15b427e8dc707d230643b48dc9283620cc639813b03fe0edc95d44fd8ac6156408185df098e13f4232c83308c913f66c68d8f0ed235ea232c5bb2f865cba120c4bd121a1524232821d0b2e08363e387cb0c55040e12085590482040c0bf85db041a3af427e8e930a42198227ec10302fe083475e806d0bb613f475c852b1afe4eac292804d1c3113f62ed810302fe083475e82410a2e1982106c47b00da10e412085db0206131c2dc820d09fa1762330c5551afd13f62f085db1ae617746c88abf0482040c21c806d098e152427e85031afe59bc29084c31bf20374992420d8bc2176c6b985dd1b222afc33085490a0a13f42818d7f12e2083429080451c2d19862ed85d98aaa35fc28d85211d6d16e60818e910bb617746c88e730fca36742a9c7c309f720d43f944e38c7e145c3f2837f301109062ef85db04823622154c5df0bb6131ca1280711735090626381031bb1083629385251d2107fe40381ff041a1ffc911411b81ba130a081c10302fe01b42ef85db0aa6160440182a90236138c12084fb0b7261f45cd44fb8bbe176c6dc8b950ada01c460842418bbe176c6c485130b02161c2cc85f90b7616f412042a98bc2177c2ed8da90cc215ac2dd8da51b561da46d6411b898e01b40bf85530b020aa423d88030bc2177c08d8e8f1d3a18f401b805908a6210cb1b411b898e05fc2a9858110065404249806d055211ec2c38103087217742ec85df0e92223442989051202217449484f509f6144c28d851f000a002408581191c1a397408d8073031e2484342968d0bf215ca490c2510c561a3c49087b31c5e0a2c73449218d1e09e413d8571069a5602446c56f1d0d214e2f085df31490aa675c88031d4217842ef847f0552016427a956b08a5200e23684751d263ae42b7c0370ab718f4c5e4553820617742ef8d86848310e42f085d90bbe35c455c8d7b1b1e317424987690ee2363468b87870ade300c09d82412cde207a120c1ff0bbe1d7c19f835129ce3572081c8030ab215542a9849500da) (ReplayFast.packedGroup 6 0x1dac52441818c4a097401588d5288e0d8c06d80210c36060413e971d064d2356ba792b6916f51fc10c48898b7657ba1a1c34304310eeec7082c686870974309801904ca0d0c05d946911a90d0e11980db0042009c310861b1aaa34eca0682c731c2573c2104219b1e608641a183bb1112238445b49b18cfa347a470c0210732186c13e86130032099491e88391a2e405246ad3e118e60c1a45bc9df07762354aff944d116d235603889f4916f2924513876b148922261cc80210c3609f45fb43bb8732277c010861b077651a413e926d00e2085c4fa83d52d350eee4ef8071077518a641c84228777277c2cc98eb0c5261dc45b8a09142e2864374933514260cf4444434393be01c4c79821906860eec51589ff116f0f549ad48898cfa58421ddc219077618a6c4689f487770f2c9ad434393be0cdc1a183bb0c524d6a439c3ab04f918a631483d107a6287443989fc8c532a8c53e89ff2bfe1dac54f43bbb1d618940158613003227d451a8a2b144e08e41e8969b04ca290426683bb288e0d8c0c043bb948229242cc86130c42288436c840b04aa1aec97690690bee28f21a1c337106a4f844fa8a2b0472585a19bc07113bd0866c7989df043201c44ef98eb066e033c56a8a09311a57fc542876b15a50cdec7583bb066e511c4ef82270b320d0c3148a1d13fe280c3dd84070352222499a98d70796108c5098a17102252e49954889943a1894015836313fa4b5c439c76b143118a6312802b311a0d8c54a818184720f440c0842907610d0ec7583bb288e10e421d8343034e06ac0d48aa91406165c40793b48777176c2ef85e1159e28242ae8acc8687511c11398eb10e6255c470988d2bfe0d0c0bc86292bfe4cd41dd876b150a3f1454643bb95e63f1456943438836217c108888911aa237c1a18ab315021dac557434386862a4457f83bb2e0d0d0e4d8841b31d60c2421587bb080e077ca2093e906820d0c5428d1f10461e04c7692a312ca1bc445b48e19412287499a8fc5142521ce20d8399288e089c31280210c26188430d843708762384439816f02f209f43148a891406282ca208551054a206c1914a89b11a57fc2b08a890ed62b9a314ca1d0ac22ba219bca5b0386009c00c80bf13be63ac05193350c520cdc57b46298146070c0138019017e18a456a8337881e0cdc789462981460cdca788aca8be74cd40e185d2843363cc4ef933520be62742f98219320d17ce1e8936726f508664ef81c304324cd40138019017e627431493a30042186c2f983d70796345c13e90148be763ac10c8ad12746028c11385990042186c9bd83d31a2e2bbc2f9894d12a24ba44bd9405154e63d4ae79014954f2ab4553941129e54dee41a862500560084013861b06c209f4c7a948d287518a64ef8835276a189430986210c3601c44fc4219a0d620d421386ff042e0864c7b926d103e0eac314505f906a070c309802700326274213821726f61b4c93686290796099482f537bb1e65134a23933513be1664c758227005600840138019086e10ec5618ab515822a94503882d09921784067932b083206a49bd89571576491ca8c8a9493cb25843c0877f13b254644f25909905617b2c79d8f313bd637e41c98deb20b0edcc4e58f3b20a63ca577caef15e620b457c4aef905220ac577590780e2284ac82d46931d648f499a88391a2e6412ba5c6e92e9564162758ac3067a2b2455a867d099a45427e4cfc930461f9cc03550b846a542ac81c235084963ce0138019018263ca568c4cb099e2b42c80ca2b2a3228dac7fc80f084d32f62038cbcb1fb440c1b99032b1ef009c31088190f8a0b1c19255ef887210ecaf758f3b1e61accc7586130c422ad451998f70dbe2b2ca239335154a2b043dd84070996507ac7bc02b0042009c00c944d00e2281ac79ca3331ee2b0c19e98f32746296c4d298fab1e763ac55a8a3331ee2b0c26694470fee2a9456598f3266a2b02c79c5eb0b5663cac7bc9c708561c3499a883d25622b0426398fd0596511c55287f731ee2b2ac7ed3a314b6269419b98fb81463c4ac7cc4cb259963dea27888b0de563d641a96b326d963ce20384eb23a128e651c85a50b562baa51cca3d0b3a28e2c78c2b3060563be0af853cb1db101ca7158eb8e1210dc21c80e7098963a610d821503e9639e274868d08fd275e03889d6b1cb1bf425e58e38f8a1fca90ac0e724296386912923cb1bf0f4c21152d787a61e2c1d8821525ad637630686190d02306ac6dc1af029e07d2b44c4e52d11636611a81f4b1af0f2c83558d5a47e5342c69c2312a0d63462d68c60a7eb4fd427c58cf86fe0e041b78f628b17207c2c598c8b19b1fb43f5881eb197101c4d45881b1021352144d05505124032c64c7550a1d4e561e89394b18f32141998cb4a83f16ac114941eb18b025c25058c38d3e1a8440f5855a8fe525abccd855084d562e306958a99af1bfcbcc4b3f967e335a214c811085163069a9862b0d4a0c92c5fcd2b178204fc5f14cd18d3e1a94a064cbd904e16ac4d44b45968a32f4668581ba9a25c64c0d58bd829e0e52c5bc21710260c92c0dc6c70645417e0608306892f038424b46358c6a606c82f862f20b962d610b8324a43b534436351d3a43a474ac55c80f07f1573641a95ccb1530b1416086ad07ed629601e8442b1431354c4fc4a30d8d62361ea949ab10f))))) (q (q (q (ReplayFast.packedGroup 6 0x223c0e0820b1af206b4a4a4425826e02840b9880b086a10ec0d386ed0432171499c853d076e521210cc07113d1069ea3f80a0826f02840b9880b09061dfc3e98513086a10dc21d882b045a04dc10c81a711aa065c098853d0b3217c44a7894b126626749788bcd29561e9427880590cee257423f84e90cfa41f414f93f7142d069e116882b02e6177c4418885125e253c5e694ab0be25bfc506857b09e628d42558870826f24444058483014208b441581730bbe10dc21c8137026215f4b7f948b2dd6253c4a581a7076e24cc49c81ab0b3e49e40c094ab106a109410b85370fe6638c3db881912d613143dc8b4d0a8603b44f047b988321074534457d8f7215f44e747b9845a20ac0b98aa3141904de116882b02e6177c21a843b0a7a16642f8894f12ae24cca5581a7035604dc3dc84c7086e10e406584ab097e2ad20d3c94f11a2252c4e784f3034e217c06780cd146a63ac51141a7834e06b4517936d2e7a0cfcb9b8a2a89e710745434137845a10d421d853d0b3217c44a78933179a13cc2788957105605cc2ef81ab026e1ee65a69247083210740c08a69154e299a09bc22d086a10ec29e85990be2253c49994ab0fa6144c4e189c10792016c11681730a2610ac3dc8c83026e18c44ae96f10ef1270e11685f1129e24cca55805b0fa6033cc828c8312bb18c4ac98954929b16fcaf7491189062a0a46ac3b7304d202e24180a11506172c21a843b31dd120e3c580a127c2120a3dcc435087608b40cb88850a7a253cc27448386ce0064015816301421ee4241457d898e133c265857d14811ee621a843b0a7a04e43e98a7c890751fc3768367003200ac0b18173078e177c21a843b032e22144a79335090630e42f84483a8fe1bb43dc8a7713d2120ca5f81a7035623523dcc835266628f2376c2250456273a050cacb01422a0c3b58ac88c375414407923c8b7310a4a10457d8c3628d2050c569014112c641e9364890f177c2ee8ade814302842b18ac08907033c0668a808417060453483cb15260816135951e81431e2c56582050b56209c11493e5129a25a4974894b11b2009c3108439087602840c08a71157a0fa455282c903be63b4654809d0d660c0c52d41db842662aa050c1c30bd610d421d8575014204c4b7740a1835616ac413822927ca255c2ed8181014229ec10589ef019a282c9238af931ae2a7a050c5ab104e08a49f2818103561ee44a78885090602840ed81710782065a0edc88f14ce033493b81731519028641385ab035608a49f2894d25d206043dc848303b602844a58939263201f42be894f126610ac21b843b07325464c6b848702e652ac27884f301ea01ac07980ed24ee107440589c514f258449f5884f0ece195c34b8880890f2b945058a728907209c9f2894f110a120c10589ed20d6635c1db967b13b1120e41393e512a6176c21b843b0416275420e86eb13c9082e11d882727ca253c442843708764ca44088421076e0f2c0cb962302de05c42a88a96840b00ac01080270032281c564822d1596209c2f585db086a10dc21c843b040a220c442892f129e5bfc9f284c70b3214f40af8a8914720fa4a69858f0b7228bc10d8817146a54442a884a9295628da102cacb06ce144c21a843708762aa4a8c83c9090e057c29e85990b8208143bf8aba840b10dc21d9519138e209c11693e5129e26743b387610f4a24cc21582050416065c2418bcd1575120e0198653022649ec43a88431246225c27b86ed2baa52aa105c17315750816413822d27ca253c4ce87a5129624e449989530bb60814241822d104e4f944a585db032e588c105895d15bd08165e68adf0f724fcc1028960890700cc3b0894f1266254c21584350872044c93d887510f6210c49188f5157213dc4d587b92956258402c95d51d12120c4204487845a209c289842b086a10dc21d89c3151228dc0b98197026200cc29e859927ca253c4a58933133a2444a558bcd0ec21e9432b805902261d9c93d867710ea11fc4218923112e210426389551572121c06886ed09612aa655483b707824d6c5154aa9845a209c21a843b155a14f42cc93e5129e26745544aad8262057c0cb817114552aa641388d1152a5c9c147951e954f0d2c1e583909547253c44283c9032d2a461db935a951b155454b4a73886e10ec533951914e52a2621b843b0efe1e04c804a878302288a542c6f52ad129160d998d893a70ee44e947538ea6291253bc41d030229da540cacf31d629da53eca330b962b2a524c2ed2c311e2e0158021004e006450343af8f160eba522c119144f0f7c1a4924b268d288625298a5120e123250ed621087d28660d983f28d0b261c92a8684942f060453c40818102589a505c4cf2891282639986da9407629c47749ff8c722662470c6eb0dd229c4c758ab491ab198457548b7902e1fc2447c41b083a299a10cc43708720862330c4390876198230dc437087263921a1c22f099e4faa10cc4df2f25060610c8343116e036c01580190476097446a94470302058c99a8427102620e4a0682a511c2223c30d8a44911f08ec2138813281a0a9441c8821266a521ca2389ff111e2bdc3b58af293ff10341ff8ab2911f511c4478ab3155e5f6c501488f8452097411d80db31d610d421d81a9111e2b5450e8afd09922a1c09c8c39273923865138a9115022a34203888e8c37) (q (ReplayFast.packedGroup 6 0xaa499a88cf111e255c07d89f115f60c16267882d289261b207dc88f12ae092c12680fb13d60c14aff8071142921b6135867d2d391c8e39194ec81f74cd4467888f01f62772182cd07202903ee15483330dd6209c125824d019a08bc26794492656513c6b58599060a0274a2b80fb0d6621b47e4898911110c1615480cd0666092c12783050d66520c038894d138e28a44e289f2938f08d4a3e494d95322714507488fa66a233c154824b0c2a188c126824f2d2e253436c90cb14ca27445308827099e5124a278a1f26b6223c80a43af87a60eba4e2c251049a4e524a6c251049e27144e889f1138e103c202894c938b20f4128824f00e2270c4e389c51436244454788d50812286452349c785525a5c4b549c5881e102c20289c5144a24444f949c584a2093c50c88d530c228024e1c6270c2a188c30e8a6513f257fc4888a630ed6293a4e0ca2d0146276a4a6c9db14322732467caf513ce233c4a68a8b122201c4508494d84a2093c200840d1556286451d48cf93ce253452f89570c2a187403888cf142257fc347496b84960934813828120fd255e41e923d013d253615489e706622bd44a68aed0596009400b9469017e1ee24a6c2cb0c2a188c38686bb0db244a249bc67d0e512446128824b07aa0e3a470c25104960f5c1c743fd91c20ff4529840914590ff61fe83ff143d23865278a7f0806289246ac8d5149e29fc2028a8e91ab2354200840b14a5235653283fd1561233e125824d2029223e68383d900e227da444c6770e51221e0b983750415221687f83df21890aa6536824d049e543415483209107482483282d921d11ee6125824f0f721fd4405cee505a2406a3fac2cd05c63c0a3dcc24b049e53f23c5d05306e645b23b3c24b049e1984bdf82fc8e4f5cdc62993e88cc3092c127947f290e33f417f462586ea40ea309c3f3042663fc1fa40a1837e02822e4c3cb26c913be114930e890f205c40897e107ed120e09d813d1885065e0b8888511a2065cb9b8131298110eea818d9a88730fdc1f986ad2cb110de381959b295510d60f7842b811e50b220cc4cf16710fee3c48674866f085c10e81f4854f0a3c7bb423f806e4a2a10cc5a30b5a16a46e841fd95e23dea0c0cf3d23a207547e740a184a2093c3e783fa813f5efcbf1402b8b2e16443e185d68043190c36b4019813e15c42b58019142639bc10c4019813e159c2b88019180239bc03889e28033060404f857103fa008400c89fd13f661dc73789f528e6272a00cc09f0ace15c4050802b086a006421d823f07ae61dc0b28dbe847f027c41c81fd2652275a11bc27d202107f604f82370ae207f211bc567013d07f621b81fd06ce028404f802b086a006421d8169156e11fc3d98dbe83fb11f400c83670c26060413293a1202905de41b93c8804f50ac10e93c68043027c2b8802102ee2b0a010c02b0042009c00c8337140d06ae2d4933a82ef027c21a843731cd05d605182a71e01032e1408e0281430edc314809f82ee06ac51980a1156e07f420c94f5067e027c0ba8ac9046e08fc04f818f01960284312802b086e10ecc1b8360847f07f420c87c52f3a2a5211bc22d02e2221a0fec1fd154906ae0fe8aa50056028404f818f0032070c0b28175019610d421c843b07d22adc2e7813b0b525fc20bbd905083105d60658ac0813f032c0fe8ac9014200ac0108027085610d400c843908762a944e38ac10e4e281c1f484ef0ac22aec2e4877f0356277c11785f1129e24cc11b85451466173c060817502ee47cc7ab803d013e2104477863d088506ae20c93e1035508de0fe8aa503661064564877f01421c9c55b893309062a54b9e876f150506ae01080190056009c50380eb0ac2172405080cb15821c9c277843b087207f455283e9086a10dc2e791ff23e6016431e92728197156420c8237283617240658ab50ada28cc0508ab7005600840138019140e059409d823e8197106411b8727283628cc0d585c9157622242438ac9005600840138019086e10e4c759793097e29c44ef80cb083a089c2b68a0702e624da11bc2370b9302843308ab6846f106441981fd004e006455287c509ce1d9c51985c9046e51ec63587f48ecf17dc0508ab70e4e168c0e1802b0042009c00c843b0ada281c0b2813b1ff91c9e0fe843908762a941f48abc8cc3198491346ed8ece1d84a18466183fa10e421d83e9154918863e293868bc74f842e6457d906a1fc22bdc8290cfa1e922a1c8170fe513ce9ad9533018113c62f08a8483fb07f420ccac901422b2c3b48ab683fb07f43308213265d07f699a8abd0832521c5608ac9014210640c08ab703fa009c1ee8621059213c400c80c32746296c9d0802707ba18841648437087629c455d82a72a322a54135907530563b72278c027003251fc3699467046a030418144ef8b362ada241c4ef2ec9106657784191592028421b843b28fe2adc5608ac311c22af44ef81fd0bb6166c3de932b157654644a5964515290cee267833b0e4d109628d8fdc847f10dc21c843b1fde3fd42528fe881430284564420b845a5baa050c5550141069e31993cf0cae4f9a050c0a1157504de11c9466814315a43c580a1026e253455e4137826e244440580a1084a220c0d386ed119e05cc2ef853f129a00ac0108027086a10ec0c088350432178c2e2823f267214f43f983cb0f8a) (ReplayFast.packedGroup 6 0x2b9e40a925e903f205440f4221902a0882572c81503c65b82002c00b000a02a256fc53926f12b5608781c502912b4e304877895a31c549484acf84d651b2566cd77171e132c6cd4acb8cbe225a52fc74914bd2b2607a9272958718443474ac185ea4d0a55ec07116bd2aee3a4956e956f013caa74aaf8c7a2aba55ac023058d2ace00894c89563004413d4aaf86ea4eea2bbc8fb124615da556c07101552aae16c8b9495530e241d283da954f01049074aa580820524551d33f08812a8607a8ad6953f18fc1b99810953b1d2c52e4a998ef218249904a9786ea61a254acb2f164e16745944a93828a21fc4bc433b8dd21324416940725ca0cea547c47b02a92a360af98d895172e442ce8b8895132a246c88d9d0b4235fa544ca890b4e166c6cb4a899b0a16746be4a8782e6082a542d66718092a0e5408d9d1b2216946304a8194fe319c2ce8c5e94ff167c2d58d9694af295c6904a7d94fa16a4bfa4a7d98be166c62d4a7b8c3e184436d4a798c921b6a529ca531a6929de00895a294e7037426f810694e320c4a5149718f0a5d92243c3cb090e4b4c1d8880f12e129b641886d32f921cf2534c83d0ea9299e323931494cb1d2c31b87e30d321de44c69255118656ca531c37b032a4e0a530c1130a3a13da52fc6410086146cad64a5d8c7a14843f09621088d296e95c83e894af321c68d4a53989216946974a5187063eba527d0ff06e640ba523cb95249a556236ccf9906e63d82032c6430db101860328060948720b4a074a4181321abc1624a3f902a4dca51ec8d1073928ee072802c947302dcb614a37aa12040251ac0bd016a0612000c0010012051a519d59508a928c60b8820a945f1f0c3f84a2d8b5a367218cc6f5063128ae96c83e88f6b206c40987b4945314c49b74a25809a048c29981688cdf19ac337401980326302511c0192f95288600c98dc943f0064a6a4a1b80325a62249c0190925083600c820c9433006460d41038032040a403c019100d285e00c987e942b0064a40468b80321a2a343c0190d0d1e1e00c878694270064c3d4a118032616a507c0192871283600c948894170064b374a07803233b2500c0192d0127f600c923893f700649f8414d803205324fcc019258527de00c935293eb0064a1b49f3803249aa4f8c019272d27be00c93548ff300643fc49ed80324c724f5c01925c527a600c924282fb00640be49e7803249020c2c019030900b600c802c8c57006431549e593ca0b3478349e5a03a0b4477449b98fc2180a432c9b90fc22194434896712f21de430489b493c70dd481149e182221d2c44949df90321cfa444c22911111ee641587b8835708a40d549dd8c7228821a2c36f0689276e19898788c4f0234bb043598c4e0d624ecc7591b89275e01d932493ab18f4a5a49d1907a4ac2283c4e12b6d06e60dc8506892f1c0424b406d80da384a4e7c06d1c9927360368e8c939701b475949c780da3ac24e2c06d1cc1270e0368e38938301b4712496b80da37d24afc06d1d69255e0368ea4929b01b4757491180da3a6a470c01906120aa49d348d588365c02467c3bd2ebd223e114939c9113209c9f647b987825ba23b3d80302351c8e2068b368cc30b2c5e34623844a5da230ac5df2e850d663c7835887fb089498743e5835e5eda197c0e52f790cb69fc8d328657032c803828b20490c3ec02902e861718e435e419781ba2432014cf0105aa3b8200bc02927c2005a05fd6ff0782065c4a7409f842a0ed200bd3350ece027c185801714be25ac2ed8a1f0452094412780292732294c0d482a9083a092c1fe83df07ca4d9c47089f714c620ac05f83b7079629443c081972abe0c3c4af40bf84a2092c1c740178616027c014824b004a005c19582d505b651fc05f8ee086575fcc3dc430b813e0cac16782cd06150cae014832b28fe2742195c2a901d65a5a04fc029065651fc04f8a5686570cac1658251049e00a49cc82a9004a005c19780bf13b627041968f008657093c125832b0806406c16586152fe61fd230ac24f0656100c860432fa8fe00a2195c32b05960944127802927320aa4a438a3f0dd60cbc30a83fd26ce2384c1383cb13e6290c1db8a2904d605c43c096a88c2b0aa4a438a3f065e093c860432b8596009400b80bf065628c21d7c6eb105a4cc445c833a8657100c3dc430b8552092c126824f204e406c185900c81f701b473c40a18a26143a014c2a904a200a4126824f002e03eca438661065602844448a6504d6209430a8a1907ea287c3db83af1386293c0c7840d0272058c7ba4615865603ec330888914ca209415480a104d6521c128824d14a61eec1d788d5149e0d0484743af855209ac375841d049a23844888d0714c627dc33e87812a3e38c4a6e40a185520cac37586150c4603eca4386610db20944125824d049e0ebc0508a19119e2a645148aa114a216942078333104a1aec852905705061c8a1d7c6150c4603eca4386610db2223c154832b0dd603ec330841d04a209343ca89c5111229944fb8a5314ba20943dd85df075e298c3bf895f133a19f41e48702875f094412683ae91130cac30a862301f6521c33086d911110cae30a862301f6521c33086d90552092c1278a610656432a467c251049a093c1fa83f3102e5ce2444c2a90496093c444488f8552092c1278a9d14a2222619790ca81f7))) (q (ReplayFast.packedGroup 6 0x4142748e19047651fc08086dd01ae0364af48cc49dd3174c2eb820d2ead3b8e2aa85491dbb00ac2e748ed806e23b273cc64708fa5aaa718c27b2bd209dc30680130796492270cce1305120b2c97c93432a6618341e582789c270b2c1448105256e005c07f804701b64be4306860f01de5a1ca0680c7058e28240318aee97a30f2ca99410585120b2c99e810515bb5c4423f410581b6041414482cb267a0b2c23f867315ba5034196855f16312b76b6682cb0512011ca914a0984fa28543fac9e904410b9631c988113310b8610b81f4859b07b40f3822085130a2416582cd2efa521c144c2e505260a24143900c85130b94144829305d25b5a144c2e5059a0a2416582e101b6334476e42e585261fd4172829f08fa41523fac7f505260b9423e8e7885cb0a2496e82e493f311d4a8047f59c620b96172847d0fea0a4c73c8bd08feb0b2c75282cc867302344fc94b685cb0b9414987f505d241a407c833917191fd616582cd018a0a4c1658289059a0b9482b82d320360c6c046829b20862f443618235247a2bbc41c8d4d058d0b9670982cc85c715249c042cd85260b9417382e3059a11ec77342cd85260b9417396bb05c6190c3fa86a50512005c01b82cd0dfe1cc4341862b0e861d543ab8eeb1dc618f428d811906de110447788f51186259cbe184050ef10b3614996bb059a0b8e17282e705260b8a424d8812d291ebe5c78b850ed22e42172c2932d762bac32187f50d4a0b2c14482e50db6190c00b86ff24da1cc456e8683043a3862172c2930fea5aec35282cb15d6190c5048aeb1dd20a4c82782892a020a4c8258059085e3b9401880f32d761fd43528643002e19a43158289063a0ce414d90430f5e1d5c3aa903b20a21b1c1248119209a0b9403e84d512362122774c47515d51ebe32187af0e624e3a575c29317a127e60468aeb03d2018c4fc4edf87063f0a76ed70d064d3ad623891b09d670d6c31549ed8f0e27b2758c8352f313a6e26284ea9d1b1084c4e82172f3d393602480c29c270b2c17042cd8c860b2caf687f485133934a438e4d05120b3470982cb0476109c3d78e8d2d763ac416782e91d364082758c2cd1d1a5aec70982891c9a08ec21387af0596415c169901b1d373534b2c4e8d9c9a38c6a3f8e309c9b0b347268e8d2d753936165828916aa1a3458c82cd1c9a3a343fa4e4da8ce084c3528e4d1d5e5daa712c0492d950a2616682891c4a39e6174829f20e138961668bd1853e4152405c0332cc10b9682684a520950a2617282888feb202c16782e71dbd0b96165985485133a3414482e7059a0b8e14f8eee85c35b4436e42899d1a0b341658ee505a2406ca7b86a5003602541618b5505121cbc16582cd05a2406c35282c329ee006c74d980685130b3416581551c4a0a22166ce1317a20b8c17282cd05c20b2c3fa8e7921b25e6cb2c86170c1e1ab43d4868f290e3a323face1317a20b8c16587f529f25e6cb2c86170c1e1ab43d4897d0d1d1fd67098bd105c60b9416682e105964364746823b290e51fc21398650f5e4d3a171c2e305ca0b8416587f51e8653dc3528643012a0b0c757963528fe2d52757c643002e1a0c41e872d1c3139e673c8ea5818a51a4a314e9b84f619c457995909cf313a4ba34bd185ca0b8473c8e8d290e51fc74d94f917a13a6e17282cd05c20b2c36e90d89d1b0b2cbbe8b549cf30b8c17082951e8139862af8468820b08ec0824e4d8cd2005ca7b86a50c86006c04a82c30c5648a43e483f69c732bec0614e3185961b72712c017103203bc4f896e729993866576862a9c2754cc701d06b16a937d650a82209b8b048401649e38706278a586cb0d1b8a2c1c09f8b009b8b04ec09e8b1c961b2c345af8139164536fe8ae914b1e4215dc8ac4d97ae2a48348a94d7d9dda41bc8194d798206164a6b5c81110361cf269dc1250319128600286090d2213e42ba84a091331a4444c430fa1d60c3a4f2d42f013a279481782d7218934ce01c95f70155345e1c18fce9a0f1d5c1b04cfd8d32550a676c20d0b2915de08981d5007215dc43a814899534afc395930a990f0e1c18341bb837631ce0db802c95ef2bdca844a9f84d60efc9344625ac065c8a243d5810c4a3d9a1a5c34b090d26a615e81bb288a0c924b4c6412e551c06031805f04410dc610e92f5245e1c0426143478a4e00fc22088f512ce23bc46181110e960dc454f954b068d1fa6298960680b718f401e874b085e04442939281155e0dd447688ef11ea089499681c51186259cb5a83490ef205c43dd88230fd226a44b48ad900b62252530c74914c12a8601b8aa086e319041b84aa386ea5ad2476c527154623b2635c02302d105ae0b581e30441317ebf885170a423f7a629c23527890a761c1829c94d3127424d86ab0b25205640a8a6880c32054030466f902a19ba56dc81515b530e640a98c28b1720542c54c1b902a63225fbc81531a52f1e40a98cc969b20546bc47a7902a1e9a59bc8151c312c9e40a94a6911b20544464aff902a623a57ec8152cf12bee40a96e48eab20543aa427f902a09fa57cc815309505ae40a816a95ef2054b3f4af5902a5a32579c81525551d5e40a875695df2054a8349f9902a27e2093c815024d2bb640a946a95d7205494649a7902a269a3fcc8150ff11ea640a87a893db20544f64ae9902a49fa3a0c8150e81) (q (ReplayFast.packedGroup 6 0x453c8639147266244fa823d1ad0532411a840c633295e19fa824cf712ffa420253ec26b27ed168e53e8d911afe168c630500daa4e41223c8c79120194d1e2ca8597267f14a49b54a1d8c7a287297ad1bb22de5afc7ea4c778b3631da938c8112be92ac6306861724e20322130c26104be18345584b3b96764bd2531c03314c54ceec40932692db129426a896d2ad94cc634e9330a66718e429087e1305d4cc604284a524a6592a997d02f22420bbc8a953258d5a0b0a98ec2dd1e09427602c805721394c6600b802ca61f1ab440f530b8c1a563a97ac2c30582183c00980c8a5db449c147907ea5d3016c85f911905ba4422972cf1122320bcc8844f0d9e1a016cbfd9358a5c7409c14c9126a5a7016c78f82f322bd4b0e1c18f9ca5575a4498452a38eae0e52014c05b254600a417682db203100a602d8028a547016ca7e528d8d921b3c4f5906ea4ff016c4d290271e260bc4894527990621b3c403526b8c6618bc89b526993f65ada92fc0411ec149363c783b0a49705c4aa8951ea487190c36f5241902a14f291ccb610ed62e8269fcd451a7e352c69c8c4f31f22daa914c5272c391ac6358862aa44f0254163501385260a1c809520fafd2174a906c2871eed469e32392f8a34b20a43d24dd79056208c6eb4fc783364722799cfc7234e3ccc8d28577235147fe0938510a3e7552429e51cf830a08828e4cafb018d063600d818ca38f1d549b5504d8dfa41324efc80f13bd46fe67c876b19ed312e0518c4a98f32a0463c514b950233ca875c70104ed423e2959378a0eb03fc07e8220a0e3522c5b1506f8f1e207a834c323064a017c825505f80be09f281cd03906ea3d92826d04d08fd415e2eb85d30a520fa2828c051005941362af97a68cc3097c13080110cc13c2e2888f0a85531bfc18482a9106e1e1c40f504b947e09f2277c4ef119e253a81dc52718bd408635087c90c55179e2f387910c55406e30f82c6a01b118433a4ffda81a204cb6d4fef808e5b2a7e4c12726d53f16766851b1da93deea8093b08f1f1e4c3c7862a9eaf2cb45bf8bab259a2eca5f5c78117d53cee355881e9e6f183ca624f318a4e14948fd4f0b8a7a15ca779d76b06450636011818c9a574bcc5b14b7196e22c4ca988ba8998b2c1c5b0947116c530865d98bab0e462cb259fc0952c852c6669598bf1801287e3d587b1103d1eb6bc1860f25f10ba604880e885cf08c40f8428985123cf2169cc2102910b4636f87bf0c550a268e891c91f9e15dc8e740ef83360684110405b85120b2c02d934304c205b432582e880b70a2416580ef05a60b44982801300b6331416282c10d5a0b9c8359467070e5a9a173d6f91a9a0b3e1eb953280b70a2416982d105964c1400980ef00b6626c1678287167d0b3e16782e7050e3bca168c0ef05d20b4c07782890596610400982d085a703bc02d828905961eb41698cc51d1a0f5c50f8b19107a5e62746c4210846085ca2e4a1fa60a004c1c383d7163235341939799058e087450947ad85960a2402d80ef05d20b4e746838707ae2c6419383232f320874509976a81df0a24165937d008e4c1497c860f00b603bcbc182d281df03bc30780172dda0c9c50f8323058e036c1a798e10f590b46c4d82d09e0f1fcc40b8f038cea27aa77bcc39178e1b7a718d391251d3866b6296c285d7187c1b042d19c3238c4168829f21ad0ba67838e3105d60a7c8ed42d385d20a7c86b82d323b50ba616782e9053e43ca718c29f1e81386616782e7053e3c2a701c0f31e792e5e046843905812d5604b95ea967f41d41688ef6949b10bc21891be8ec31e5c61c405b85120b2c02d8647273e05b41e598df09d341ac9c743e79d963ce479196b50a4e4e342204105802e20c450887f080b7041402d83e728d22d521f3c05b1c320a2416584e9198a0f9c12f82610026012c3078c53058d0f9e02d935b1c3213a4662831d06360a24165933d00b6070c082925d070e07e45cb946930ee4f8462983cb167e29349ae923f0ec211fc26282eb0b8e3f5c8de852707cd2e5e17482e71ea23b6c4768f2e89d30a24165805b1c326104274804b03f24d6cc2080110c9621cc78186ff27f62f1cc444a13901e0fda274c017043a085c0f88a132c09016e70c810505120b2c02d8b551c0613a466289c91c62006cb4144e98c9661041308011079609da02dce19020a0a24165805b20d61bfca3389c9042e192cc20832504c2004c35283872c8663d436f405b85120b2c5cb805b313a1084211821710260c94798829b09d13cc6325963480b70a241658f03198a016c5268835084e084c798825f04c20044009860d0c1e573cc7a82c69e6320d41c383cb26da1fc435682c70026006c06486618c1a09f202dc2890596016c12f82610cc20044306827d31be1dac59f405b9e0e0a24165925d267a0e1c1eb83cb167e48fc3b082eb1fae46f47418e8522e2471c0ea805a8ec33d047a18f391d963c8c79d86b9085a149c3b08249034d3c1e17482e7053e3d72781c64b308209840088013070e0f5c1e58b1904fa619441a98f5084e590cc5a48738ce221ca777c8311dd75c6c39c4e79b13a1b72274c4e905d20b9c79b4e19820a0a2416592f92686183430780ef018a5df49ad83872df20f2cc70827d298a57ca709cc390c55041614482cb1cf20412274cf3105d6467a082c2cb1c26) (ReplayFast.packedGroup 6 0x86c120570589824e02b80c1030b2d5bc638a915caddf1c547d6437d86fa57225efcbdf1a3d5bb62519630add73e741ba90f6add344841be902eadcf0e047b053cd80824f32b72cc3d0666318ab70d48725855b6e1de8d5a8f231e444f550119a564042b6bcf9d223623b487b503b95ce05a262fd03b0a4a317a5efc3c917bd2de65bc8b251742222c5cd558dad22187cac656d19f560dd48824d259a4a3e82094c129024a0882b66cf3b093d0ee61dc8bf08d571a9c35587a91a9928be51785d6a3f35c14b3e91f8a72b20d49ca4f3b8d4e3ceaaf7d535171a0ccc5a84d2b9a5657bab5fd6bf307d564e165959290cb149443256bf8b024c22b5dcfa107024472b5ac5810a15553eaa78041007a3b1ab54cd7518114bce66e83331a3935d66cc8da10e46318a695d2f31aea2e32692c3832055348e6928d231a5540f61b7837f20795a0eb419034ad4f44bc817829d1f494b0e02d98c699c34b0c8134b4b96960cc419e8ce096972d941998b4aa0b33dacbfe9058ad3712fc25e9501042e087c40e558f80b6563ab4ccd1d067a2d72b4bc3831f495a366a6984497bf0efc5ef568387063eaab40cb0b1812133c60349e39a3a2d742678d1a8db3278c36c55f5abea2902b3fc82f0fe559ee10b8420acf347447a981d31fed59bec0d95b0accf1abc164964b8dc25792b22c6e131ea63842e95635b1aa5402acdd1d11ea647b47fb959b2311589e2f38572ac47145c8f5561787de5666acc8364a9e70adca795611a7f24d7490a55438086550ab02d2832e3e5462afbcc29077a354aafad5010d8d57ce78f8fab220a44d40e987e3152d57be5c58d73099a3662adbc51326f1106665a84191965552e6cb954aab6357943709570ab47206c40c875f1415566e0e988ecab2b3e74293911aab272904778558f96720cf465a4ac38c322b0aac0cf9b0a4e442aab7cd7f170a133c6c042b9849e04b4aa482b9005955b657c98449a1731648904bb197620ccc19e8b5897632ec41988d0aaad355a4199833d16ad55a66848331175d557e50584c2aaa327dc193554f9e2a00e47cf554ba05e500489742ed9e3e40d41769126aa8700f4770548d906a5232a9ac331067a33d262ccf191f4a074ca8344c998c631642648c60a3f314948fc552798c619f46325511a04e500488d550d8fa228faa83d12f21fe23b47d255039b0619f46c054fd8bae60fa702c60d1c0953ce139862aa9e319f4a7853e38c3e4f8aa78d1352c3240d2a76cb8d0cfa2e3a85ac6a521695376b888673065953566218d111a42101ca6a54a7874a1d5ca5354d59886346ca0f8d20a9a732e46598c93186e222c65354cd8d3a28ca568c62f15a1298e28f8a6294cb0dbc53243c790560f1a040c42f0101006600b8018a54b08949524cd999b2324a981c05b26052b5601c8ad4955718ec555546b80b65ca250dc60f14352a5e2938a96a197016c86549ef802e27baa1bc04b28d54c463e494369baf20a46eb4fef85ea3fba4d4c22926211eb617a87ac81bf037c4d45407906a638a3e3c4cd280d06e63e381b8a9931604297860f093e008c308850ea98f1b3c36480170c552b5e2ef94c6915f00dc56b4887877e22ba1e3c3c7110d13c620e84f0a98320a4a9a52a582e64a929ffc82927fd1a1631c8684a343106c8d04af98d3e2be2506c251141952fe26097108403016c10054b980b65d9aa5acbbd07925eb2a57d4690181529e3688017141e27c433a54a3a14e5ff47bc549599f230f42038cea911334846888d1b1112310a04fc09f28cd5226814913705e23c52759c05b1ec23eb41788ec6836f06dc759548582be50b26b7cd7f1ade132c5c25483aa920aecb7d46b1802e1ac2a40c2ff042639d4abd4cdf99be0cc45af547da36a149c7e7503f86fe0dbc81f4aeb95d64b8a495d5b512563692926d14f052641920a6c017029a0b9a1d6d24d049a0eb2a3dc5970b2a14bc2eb54739afe300462d87231b0951b6ad886bea8d70e2cb1e861104c9517615d82fea8b30a4c822545784e649b2a24d125053e475aa22c5970a5e33b2a1dd2870d7d3ace00b8eb307f150e63c0962ca86f0d441fa52cd980e2fd460692cd177550c6af09475252950be57f8a0ea857005c4fd519da33a0a7c8845099a13260caa10c6c705f92a7e3c08823153d506e9f6905728b150463fb8a2f945e173aa07c20d0ebd5016bac801b29993ace15d8eb307ed47ce8f983948d6327c435853f398ca368c4458d62a7e30254164539ba02642241409032a07740ec9cd8c5ea79f17ac9e753edaede174a9f4c1850a9201a29ebc12718354f3e57185a70b52319a9ddc29f20c30a4c83645e78bce207a510c837144140762038888a01740f48319061203a1d4c82740cb81964094143900aa13f427c140904ea61709e49858276a74f1bfcb1940cb8526032a343c6870f4d4e8e380827aa7431a24315539d816202dc0164caf996e32cc5e5948b195d4e6690f9109272f0dec7ce53958f86207a953c14f02b600b23fdc173045a4f5c09d87fb254d4e36293851f236d4e0e30897b3076948de31c92370d814dee51f8278a6e71e54b889518a6b3203c40c8736a6ab0a3c84d501f88f6446a784c1030b2115de77682db203d0b5617682d51e11146628c8576a0a706d4ab242d7a1aa3cfc16b9052a68f1f3c9a35353872a4f141b251ada112)))) (q (q (ReplayFast.packedGroup 6 0xa6489a5511ab1613aca7780e504f53b96a88986501e6500477257bd82ba5ef2b3bc6d52cee599e9c092ff311d09d636a824f071205840a985370a5a28ecbd18543098a639caf28495005a09d4b335901816a02f401658ff843a53baabec3a52af947fe10e82130aaa47fabd0d7a12f8e047408f90749a1b2f8cbba8d0c9eeb3f541478f74b1f3192c125958b2a8e3ba467658f7943e15cac79c4bf097a0394c0c58efa6de581c30c8cec93df53744f758ed80e2309a5ecc07117b163ae0d18dfea8fb0dbc1c08fb893df27bc30c832c96bf51f48b48fcf06ea2d7aa66ca4d2999639e51189eb0ebd533689390c121ee41fc88e911f0c624274123874b0cb25332c6cd84f31b1638e0fe8d52b1bb571cb6a54efa9de13aa9a6d609269a04741da58d985963c4c89390c1223601ec31988aeb1ab087410b81f0b1a7174cc64526982a2057493458d1a1420a3c8eb58cfae666012c66c8e106496326819829922b5631e3259314b187024caf5505598d605a44f48121076941066d08c63080e3582804c37f06de402414790409a9f4154b0c91ba98af01f44574c55ae2209dcb19805f09893076633840118ad2a1e51d84c49463630c5438c55146230c42d58bc2950f30741168a872dfe02fc7008d4e983b2f7c2fa8c831c0230729a9c40d07fe35925d9c5ab17650f961f2935296f3630c543807116f1630e6eb8827105a376a51dc0e11475222682c8888b1833014c5a503d9a2e58f481e561fac3e4192c5fd7a329c24e5422e84bd1b2b130c0708d8c95bb4e3c56e4d8787fe3582602c59f180a361ca388d94b16b2e2cc55c071180d629e29683890ebd5856b0a8394b137204c33a45439022150abd5c5d72bbe0b9e0d182e6a9ff110431e94fea07b40f4bd541e583d607941104c6b802631aa6adc6d5178e5fbc6e74c5598aa356c2038d3c9a871bac33e8d42aa9b358c63284071b45350e6a194e5905253948d2420992fe4bc44c188d100e20822390cb6f0e422eaa902c63f2a9a095a8f7d1ef0a364812c47c54f0a9211843af8a22b1131fb43f586cd0daa17dc23884eb0ae6173cc478c6f0ebe6222c47c6d50a06152cc44ca23141619d2c40caf5269d538600b86d5247727ac3f9475ba9c248ec3ad95049e07005c36a8f02adab27a41da4f038fe62064781568ba00259c60e98f588f2320643c8550daa1a09eab11c01d2b9d34c63aa936e9a4f34b42ce8d268b37166c2d38d30aad7580cb9183f507e61d64b9054c1aad63f4aa51c67d259d31f60da859098eb31f42d08c749c0319f4a604d0580223802104cbd91a0a08245f65063a0ca418cb11503faade31423c5d03f0f152af655e8c00a0b3348462184071a213daeb91968b257d354ea938c3d1642318c6e48c609a8330340388b9080432be40104c6f902e206c2f34c6d99e235fc6c095032da91896312954898a333c45c28d411b0661bc6c04c3f98de31b46288c3f30de2c8a682cd531a0a59c44d94283a0b2528ca00828323dd345e7b58d16a54b1e149524f6b86fe0e047b5587f83d238e2c3dd7e90d8141b614b82a120d93ffe8fa8fff0a363f8a55ac6ad07e22ad45934fc59f8a40162939004b0f31bd46735499ac06526436381bf0dc20d3c9a3576fa79e63446ce4aed86f60dac7d842bb95da0aecbb75869aa921f3cb91586581e63ce2c30c9eb0fe1380e07c8e02b0b720c4b8d873cb09f3c4c07a912088cf0a6c23356f7adee180abb7caed2edd3a0600a8e80b0971a5ca05583782422bf2c19c7a30c62298ac17c54f2ed160ae2a5858aa35f1f8c3f291aeb04f1b842e6581ba2521f848924467851641fa0c4c18908cd0b7e02d82de86170c2c2235805a05e600e14c9150aff73b1c07a8fa485bf3eb47c182df1d8d59be04c966eafeb07bca16446781ca119a987d30f29895fce049849eafe3170496557e9a50e110a50bc217142e07cabf1cf3921a60b7c8de42c18a6e175a0ded7e30ba6415c0de82c0afc7415c99293ecaef75dec65957e18c2249227d7c36f07023eba5efc22f04522c021dcc3b917bd0c2e943830a9a871dfc6a1565d8c72597499357db805a086c10e8068af97558413d57c995f6030215dc2bb0c555f0e0a787f8af7f011c9e057bd82a227f2a1dc63928761112bdbc1c3154d5ece0388bfeaf3f012cc20579d98b6028c5c2579b83de0312b9ec12906c14b9602d92e4a43f0a849694dada43e5cf46d646f38de626a29feccab2dfe4ff49ff5793a05e0cae14b911081970cac14d80caaf071e3c1d95781a72a5792194c70901ce0ca2bb7c7cd0c55583e334960eaed3207c33787968383006c0e08700aecf016c89b911b05e63c52000c00100e55d9601b8072aec304a41b2575f877e2fb2babcae72df952fea5f9380ae9f0dfc8cc5743979201c45994ba38e0250722d2c5a517455b5637596d4a087036cbc74edf9dbe410ab9ec379204d5ce609483629b5b487c88443b99b5a0f141dc572ba766175ab94ca0b097931ee63d8b2d099e31fa9d9d3b303f147fe2e991ff0a7931de10c85a718ed5c760eb8ed8ae2b4ea43f9505b95fa0ed268bcd17209d3db67b6905aa3db5e045a85065a3da5004832570d9ac6508c6ca5063a802146c831413fa40643a49008753231104f609f813d1775121ec6784869fc33f847a681d71d993f860ec81d31fc15c1e33e84368483) (q (ReplayFast.packedGroup 6 0x79c9fc827f2029074692282092b164f8c27584c7002e1acc1db81d10e4a0bec32582f7070e551cbe793f92a2253bc10e98f91dd2638c40d8a812cce1c8240dc2870ff742ac8498f7d1df623b2392c39506ca008c00e95a104fa1c2ea68959683a349142b9851309d6131c104958b076e04c4160838d03a209e438541d186ce0b2c35993f929a20a9417c82690e4a1fec0e88227045e08ac5df41d186ce3d5c5b8867d1a9e28c40e88b288ff71fec40d92e30fca350240dc3671dca0cf482047fb9eae375c5b88e010bea62d2392c7250f4a40ccb0c91328f4b03cc77682951eb11c967ab98c916e219f4830470b871a4052335c58d2ac90a0e1418fd306de3ef225cc2f70c96005c8108613036e0d82141c38106ea45b213acb6716c62c7465e8b5a84131b3413a820908fe1c94335870b08be60643c8820927c21c94bd1827508fe1b34b92844f0cd61b5400b8dcf0e16117c25c98190f4a4edc2cc88190dc6206c41a842704260edc14198df0ace173c2cb84ed2df624e43fd8cff2add1fee4f684cf2ade318c6c587fb181127b65c28b0b170e1fec5904939a02a0bdc49c947d1696316249cd8d91c062d7a141c835084e0854109822327c21acc1db857307b65e941da8357316a2fe44f1901505ee24e414184cf1b0e354a49cd35f1aa62ddc9608b888f4b5e8c3668017103649142b985291272356a392c20908fe09d441a8427042a4f8436686d5002e5c443c1872517060f6c3d289ed05f611748084b83906a0f4c3c7906f076a15cc5e387c50f7e58f495f853c8f4b005c1ed85670f5627b450f94bd178e4e5430c845d0f8a168c1af8d2b2b351c9600b86d50d9a20d4104847f04ea5c443c187250f230bec80a47838f22179a392c3cb041209d41db98b5248a15cc4f793e10f061c949af84cf1b251c963c192450ae627bc23f8835084e088c9f087250e0a354c60281d503ae3cf2392c57306ce5c4435985990fd62f1c29b97690efa1d0c3924783a48a11fc2278835084e088c5c18599178e1e0c3be935f105617c44a78933133a34343d294ab0cfa2e725c1c8350d66538422e8b8316162e3cba58b8c8f0715cc35985990fd62f1c29b97690efa1d5c95182f71dba55a462c98d88e0b453c0798f528507380cc6c420984ea4f8410482fb2ac20a0c2c5d81920290a0e41a8427041209d410b828313de5594a7742838d9a1b54238858a841313ac2638275106a109c109822327c21b5400b86b3076e08243c1828310361b8c50587052f465e942cc85290ace639c1ed8357316a2fe62f7904917f255a49f58d9e97f317bc8d092a500e22fe2620c33118814a9670085eea34338045958ba525822df2824cd1f1c023472141c783041227bc41a8427042e1b54a7782831b1a0bf4611c01304c92fe66118bc125822fe27bacbc71e0534365849433161d1e0e10484eb0946131c13a8835084e084c11193e10d9a1b5400b86b3076e11c42c5881914161c1425a97a30b32173c2cb84ed2df6140c2b998df18aa405417b87831afe33fec558b2916de2e6c9528b108f071b8c68685ef129e1b8c0b38f750f0653349f58b1920911e0e19e833119fe1e0c6744f7582ce2c347ba94cd20930dbc7cc4f759eea0dbc14f8fbe9a1b2d2c9f58b191a19162e41a8427042e085400b94ef0b1615ccc6f89ed06420fea2c5c83518de1544c159395270108262758275106a109c10b821527c21b5400b92450796162c1048a0b2f4658cc29497ef12730e1c80a4209a7c220d42138213042a085c13a92450796162c23884c704460edca77848105064d8419089ef0412150c78142098d6616645e3877d04124dfc2f7894b12725c32104d0490e42599c10498eca09317bc76e8e0116af01c4604472596ae1c94ab4904900e24dfc1478c2d1b922f72392d1a13169082633e82090e49599e19e83311a0546862f78e011b27354c67a8d8b1b26351c06691a096af599c3908edd20922d5c1358b728e432d4c5d486eb0e41599eab48edd16a60ccc5d44eddb21220ac4a78e01133a41f45b847b996522c043dc8b1e864309e413b867100364e546c64283a9de0c8414195e48b1713ac41a86cd0daa005c238857318de154476e94ef272a162c9c0c0231b193b7636a801714165e8cb19875d31110c86bc094ee84eb20d4213821704264f8413a82f927f20c84275958508fe59dcb824275906a109c10b8213002e09d476e847f0aaa599c9c0990d0641599e9fc84c108ba0ad4b1c97a514453b76275870908e25b0c4f7d395050716fc2a1427584ea20d4213821704264f8436686d5002e059c4f7847f1dba34ac14182f7064a0c8440c9666850711fc36a801705960bf43638d172cee15ccb8287992aa21d0c141567788c23b8ca704eddb0e21c2422e89ed0ae527be41a86cd0daa005c275870908e25b0c9ca87ab18de15ca13ad4470daa005c1e58edd04ea13ac23f85552cee27bcc86c2f7202909d69fc94d105ee48fcb6182750b7e47ca76ec3cb106a4914213821704264f8436686d5002e6434275847f2cee15ccbcc83210a925e8c3638edcb21b20d4a688709247e5b0c2b98c6f2729642e9808326b20f03cc76b590587121b82be5d58b2f95623e898851722655c16b82847e85570f7c15556c3a7f2579490a5269ad8a49a4b614a539502294a910d22106fe0dbc8115865a052) (ReplayFast.packedGroup 6 0x3086890837f205d30764868d2a97f34874ab84ba1965a2ca4a1c8b1e829b4cd40a64b9da02a0e945c1cf6f0db12de69069308962f1dac5d096d3162d1e4663d8dd70f2201c45df84cf17812dc65868b7103fa0cb414f8b2b1db12dc658f8b2316522cbc58085a72ee92d86293912e965707540ec8fd48bdb2d9470085ec960f2c1c5b045ed963a17b45b14b07a0e22c1a592cff70e0a2c32518d085051e4542506cc211629282659689ed80e22f0a3e6c33d18811e9659187b9307d1e465928b012e0e2caa2f6c2290be9153ec838fa889732c94580948b16510cb6a2481fd053e5a2a13fc071180108261a8959683a347cc395961483134eecc64414d831251fc994958b102607441e8814d05f60be4a068938829b005c0c4947f03a20f541e893e32b161acc0fd96c504fe036406b80dd029a57ac80a864b097215a4c7c8ee90b4663443928888817f08b405f41d183124ca4407881128fe4f8cac58e6f0412074417d864b05ee4adc0fd96dd2d8a03641fc83db04ca09ec00a93ae83a306241048e6f065a0f6c80a818903a20be405d947f0d660e9424bc613083f121c44441d185fa014495b81fb03a21a9404880d9141a0b2213fc23b256e5b1413f432d84120624a3f958b065a02ec0b397a124690cb60c48e6f03a208e6554901483a34adc0e8420987960624a3f825d2652203c73780170d660edc10482fb0c960bdc1c398c704b207ec70c95470c2627ecc3e97630472155420f944922965eb41968c78883f55348209495065b0ccc6a142398b465124aa69041292a19f4199915a84130f2c0c4947f2b16097449c41d1a652203c17e81fb2d8a1a940489744831709ec80a4189831251341ea83d12b164f8c0c59447097224e20c5c189276a204c407944d07aa562c11c83d12bfe15a40d18561031611fc91f990b03a2175c9f182092a8e192c80a4209ae6a142462f903e831715842b4944d276a203cac582392bfe13ac238818b146207463c893b2831713ac26393e306be1acc2eb818b2a8e12dc3258fc9090e317c6898d2d1a524074622418b8bae4f8c90a97352532317c62841898d6608249f1818b0c960bdc36b97cf0d42287c0c494470c26580c3e695052c12174c8ff972118be55bc6368c00831308240c5864b0dae0bec0c4847f318e07442aa845b0a92153c6958c39083e4eccb95880918be168c3828b8483a3062cc6382090c965f3c0c486d70d42287caa382f705f611fcac586b3076e0cb40e881c3247a07e4c6a88210b3224346958469002209941c395072ad262d4a9a85ed1c022e320e8c64b2f9e1b5c3508a1f0ae6631caa393e32b16125c1e582650022005423481d11219125e17b958b065a631c32597cf0dae1a8450f954705f6005c35983db04b21e94695845f092e00b4c3e98e3316a35046a99535203a2dda3d2c6b3316a35046a9901d19d6358c69c8b7730de3582392d3531839062e0c4847f0316511c385d7112029062e0c4847f04124f8c165870b07961e942aa845b0a9234ac81e8725247a203c0c595852841062eaed85cd03151c960b385d718be1c923d2c70b07a6062423f82092b16005c2b987a5247a08d440990152e22537403393012f7a0be415a805114111e9680a870b07a606242b98513079608249f182cb076e0e9439289e326be48842438131276e1e2c07c98b52a2a51c491c4725a07a5cccc23470b831219ae23f923f2029062e8318d14831308240c483cb07a6062c32582f7318e1b5caa397cf0cd663fc3e6466bab1613ac17b93f90c960994008827b002a0bec9f183630f2a19ac91e8241310d19ae3258265002a4f8c36b86a12f9e551c2b994ef03a30874c7c93ed29b5062e0c484eb04124f8cac5818b288e074422d85552a3240541d2827b0dc25ffa0e8c18b03120f4c275801703a248f4c7081b3046a203c1d383550442541451d82f90ae6057402841d18316511c0c4820927c6562c80a83d307960e9413d86e12c8a00745598f0a831706241e584eb0412562c0e8923d046a2044409870b0316116ca8c92bf076a1c9413d8b712a2219ac90c472581ce5274b61470b83a248f411a818907a6082480a881309d6562c2b9870b05f24fe413d951120a64862385c47109d62dc439297b883a34054104958b03a209ecbe5801b2b2d07460c483a504120f4c1e584eb002e0b2c9fc870929ae0be415a81d108b61554a8c96c302ce141482841d189d64fe415284c70d660edc0e8870b067a4b8c91090588e175aa482c8ee484eb1e94c6441d184ea121c09882c10f1662d45bc9514831313ac263820927c6562c0e8855f0aaa0f6c0c482fb0c960bdcc6383870dae551cbe793f90d425444a77821d31aa50d49f685a30ff60a1c0fe983f187d06262af83db13da155423884eb002e1c2c91e82351022204c51894d103122dc405a80bd146a00b42a8812d31792dc617e95972ae20244a774a3184f209f43808725836a5b0a385c7251a0a09b413e942d0e150746275820927c6562c1db81d107b61ec42b387ab247a30e42eb94bd0dae192c518848725722d7e62f947294632af4c1f8c5f16964dacc0e94d083a3074451882f7070e184a518c2092b1607444f6d447127309e480a481b8ba658520e8d2450ae613ac10493e32b16074491e823502be204c40d82fb0c966354aa394ee9037057c1f291f305f2))) (q (ReplayFast.packedGroup 6 0x20d41e5923d156e15cc5ef87092d865344b08921504d20d3cc158be315021d4a5f1c0c52d7e32b4bce82ed05323b825efc0191c0a0ec4b468add15db0f2c49c4ab78aaa1e5c3f688190e122a1e9bd9014943713ac1d880192d1a2b7470283cb27f224e23f6cab5103d17b63f687eb305e2f1a1d8c0190dba513400c85ed2d1a0ec456e83db0dba059c2b18ab3002e381441a8ab714f64edc2aa8543280e286cb1e8427042a0ed4543827a95bb006473c4ab78c9214ec91d4a87ac2211c4a654a1b89d64dc22f6c019143617b2540cfff05323db250dd44d0db917b699a80190dba62741db8a1b07621acc4f185ec94370064b469419090e0ee41ed8885874a4052404c12d26111e461168bde8ea7016c6008cc3193e54c466345198146324a18fc31f2f1d0f969108c9285ab0b5416b43b1a8c6006600c83b10a32008468983cb046a0f949be82f929520e5491e93e1101e4f8ca8283650a6a636a1f2c0190a32344c01081f9156e14646898019076208d41e583e527c24f8a1d8d335003214640108d1307620bec9bc853503f10ec600c83b10a32008432486d70d4a1a84a8297cf1a2629d417e80bd29521d4c24389e30a6a373c68887911bae2d2a3c8c88522411d4e28c80210762192436b86a505fa52a400c86a12a0a08d468993e32e72087429a81f48e431c0413e4519a6b600621dcc3b906f20ddc1bd8f6687733b7c1bf83811ec90ec69f080188513204463742858ea60ddc1bc904e827f41b482340198a32562c9f18d5d150e192c17b86d70d4204fc9a282650042004400a84210846526c109821710220fe400c8db904f60ee484c413f8a322a1c32586d70d425f3caa382f705f635749f193350596005c1b3988d04b20a141db80211a260f2c1c38a1b027e131c6958d6d1a1a530c22d844f0f220cb45408eec827f4de4289958b04f2192c36b95471aba1acc23b8ab70a562024144813f150231e4518833d0e410a1628c8a870c965f3caa393350842085c14284c718390a1654385190c96551c17d84210426085c36b86a1311a0d9cbe79335050a4de4a3d8d390a26174cc51852b1e6652d414d914e850b2a1c28c864b2a8e0bec2108213042e562c9f180192f9e357499a8017076253bc7748add31c60a1484c43b1950e192c28c958b27c6108410b80190846204410a97cf2a8e357499a838b076209e4a779099050a28c2543c5191aba4cd457680210c9229d436b97cf0d4a0bf4ad09561009203044fe8a8701125f2c486901095db14646ae900c8a334cd428c989c8ea75d3c82247078ea61c1a4fbcaed22c11d4e1bb93968e0f44241c08f9a8a33146401093450a3220d468980210c921c1c4f18753090e1facc4085352756004400a8ceb20291f36094835c8e0f146441a8d13002e008438383d108ee11b423d8d170f9a2d2cc0247cd8c921b343c787cd178e14d44fb85731946173a3e6d4e104e63c0a2f6cd1f1a3620ac2f6977f1c0201c45f147078a32198ea2683da8a334cd41e583d506ce344c01086630ea6146417d82f7070e1c1c9bc45198796146401047538a8620d426398bf1a551c1e29585132f4620d42138217064a150c9ca82cb08ee62fc63882890ea655a409f8c410f9a1ee228cc8350a865e8c9ca87f3280e1b341ca93a92a92008cad0847708f6127cc5f8d2b2e6614648174663879620d43668d13002e008432487eb1e0260e429783950a1a5bec2f387070cc53c0641a83d50d9a005c01086490a6a11b42b98c6f2fa61542331c6632c66405277dc017004600741a995a1069e412caa895969ddb5cfc6ce4ee5a012601a76ec015009a54ba74dd1c52396435499890a0813706c404d4c89aa0a3222701d5d32299375eb438325066e03026e7c0491a722a1c10e821703ea5682592c5670b4611b42b88b25097a34aa6c9c31d2839362e2b394a89adb005cc3e8d6d1a55361e1478f7094371b5cac593e31436624c00c4501804604bc280849e98ab48fc90a8c5489831304b8898f28a333e948a791451e325a5c28c914c9adb28ec505890c9ab73c0407a90c4830331040c04d5381ea3c72543c01708d62a1c2754d4f871263aa6a1d607036a63ba6a0c31b04ed1d4e69c890d1a5643fc8a2914d218a0dbc3a94d3988d63a6a696c1510ff1344ec5180209a1b005c9f195472e5234aa67fc01519d7572c30c95ce903b20742624cc58c7e18f4318905c997b00541b24c7ba66a175a636ca3b0985314628e912e8f93184c1fc87c906c12c4e14390ba836f39d49ba81b72fb5008699a802094bf44bc52f914c960b2c4c1998b0496c71dfca724b5b96c62d9c58e901d16b530fe22d8d2a979f331468f4ba197422c0252dce03309d0d7e52d835e95eb098c1438bce8ccb0d5cc6e414daae25a6a010c66500420532332c14d0c860b2ca2693e128fe20d42138213042a2bd417d82f92b424d843d99323269e198c3329395178e11f4ab298bf1a5630fc1ed8afd1ad930fead083670796098c5938395008a604c149900a95eb20d4a3f93e1029a190c16587b326464d3c3318ac30cca2bd4bcc847d272a2f1cc5f8d2b30c6354c61f8a6703023f8462092010e0a3d4c9868c569883075c0ec8ed2987f4f84a3f8d531a561f14a2682cb2b2e008c61f903d2c3d30fe69583b706ce0f2c83293a90b460e542aa813131810b86261837105c1) (q (ReplayFast.packedGroup 6 0x9e457a939b23da2b345de826b249519960c086cd20d60e2436880171402519c10b8213266a0f2ca34815509ba31d417e86c70b220a0e5418188846f1b34a34906b03020f5400b883d28ce085415493350ae619bc160823715c6062211bc1891b864f3c3b48d9c834b207c33a820c8303069436686d10552005c2b4906b07b6060411b934508f614ac0aa8885140108de0c080170d9a1b4436581a50ad20aa483583db0f1e519c10b8215042620f4a348555046e0be4ab095a127f6125ca0e872d050508de36886cb0f1e51a42aa8563046e1994341872d15d2283c10685d32481199641e847f02aa201c24b86ff0022006c03382650cca565a11bd467042620f4a3485690aaa158c36586d10d6614dcb058ab3092e1a0c3968eaf15d20834c1b82371111125e23f972f02a9060600b86cd0da21b2c0d28569055241ac1ed878f28d2158c35987330f16060417d82f92f8e125a529c6131111060600b86cd0da21b2c0d28569055241ac1ed878f28ce1ccc3c5883d0e5e207c23b84dd098e0edc10b821328d215542b186b314a6060417b861327f629fc44487252dd60cc48df4a7f96b628365068b21162e2e2a1f3c29f22dd06061cc82fd1d86121c3638d1f16be14f42768181160e07f413a80f314fe0f9c3e7905896bf415c4444a538ad215542b181310a6e582c29683b1093a164411b8bcf14a609d2592c0f31da51e2e39a872f08e2529a382c5d3241e503a36ac70508c703e46a9423795061e2a0d2c6cd046e1b540d2946685073abc82d423785061b3423186d50552519c10b82f727f64de49be933528d2175c0b38215042620f41db86b3002e15cc33789df08fe0fe42a48b5f046d0a0e36687330e5e1b541549467042e118c17b93fb26f24df499a94690bae059c00b86d10d960f6c3c7883d0d6611c4a538613046e0a0c6e1876f15c508de2eb8c49046e2d6c19683311875118e36a82a9266a1b34a338215002e0f6c592883d0da215cc3378155100e118c37f93ab08da0044c0c974c8cdf1a0c23a872d285d118e41e89df02aa11fc33786ff08c6062a592c6cd0e661cbc36a82a9266a51a42eb816728ce085c10a80170da21b2c1ed878f107a15cc23b8471294e2bfc2438a0f1892515cc648c6f19bd1b5683586cd855200622c5c51b22a90aa62b386290f660aa436a86290da600849d58011105e4de4c6f858b1032412c80a458b8c520aa43698021002e1b54366878708da4eac0098011266a20bc23b963b295238ec9228f75178e4e54af38b24855331a436886cb0d1a20dc5b89379275611dc00889df0e7e0aa42c54b7198d21b443469467248a38ecc6f8213042e2dc417b937d04ca4fec008801527861f2463b904d02a931de1ae88370d1a15ac2eb857102ce157c39791c718be2b8c3fd832d277d2dc6634868d31be19ac9228c690d1a15c471d9467042e637c2b58629076e131c5b88c7585f25584949901496e3175c0b38c7515c609d45b84c7582ce5294637c29f23f131a63148021295249149a290b505f9312668d8d150b4e3482540d78d2fe90ba618d82e88b4354545df459b9502166c69a85a11a5d311e02d948895ef2bdc53b4a7f94fe3bb2622c0952c2d299616e8a6494430394a5046a980be350230ec61d14410c7e354831e988309446e2434786ea0d1a61fc01127d130d62ac8ee2946710bc51946ed885a1bb260ec20d28892f8e418928c82d701140b54ae584262b920bac05b02e927861ba89e095af106c56b41a7885e069a5efc82f0fe12d160df9346965749e439d4add98d231dc63a4ab78dca1b9c44b4a819a4e34a21a9d729097e0d4c51d4a1d9a8618449b74a1ba2663ea4476910288bf117c63649ef884662dc21041db8c260e1c21181db084127965a297551686133465d470b853e2cacb8e8f408beb1e442fa4577906a3c1a16bc70b08fd0b5616a857705ad0bb64f2829905d927ae0798f4c93cb409c814903320461f94290874b14391e365818b3524962d1a2f6ca1503ed0fa664d8c350b56325a1d8c0132ca10c860ae8151005908de0fe983f188906066238c4929162eda0b0c1812cf1054e3c6875f0aa2203cbe9413f823a154200cc3b100321b749b393350bda628c00c968d2f3e0c841d886dd027e15cca3180c504da11fc4f58a8102a60fa44f294072c85054e53d98a308fe54acbcf836702a6628ca31847f0dba20d4b598ee282a7418c656413f8bda628c00c979f06420ec436e801702c2054c29685372f4604fcac78a1b06ce1b743e98a5e827f0ec400c86dd0bda14dcbd189ef280e057c062968d2f3e0c847028d8d26ba006c0148419027e0f2c11b4a81987e15ca52fca5f205d286e6958a3b12190fa653d952b018a14dcb2b826d0ae627ac1f4845b2c8634ac4f249eb84da15cc22d95ea86434cd400c968d0bda5e7c27586dd076238142388321242a2bb4c4e432188e20064b4685ed2f3e13ac36e83b1096a62741c483cb0ea60c8480a413f827e4b84c5a4753ad861b84b0845eda66a0064b468add0762381453d86dd002e1d4c325933d0db65e5c4f586a3143611fc41a83cb0bda1fca50dd48d29dd1d4e00c8add0762381453d86dd002e1d4c32495ed13d620d41e587f30a6a4eb46448edc8ea70ec400c968d15ba1d4c1e5866a8ea70ec41ca80192d1a2b747028a7b0dba131c23884eb1436) (ReplayFast.packedGroup 6 0x1186057965b02ae20f400b8155100e1bfc32582d687cb1e4c44642ed815e1b720abc0af02ae0314a318157015e5df20abc1570031082602d8b83053e47e464a415788fa11c40ab84e509ba1cbc10486cf0d9220c4057801728ce04dc10b84f105da0f6c5f1878f20de515c5798675264a55f401483e485db13c4a338217026e11f4238815709ca137439782090d9e1b24418801706ce0f2c26584610712125c1764461815e118480a44f1a8ce085c09b81570e5e02bc00b805b09960f6c5f194572971132ea338217044604dc23e847102ae139426e872f04124f8436786c910620edc057801707964054134846102621e3424b854304ea4e542d18555186e301465944978fd614dcb13446190620e5495194c70ce228fc3f693a9003a4a4a104d3e10d9e1b2441880af002e6104a0c83870022004c1e583d531ea519cb21821727f64a4c3c185770ae616fc5e3877d29724bb4104841f96420fa60388bba841308242018b7700e22fd2104ccb3190a329c6558cb7196220acc3c41bd851e421a0abc0af0dba082423e84c709ca137439a872f037a02bc359946728d204dc10b846107b60fa4bcc988b27f60e943528157058e0ec420f43e987b656441f4901504f60e941d5801b0c2630e416243e9ab2250f4014901504f655f4559848707d20622230d467042e51a40de80af2b220f2c160988b27f6624435282c702af1cac0ab42c1ab2224e20dec0af2b221acc00b946728d204dc109821705820bdc0de926d3116415c9f696a50f6e0e5424394d4837b2bb41ed81bd2c52207c1d59014837b415c0de802929a50bdeac886df0d460bda104c0af0dba11f427284dd0e6a1cbc230864b262a07e405786df28321a943509841002657acac8965b28ce0f2c1ea8c39042641a43cb85950aaa2a0c1044461815e192cc2080132bd656441cec01705ef519ca3482131dd10aa6008801d08bd0a0e216842f23b909febc9829b28b108de1988cdc840b01140b441dba9524de417e41a5a6b62a0a0c0c8113135055e2e98282815f0aa405786d30031054e1f995c718e502fe0cf80450332055cbe440afa66a005c36681a50d06283c3968733030202fc9be82f70da20aa43598237262211ec23a86830cee583c835838d070e02bc09b8573102a054a057d06b076e4b4400b85690aaa519ca3492410446085c2cc8705178a1df40578a5b03b631646ad8acd040a22246af8d9d180e35141ef8726840b132cb168bfe83b70cc4a4a40af9742081456680af17362d4c5b78a9f175902be230882b015e4f920d2c181017e0bdc99a81db046e1b340c080bf26fa0bdc15486cb04fe15a4a33906b042e0e341c393fb034a125c278839d0662153c03885a08a9f1b5423b8a1a89e30cb40fe8071066254545ec4497834a1b3405f82f70d660aa40c0937d046e1b2c13f9467042e4fec835838d076e084c111883d0da2005c24b84c7100e4b24337832d1641125e2b484971c8e058451887b91411125e2aa856909ba11dc102853d09da125c25cc70b15e1125e25c8a08834b1b3405f82f70d660aa40c0937d046e1b2c13f9467042e4fec8358387076e088c41e85550ad21b4400b85990ba6281c0aa84c709ba11c410281a51b362224beb8d8919e635cc6af8d9d1a8a1bd40d487bb10462b5a0d2c017034a17ba1cec071176906964a592f1034a35dc6a489db19ed06964a7899d10560e7413481a50efa41f21cec39d00e22f5a1cec94b25e20cc49fb97b2840b08145cd8bab16a62ca45bd8b11175a2e4c3bf817303521eec41184f0840b17bc4a788d1040a11841ce826b169e40745ac439d873a547c6b38b0e88c32da480e8b74873b2e7c6b38b72840b282458f8b01040a2c6a13fd3790bae519c83583d5042e0e349fd820915c631bcc1f42098ae620f41968209098e118c723847f164615245bc420994121e94104827e846f0604c6b86cc841360fc2a7852713d502fe0c086cd002e08dc05f86830e621cb49518a0e817f11842aa8563030208dc1ca86cd0da2005c05f835113e251a40aa84dd08ee199205fc181046e0e5c36683cb107a02fc23b815513be1bfc54340bf8d9a20f436584610aaa060411b83950da2005c05f8155092e201c37f801b2ac2082205fc6cb0d9a11842b18181046e0e5c1e591f30b320e54a338217044620f42b4833f076e1b4415486b3002e131c3978471164e1d5cad08efb141e0bf440b87b70cea0a9413480bf10360e746ce8d9b1046632c6af439d8bde253c4a588d111b20e74469807117f9234e0d483ec873b51041ce839f00e22f9a1cecd3d073a2fea40dc9ed103622260388bbe903764244a788d1073e01c45dc40bf9eae02fc40d8b6f16222eb43938b7a90376424415894f11a20e7c5b498cb16e902fe5948b1f017e2c02365d4690d9919be5458b8a8ccb526440d4461830208dc1ca83970d9a1b2c36882a9002e519c1e583d5266a20f410a8573051219bc23083510eba199444444618da21b2c1448a0f13e211842f398690aa122262b995490aa211c4335478b91a60c62332c46d0aa108de0c086cd0d961b4415480170262519c835946907960f5499a883d0446084c10b83b707120b0411b852d14021994341873308ea3abc5078bc525921e2c17c960f110b2a0c9cd478b85fa0a9469f878b2f3209a4541924d0daa2b349258b0a8f17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8840948c4485ef44dc88388ed1f590b7e86190f914ca44da161cbb3175508e6892915d2206299486341b789720cb20c5d15f2be6449a04fc09f02ae005c29b818b10621fbc508985c8317027c29685370ac6159c2b48555036e08e400b8157107a1cec39e868914020f6c00b8157107a1cf439d868913e20d5c09089d1247a519c109927d031508e60db85690ace027c296847d02ae005c4e482c330e6193c11c8a00858711f40ab89c9107a4f24a6c83db28d25f1c559830730324d3204fc09f0586055cc2d42c3907a48f4161809f02ae06dc2b385690e7627442b1855503172a0c2e9818b2ac25efca0e939a83170edc36a818a8587005c04f81570e761a240db85670ad220f4c288d6b103e27c41ed85630e1a13fc646853d0ebe0d5c161816d018a49fc65c85e70ed632da161c1570e760f6c6b580170d1220f4c28881f13e21d7c1ab86f913a20b0cbdf98568587055c39d883d24de61446b5881f05861b1cb8c830100264f02161c1570e761a24341839c831728345ae409f82ae20f404f847d1dd5027e41e809f2e1e11f40ab809f0ace15a42aa84dd09ca131c0db89c90df220f49e4946b031613b42948caf09e20b0c62982df19521cac54182f685bf5c64ac9801304bd0b0e16192bf26063bc416f828f04c211820c5c53d107a48f441e93c913921becc2e946704264fb4b8c80130036097c0c54323808e099204fd46908fa055c4e486f9107a4f24a6c85670ad206dc00b83db0646193c50c83072ac26064c2b8357013d0c8e0db85690ace0f6c23e883d02ae4f244e494d930ba0c8c17a95a12ac2011ca33981904ca084c10a93828647055c23e89c92e3620f49e485670ad2155427284c7036e1994bf28a830ba614f42768ca9064613c48df833105ed19960ab847d13925c6cc2e84e50cca580c0df8e7f2ee119960ab847d13925c6c37c883d2792617427286651cfe4fc4bb8466582ae0c0a278cb5d00e22f820dbd469107a13c40ab8017036e14b41c486650d1228040ab873c8ccb0e3493893590e6e193cc5389f08cc71dfc5f545a18f2258aa0dbc66302ae06dc27885690ac61a0c3448d6b0e7a616c00b89f10402031438686650e0a1682332c0c506ce0e1c1a8927f0bcd198e27881570e7517bec41879118c1179e65c8c3714aa296465386f3196513c62b484f08aef4c747a844f182ae11f42f381b72efa0f2c0ab847d30ba3bbc1c3838d09ba139426381b728d2272427894670df2080437f821318662cec786857709024bb4a4a8c9d159e32aa2bbd3ed0b410746873807b1ea106de0ab81d108fa005c344857703a206dc23e81570d1211d42b18569070e299c00b8a6d13a251a44be83cb28ce4da437c86fd13e2281c10992c90b42189c24c8a83235906de0ab81d108fa1a2400b81b70aef2744183897d28ce1be4a4089f0836f055c0e8847d0d121a0c23a85630ace15a40db883d24dd06de1c3825914ce005c53698510cee144c1db89d128d225f41e593690df2281c4f88a01036e13fc24c8a830aee0bd42f791ed1d360cc45c88ba1080e2dda2f7d1d12412462453290e88aef566c36a87fb23da09ac5b541d18ac6055c0e885770bcf13c480a4577802e15da2d0d7df03fa107a2bbc38704b661749c389c909e2281c500857721120a3c8ad41d182ae1cec26e85630aaa07422a1c29f2e7507462a182ff0d8e0c1cbc59485072a0bfcc2e938728d227241e595a10dfe0744622941a8a870e1c1c6825b30ba4e1c00b84f10a8614f42a78577a8d2272454184ff13e1153e14f8b128a87281c4e444f1b0ba272441e83cb0dfe4dea265d3350ae5125e76383751e1d081690b820488c30dd483d4323970e2c2c5c5948b171d0bde7d4837522050b5e16b8bca85db0314022987e85af32dc64e953119650826534859082af055c3d981570ae20822160c35f0b990826104847f02ae0f4c91f82f7015e506480a420982ae0b5c05782f70582159c2b587ab105e0f4ca0c82ed280e4f840b38209294a2af45c197a315b508261008adb04110bb6a0c84eb202a2f1c384963285af0bb4160c157015e005c41b84e50e5e0bdca0c82c10d921b3c3c38ef70ace287c3e1946906450b0617b84e502ae02bc2b388370f5630e4397881f2b2250641e982c131220b5c16387ed2c8a1f3c91e83238b460622160c3d328320b0217bc3d702ad0b5e9fd905f0645055e0ab801882eb03d478a4157815e05d4a0c82f702ae005c23086ff0e5a0b5a230c8310e7e1a0c5f1866282eb0bdc00b84cb0d061cb45f194c708ea284433b86cf0d9220c40ab83b7015e51349f093350bce2ba43ab87f328ce125c230877d31ea166410b8253273e5dac7798bc502ea301c5f48bd7181652e4415888682eb03140ba8071174105d6a5c8d0b159a47b4b168b8b1abe05d465944cb85ee1b3c4188157015e005c23f8cd70e7e0b5cc2083870022132a230d2a30f2e384a17bc4f1015e506423087310d06190c00b923d266a519c109854324861a8c17b8ced110913c62308475002e118434187310e5a153c2788157015e15542ac87310c86490c35286a325a2005c91e946705ee084c67685a3297246b2278c6432dea13c4315847515fd153e23087310d0602bc921965b07961d822a1c4610e621cb427880af248513c63528c390756583a153c2a71ffd132e50085492e5d) (ReplayFast.packedGroup 6 0x3942b4826281cb4cd4a34923d102220e480a93e1030624e457a8235043a03940fa881301960f6c0bf8a3901764f2c5398d5d0df661220bfcaf51a5640546a6834f097a5fc40bf434f88ea40520bfd0151a9a12f4aad817e84c708d40c1821d01ca07d491e883928d240546a68813266a1d8423e847b08ea2bd469584bd2ab62de4ab740e5830648f441c946910224cd400b80cb008a054407281a320aa0f6a072c089002e0c8407284eb069d060e91e883928d24f844079335002e032c131821b03060664022815103de0f6c00c89e92736023c05a808d0b2a432c3378a0980e22f2a22fc0cb30520f6a0c1c263247a20e4a349015266a005c065845f07b60e9c0c18187090e4e744f188e188fa2bd222fc19d0195098e91e883928d2405456193e1266a08d41108aef059a06d40f197392736121c52b4125a02a11f40929469266a098c07380db069f34ac57a4263824a48f441c9469202a353499a93e1046a098c03296592196282453988e084c748f441c9469202a353499a801727c202ec05780bd05fe55ecc70834f1476098a092c3d5247a20e4a3490151a9a204c99a801727c208d41938939020e283c5069389015e02f417f957b15de63840c281251a76117c131cd2b213e098c85b87e31761283611a8107247a204c193883928d240546a6933527c20194b2c8a0c941f40546a6838900324894abd82ff141b432c504d6f90832098a503d67f00312366399984485a71d2c08882d282a3005c46c823b0ec2109c41c8151140e035c06c80db13f631040a781231411281e11d81010162078c8e741518476109c41c801711b228344fd810103de05445034a0d8476109c41c93350ec252b2504d37307b5281e3b097090ae527b6296951a93b71d8407e8ae520e905460af80170ec208ec0a88e5d07b5236646c89db008a012c18389ed008a08ec08092b70096004c00894872f1e57a46a6901493db276c02296c504765b742f48109256e139c025804513d73bc4470d487258623824edd487009a1fca46cc9db0ec20f5c46c49db82ba4f840ad8e6f1b5524e623e90148feb0084183415182a2057411d876113f6040457280b10fe923863b09487196e32d45e58cb330924ff23f3c6990561019657c80648f2708eca124753907a4f2219cc31b06710b1e127817d058d1c9e3f386c4858f0b1c16288e117ed1a761ba96bc8973521c0ab42d78da6008211cd715072907ee88282992045070623b8156836f3d8414c8faa83173b8414c8f1e811713143a995b080c7018c0458e1883035e442b9408b8796018c119923d04ba203c04581b321d65ae480a408b80c64cd412e80fd030208cc0e184c72a7a062c1c3933d26165b8417b96d70e4e022c16e828f20e5022e3b0808a83170e5409483650c3224e20c0c79300c751fc031408b993a0b5c1358c8480c7018c1e581b704ba4c2c11d933d070e139ca438427101e022cb6296b92dc2062c0e092ec81174c2c99e87612b8a4be402387ad0c22031c8e4808f01160634a1a8a830ba615542878c5f030208e20dbc0630796097411d809704ee40520d3d817226d025e06c8a3680c7139c03184770796005c994880f106a08ec0fd83070972321c18180d701b20964b37802d2ec661f4541854f036e286a031c0fd01fe0f2c12e947f084e11dc031838705ea184c23880968303175c571854e812f0bd426f84e7012e175c0c0983f15c608e20c0d4870302175c39e94490a422b8a04bd4870a26025c0d387270383553433e9040834f449c88e873d1f3a43dc89490c104921d2c34c81a6812f070404b46758cea47a47f2917921ce10c434e83df13c10706a438180812f144c07f80fd0e7a18f401b844511de23ec38d929304f243ac00e81c10c2e15d404b829f239a556486b471b853e1c6a0c0d49506664102031c0b3002e0e5432782ff0252018c4fa8c452b320184a2e8e75030124b629c816691b3159c0b348d3847a419a356c6ad058917162e287f68f2f08cc0fb814f02b61e5a45bc17f0d8d2236c2496a69067005c419986091131c7cb7848878c92008204ac3a7012a0882442cd7328ca33ca180cda30d76367a126c7e13011018e126812905fe0c0403189f490cb17dcc1f48378e3e5eba40dd739076920562a68fc88ff7521c3f9c0212e8d1fbe3f1915c87e74ec41f947258e4a41623f6c1d31ea11fae14790ae8f9f3cecbea47b98bee28ba3dbc5211fed1e96a7a98268f2f50ac0f2459b8b36608a3c9c0bb1c311e4610e97b118551e3e8e998528f1b20cc3f84783a4fe2cfc014477d802e193cc304761a9360f542b885690eaf51fc6d5473da3761cde14f911a8a87150cc324735a7264692398d5e518a91cbe6c38faa8e5701f4c4c402b8a0a00aa393d0c9220a44d48af8fab0a4e2992385c6990cc91c166d492828df7005c86589fb172e0d54a9e46f5808a3f1a379d7892d8e326a36ac0152fc11b4631e931287df24b493a4067849a019c0164097812e127204ac09507de406cb9c428985121542366c811116d16e61e885b88d9718f433ac6310c6e47f2338c3811fc9118693084608ccb18dc3629287250118febb28037260d06060c0862a8bcf18f4b1043cd97ee07d40d79739079a0d9227fc63f206e18bc81a44f19b364ffc6b944b9ad8a4adc8754461a62218aa1cec63710c90cb60ea85b68603)) (q (ReplayFast.packedGroup 6 0x28455e47ad85964cf41c682f316b2016c1c383671f323b1c7cf874b0f5a011c8d392f91f561834046805b059600dc1478a5d1ee23ea418d96f5059a031a5acc05b071a2d4e7ce82dd1f052d3e1d490ea969b33a459fd6ff129e267441595310f0241f249bc829126d280e885910d222e280cb4a4b3b85163dc2594ca651f0514bea64852f2756004c00a958c96476124a43977a8127024c51d849c960b0304bc580c4960304443a58c248b97172c2e19722944f0e04088874b144d205658e8071176d047602281ef102a2c0408f811d2b4120560f7804514fd07b60f688150599007e00d801e8f7b4b6c9ec41ad8f7a06b255ac4331609000e31e80028deb20ec37a454b901e152a443c6ad28510c7618e940485d3017c174428388620a0a41dd487110d0d4e12883528577005c15d401f803e30fa2f6c0170bd9152e40c8ab48a0f4cd4b2244e1849e53ca070c4e10dfa20ec25e84c30a0e03843aa96cd0a52152cac148d386f6587217ed487060e221c17e473f8e7e070439c404d809a14cc9e84197a90e29ec36e94a9032e234cc244b1fa4ce5cda443d47f110e1b72589c0212a65221ea99947f0d4a1b5e44386d6960f2234ab64ad58a6a37620cbc64914f2282c0cb4a5781ea4542441c10f2b4e2b52339d4d10ce654020a1c039182a074c00581428e0b556c2c0861f2c6e143cb42812689274b2424945c9a8ea4a42258ca310e090a1602c95672a750566a43815720d5027e61b92df1965019606280450186023c29b80170a5a29dc784815902be172429c85550ac6159c04f801930be019204fc09f0961019653b81e903c60bb410f8b4d008a5b2c06183ad050a0ea40324285a6ca204cc578d2b050a324c52b88828b930114b8b8b070b920312584c77f19cd1726238847d0ac6022429c852d0b924d94258881329dd17260af81e901120eb400b8157013e172432784c509d52c1e02280c28b4b16ac2d244c5ab461312582c2492b0d0eb61d68b0501891fbec0d87e50fdd2c16582838d26b52c161d6934295f3449488183df218d21ae0f787f6875b0bd458883b5071a096c1c583ad10d509b629b826c875b2c4c2108617042a0eb2435c3b507160e345888b0705ea0bec04e935b266a4914c4e861313de10842118213101e2be45828b1b163e0f241df8bb917de2c245f6886b17a92c7e58f8bdd162a30b45e18c2910d716ac4354b1f877a01c45b94b1b96365b6c6184b1b87920efc5f94b05a212446495d87e317fa01c45c04af997622c1457c8435301e5672582d56907922c141df833d17dd2c5e8b887e122d90ed658883b5162e4d6c71d83da876b2c4400b8b1b2f8e0bd402280b5247a27a4408880f076a5414a1b4b1b85ea2c44191860d266a4d149ea8b07008a2c5c0f781e303d234b49d1951b27f234ac99a84eb05ce086c14f91ee962f2c44be34b13a6b6108c4f7960910223242588c1a329352c3e882915f14ca4322583d06b03460e34a3497c6960314dc0b24affa952055a57cd1af23361f848cf457f80b635f478e82f122b906b60d6857e95e75b541da80b92db92bc630b860d015e521c36b4aed807a52c2574c1d72ea51e5e70c96c52dba1e5a572d4c5244e07c256bd0f906ea3e7a0bec231002e4f149c480bd02f92b3e25e831f097d2b368fb851f1fc914f623b853c957b18f43bc47ed8fda3f9253cc6a314f106ae9d281aa8eb71f8c20a45c995f602341d3875a8473172c41a823502be1fdc2e497df31b64df411c4abb8536467254fc7492cc52a2eab08306950f156463040ada52e2294433889d11f600ec34b807d091e502c05685752c911a866ca8c7085a31a841684a7f8ec206840cd97c894e70e340b34a6d8a5a4dba37ac2f913020314a7a86dc86b3068437a42b58496096c12c82b506b253ca52cc2150841295625880c494731d840574a3782ae02bc99e4a31a90e02ba50dd3dd015d2866a0c8a1189720082507c5812bc9283631c987a927339bc031486380f622cc43189732ba202b42038b94916b33841bf96e6911b521c23d815690371eec203941e8e0b521cbbe4415aa7e0f7c45a88e708291beeb668023183519be00b92688b7307943fb45958dd65fda170c2e125b1162ea3f80ae88bf0a1c85743639eda0a047bb434fac664da439c432783f2485c1b142e7980201c45c24263902a0882120d80b0889086ec4785210b15047608e90748307184430696232b9505fe38a987a80071d2400580030a364fd4222412588662aea072c5550e09032ea43809e80cb4f840659015266a48f4a348811101e20e45618d4d01ca05fc0c1821f31aa05440d8806524fe086c1ed83b52c7a5414bc780e70249086e10e82e7019506c60578306830748f441c9469202a2b0c0bf80e51a9a204c99a823501960c9c080818307b65cf4912821b044206c49f8959700525be423e847b08ea068c261888c843706641204183830605fca349015247a20e45618811266a08d42dc845f04c5060e11a80e5247a20e4a349015158605fc40880cb030605641ed826304365ee2131caef1035060e11a824118a615a4b9c970282ff0394a34923d1072204c11a817f0202405499a8019060e49fc23e847515ea130c4f2417f8196039480a9469247a20e499a801731aa056c0a7815114760064183927f024b279447040e5819603941e5812481cb) (q (ReplayFast.packedGroup 6 0x1d247648fbb0d8a25dc47b823d2692423c7d9423d871a0e1c3a58513047a4de47d9423d8c121eb41c6863700061f8c1c380a10e963b243628977007a55ca070c38d0142000c3f187ad0c6e08f4070867b1da23fb4c5288f312e6180c38e8fa28cf7038400187e30f5a161e31b86a681c30e3400187e30142038411e87ad0c6e3b347ed8fdd24ca25dc4339556847b0e3411e847d1fe20a7c7d1423d871a028407080030fc61eb431b86970d8a25dc43385871d9a3e7c03e823c8b0f000c3f187ad0d2e161c01e928a8b0f0d9c1c680030f5a02841c38ec90cf611f476c40e180061f8c3d6836701c21d2c2c386970c6e4de42898779132225cc362458786ce0e343d6800301c21d2c3f18fa30c6e4de42898779132225cc30187170e3a3fc423c8fec87eb56dc53240e181420e3400187e30f5a18dc1c38ec91f6e1a5c03e86c512ee219c070423d80623062070c47725423ee2050c38d00061f8c3d6838706ce028407085870c9a60e490992fb0a2608f41fa8fb71f761a5c3a48b708b0f02841c680030fc61eb431b838706ce161c97e86ab1f6e1a9c7d946ab8fc618dc32f8f8d1f121a9eb4f868592ee23dc4cc458781c202841c680030fc61eb431b838706ce1a142c386a7172a197c4bb8fb311ee5a52353cf851f1a19ec7c44685808e0e1c17a92fb2d6232e4307936d298919ee216874b04921f8c31b86972d3e4a6c4ba89670cf61dd232fc7e30c6e1a645ca896f0afb4954461857c8b0f3efc7f88f9507be33f22bec74b2b6510967c985211f11038635987f701420e3400187e30f5a0e1c1b380e10c9a4de428992fb047a0fd47c2869908ee2dc46d0873b30a21d0c34186b087eb1f8c3a58a6516e21a5c7c6423d97021c5c38e823d14ca3ee423c8fbe847b3e3c23c8f9481c31acc3fb87e30c6e32e417a80e1047a0abcc1f8b28855f0ccc19e8cf904ba2e4211ecf851f6e3e6434c8085172a0ccc45882ae81c31f8c35987f71b42521c5c880e11f663e147db8f9906621a12070c7e30d661fdc6d094871722180c4ba89670c6e0d9c3a587790a2660fc5bd833113a233e2050c047071a000c3f186b3011e2d6c9bc893d01421fdc54d983f01c21c746d09487295d03863db8fdc81432d6c49e83f50b0208f4355838716d20e3400187e30c6e0d9c04785812c72556c30f850f003a560c97b86a70c1e185c348874b26f24be413d80bb100612ec0708f831f3e3dc47d083df0cbe0282070d3e10b9a03845d8423da5ee023c02380c10b9e037411e810687eb0e1c5b4808f0b0e0fd449e86ab16b64de41c680030fc61eb41b3857d0d3229941ef93090d6610947fa871d1aca13446b044258c6e1094b26871d2a8a23122bed3790fc61acc7c48f910a3615f46c2493d871a1aac3a58249070e2da45ad93790902000c3f1863706ce0edc5bd8599170629943bc8f89131a10b446189230e0a3e44b268da52b6a54942ba942325ee4b2c49e84b30d2223447c588970cbe359a5c1c38d00062d6c1c38b690d562dec5c1851b17261c147c84b93871a2e0c28d842d011e000c5ad838716d21aac5bd874b04924de4023824b0d322e4caad85810c3e58dcac1850f030a5a14095822097270e3400187e30f5a18dc7d384711fd211f47ff86570e2e4a725c1c38d00062d6c1c38b690d562dec9bc863706ce3e2434c83df08e21c147ec8fdf2caa195c23e8ffe96f74de43f186b30fee2a6c62f983f2ad62dec7c483df1ac92dee290847d16eb0a7c8004a9b8fc63612355cb5b26f20e3400187e30f5a1acc1c38fb316ea2a6c35587f71b091aae1c6838716b64de47d987ad00061f8c5ba8a9b1f325b045b48f850d32091c216808f0b0e1aac3828fba8d570e1c1c680030fc61eb431b836704961d24c048b71131a1c3438b88971f7e194432386ab0f522b0c3154a9b953614843828fbc96eb2da47c293791f66023c023863704962e544b78977108623dc5ba8a9b0a423ef4aad8581055a185c35392f71f6a31b42519501003a58c413d8f7296eb4de4b518fb296b7144c00187ad071a0e1c1b38b6916ea2e045bd8a6516b63e5438e847d1f1d2dee1c683870006144c5b48b7517021eb47c28fbf0d322e0c23d8b7a97071c7423e8fb896eb0e1c5b4851300060e345ba8b8196523e625bdd2371f652dd61c38b690a260e3400187e30f5a0d9c38b8b5b1f0a1a64c4a8b7112ee1d2447b8fbb0a5626ac7d94b5b8a261f8c31b874b0ef226444b9860280070e340018b5a96e318dca36877896d30bd4357964b2989000e001838d0f5a4bf47ce8f870d3211ec7e5803715962d7e23e8fce95971c745064349853e3f5203dc42f1595000e1c6800316be3f2a001c38d1d96000c7c3807b0f5a18dc7ce80f3115d000e1c68ecb16be3f2c1a48f9d071a0e1c7d887ad0c6e0d9c079800318ae3f32001c0f30e9600c452e8fd3054a18dc24086af013206b4b488fd1000622ba5afc38d009e19343d68ecb00623e740798b691f9a11347e986b30fee1f847658f9d01e62e445af8108889b14d42264b698c6e50c438e87171f9e11e47ea4b5f88f22d6e7ea8b59853e3e721a4c38d1d9600c41c38fb10e96382470587ad0c6e0d9c52e899911de23e446188690692002c08a8005022e516c07680f1284d1eb61c6805b0f5a3e72449c779277a26aa050c249085a182c44989670216) (ReplayFast.packedGroup 6 0x13ac06583d50ae50fae1c3916f053e43da188c30b070e0d14001838d0fee0c4458b916d0a4a0faa188c30b068a1fdc1c38003071a14448ca87e306224de46c2852722e914461a287f700060e3429287e507d73614188c4c70a7a13b42b385630ad215546d18d9d181a522c6c7430b870e000c188834506ce0fac185916f22d22c5c2f9430b870e000c18883450fee0d9c1f583b70616144484786370dee464c405918e8def0e1c0018311068a1fdc1b383eb076e0c2c288908f0dee0a7c88146f7870e0d9c001834506220fac3f186370be6202c8c345f3868a1fdc38a873b1b4114468ba917722c645cc29287e50e2a36840658d84861718dc2889193061645ba288c527008218dc22288f512ce14448b48b170ded144629380410c6e111447a89670fc60c2c37b918887d7465c8b891950c6200cc0eb96612322423c288917886230c441c397e7178e45da188c3870006149c1a2863d00820d9c94088ef11f223d4491887f12ce0c441f585290be6465c14f91068be71cec29385f32316486c6c046f78e2a2b4a2f9c29f173e36021f5d18f053e4402188c11330122ae493d87d30aea17ca156c5292d6a008c156430b8fc61dec02085272fda23d44b38abd0c120c2c41487450e8e23cc4b988b105ba23e443f81c7128a23a40eb98b3154e16dc18887150e22398cadc4311adfe5d74209407f91da2abc11288c30d3a06a4551874b022209242938041085a0c441f58699112e01544d1865311a9015602a807f10810c463c0841b02e204441248041085a237446f88db11a2267410889632cbe5c9c06886530e1e1a4c18886f6935f06a4a718891319626bc56c805504212f3e29f85492a764602288c527154a042c3f280e130d61d0c2ba8bcf0a212f5607a8d32979f15542874bc7853e43e25dfc1d3053e3c725dcc71501ea50c2471c8e30d392ede165933c976b230c34e4bb385e61a5c03e932128ea30525d8c715174360ecaf14b9f8e2a43fa569cad32cb91eb629387ac97370a7c8924b939726075c0e98f5a97273d0c0ea91d897071f8c3a58779131a264446189730d3a100c3014b81a25a3c54218807d0d2e3044035c87f10d20504007806b014d2dfe8b881d31e5d2dee17988b0953b07540eb80331e723d0c54e8f2296b7475c3f1920a96531f841694a9b9536075c0ea8f40953759c48eb43ef82260fba54cc74b27b528de7e281d3271907c611a81f09347491c4d1972692f318dc31e91bc92bb5fdc402962c8eb7479486d875b1e8924f67a481d3236922c63f186371531200e0d7858d28de48ba235c46b0c1219923fdc1d3007204443a583df263e05223f9ca650f6f289c8f447ad8c7a04443a595be85bf0b7c88d46b78d6e2b1c44b46b18e961402353c2fb08c1179e3fd81568a03179c2204461821202ba1fac5812fca1bea070c63107e9000e1c6800301c20d14801829f1f590fd63f2852111250d1651b94870fe64df49ee42a985ea3cda070c47d01c2000c1c682a908f63f941fa815685530e3400180e1111a11ec7f240e1871a000c31e847d08ea1ecc3238677070e092c07082a90e1a521c341888d1f823f5c7f58ffb1db6266402c92fd11de23c47d684611f2e230c48c80f907be0d14939828709b25a745bf42a9887a1ecc323938f0a02055c15445018f66191c9c7847d087a0aa41fac64700425aaa070c43d013a0384084815681c310f43d98ffb01ea03849c782a99f0208f61438fac81c31ecc050d487019604143d740038c6e1eb400187e305520fd401e80a12fd2180a050c0a105520e341b380030fc608f41fa846b007a03843d686372516110c348869911ea259c3ba85010cfa3e52280c43d071a026421287171ffe5a44b3e4425a55660fa050c0a10e1a0e34154836700061f8c11e83f5007a03843d686370c8e4a2c221869911de23d442189670eea1e64347938f0cce11f47c78f790cf63f9a050c2a907ea00f431b84430e3a1c341b3838d00061f8c11e82a907ea00f405087ad0c6e0e1c47788f511e6210c4b3897310c61dd436287990c0a1404154838d06ce000c3f1823d07ea11ac28d8513087a03843238ac30d1e4e3c33386a7084a3e2c7c8805908ae14fcac146a79f423dc433dd6ed0d8d140638e8715087a57ca235c6370ef24ef49a443f5871a0e1c0508ec900061eb41b383f50cbe3b121fac38d070e028476482a9087a08f407080030fc61eb4af28ec707ea3f1429085811dad0fd62ba86370d660d9c3bc898d1322248c4b995b51daa160476b87f7055e26e2154c23d01c202841c680030fc60e1c1b382a91d9a3b241fa8ec50a0211ac36393791d9e128c23c851300b2257476c450185520e340508ecd00060e1c76483f50cf63b12154c50108ee0384280804f0c9a11341c6847b055203d4aec42a98d661fdc050838d03f2000c3f181092f760aa2280c38d0a023f8c14f8f9e8a030e3433b823d00061f8c3d6838706ce11f47d986371fba14043ba86a71f3d1aae9ae8a410dc23dea353c0f50e3a180c4b7897712f2230c433891f0ce6001426c82872d3a59a233dc10301c119ce07a803110ba21a40398007254114064c889730c061c747cf42a9a0020a7c7d441038d5e4de40278387071a092c04c86c72bca56c4b3786730e120aa4a80810300ce5bd4280423d81420e3400187e30f5a18dc1c386090e96)))) (q (q (ReplayFast.packedGroup 6 0x1bc423e86f108a6070c001803302660444124836701423cf402385110e164de423780010a2647040758147085e0164060887500ea2102385c13300062abc8da451181f604cc0018367027611ec03f91b4814303ec37884530266000c1b380a10e3a144438e873c814303ec3788453000604cc1b380a101f21c2c39ecaaf203d1c2e07c8511827601fc80f40a186ce000c09984530de203ec288813b00fe11ec3788647014114461b380030266114c37884750002070c5578f390a2246c4023896d223646cc143808f21360304334805384761ef2000c03302224de42378513028e000443b88c910ae2a8c039839900a6621484e46f18de21c2cbf38727068a1fdc39d878f17361f846d04727868a1fdc8eb87e10e761e3c6d0470b88ee1bc600186f10a4e1cf2378c453038604cc00183670e7a17ce3a5803314ba17cc280807f0fa639f42ad8e7b0bee5db22f9c0fb00fd144679c83ed21a501fe31b874b0066140494097fd0fba1f54477807f11e1114e38586f108a61a64288863702661d2c0018033022209241a283670e4e202cb1782d30a2614949bc91bb0be646e2405c36700060d14099803308a61a64378870b0e4e144431b874b022209243f0846d237646e4405851f0be746dc2a482ad236652fc2f9909a9017000c019813306ce4f6c1cc8747a47e4d52393c6370e960444124847f26f25f9c28982d302921f845ad88750e4e554c8e2470b88f61c2a393c42f086629348e2852f23851c2e32386f10a2202861a287b3236a446c07c8287213602849c746f781961eba378c47d08ee144439e465b8cae3ad22f9c431010a4d8a288c13311da000a229c133000623b431b8003006604cc088836708a60b4c0a487e110ea230c34e83dd0a2217cc12397e71e7d17cebf390d48a233ce412390d288a7000c1c685130a4a147c9bc94c11e72434c8db92fb1fde0fb417a860f0c22114a22bc4752375114e82181ec88270104293850087db011c17a95228617181433f42a98072074c169424785524bea099c30b08f604ca000c03310fa216c0004133848e0e1c87c8133048e0e1c1858647050e42443d9938e8267091c1c391630266521c1858345020a1f8c23e90f922e603e45c8424780060e1c099830b06ce0edc12383ed08ea396472d8527006618dc22288ef108619dc8b2805908a654e437886070cba5ff4add850087db000c1c38527006604cc31b844511de248c1238a6111e625cc47a896710860c2c1b387e30ef614043cc86090c0e0fb4a9c917d16f63c948d382cb28765a7c393870d22f645fc6a6955a87db11d41854247861611d412343eb819613aa123c5df0a7e0e1c0018527006604cc31b844511ea259c1858367076e091c1f587e3250a075c0e9877b0efe0fb41b383870006149c2808743026618dc22288f312e60c2c23e91891e4e461c29491a72b060b2cb4f918287db1f8c28087470c6e1114479897311ea259c33b8ad311621c6438882cb2b72469c6f243eb848e070c2ef83870006149c01981330c6e111447a896711de248c421830b0cee0d141b383b71cb2459402c83eb22d6044c55c9809153e15042ba87d3162e1f743ea85d32b7217dc32d9169095211521f5c3870006149c01981330c6e111447c8869087a0c2c1a2836707d62a74791916d08fa45a44ee898522ce283c86643eb86160e1c001803307d604ca123c53f000600cc099830b0cee0d9c1db83ed070e000c29381330c6e0d9c553818f279a042c0058033088a23e443f927b06160d141c687b3048e0fae8d392fd0596433487b8699159611f48b44247a2d618dc22288f910d23c8cb0d824707d614a49b5850b0ae65a2456143ed8c6e149c9e6810f154e111447c887f24f623a43f1877b0a021dfc5e686090e8e24c449788db13364694a1d82dd07da104a1f5cc3707d61f8c17985011e521d0c99f43eba2d614a462d42478fee07e461b824722da0bcc79542478fc2319a099c30b0cee0e1c1a28003071a0d9c1db91711cca399c019847b08ea1ecc8bc91810c7a149c222805911de210c12384570a7e04cc0238b7f0a221fdc8ca81f906231f9463342478a4e181c32e865b2ffa140441187d72b7104ce1a2838706ce000c1859171006611ec8bc84752302016498282cb07d64654293863d088a23e4477884324aa10b43d986470a22070c5bf92fd21a2441c12385f3001e042c0898133232218fc29483312d6a0c422f9c075010a03048c294872aee1a3a288c527006618f422288f910fe49ec9e68aa72322042c0c7852926d615cc56185fb28cd0fae293863d088a23e447487e503ae105a188c98723090c2e1c3834500060d9c185831107d6465cbf391790c62149c4d588ef124623e443f88f512ce14448c88843006617dc2948bcf0be6042c9b587432ffa14043cc87d30ae6175c0c797b68be74f349c581c3031e28bc3d885728a2300cc0898ab924f660242ba81c30fa617dc2e943eb86225f9c1c383eb0fc60c2c1a28003071a0d9c28891770a4e1bdc3cc80630be63cb4179846a8be745dc3f18fef0be6433a37bc77b22ed17ce16e870a8a7b14a43824511870e2f1c00183eb0fc60c4418583670ef61e6429e85f70a2114f61858345071a018a288c3eb00060d9c31b87e3053e1dec3cc830b070e000c2938033088a23bc421847121f654ecaea853f0946) (q (ReplayFast.packedGroup 6 0x16042e787150bee24f2188cf050aee289a011c7e3006604440e982f324660aa420a8a970a26149487090e300462ecc86e40238e9609242c082ad0eb60c4429f96b50a12008c30f849e8623195c21782852a7601d447e8899093d0ab62a482ac838b00043f1834502061b2c0998003071a0d9c0e282a90622579414f96be8623040c0e280010fc604cc00181d3152e0bcc019811104920d9c14f8b80861725bcc4a41c580020d1408186cb02661d2c0018249071a0d9c1db81c50a4a149c7e28f4d141e3d1c21886970616226c4b98311068a5d9a188d8950e2e3c52185c6570cb23d1477c81cb8a9211c4a5f41c58fc61d2c019811104920b4c580877911263f840c8898d132237bc6f688c312e62a8c34e83e3080607147a58a0f1e8e10c434b9895112e1c4c55b86550cb2575a0e2c9230e9609242198ab92a4a15d4af28f470d2e625444b8713156e196430a41038002000c019813306ce4de428981030c6e1f8c16981d72fce2efc54d41038002000c1a2838d2fce1fdc5c981f906220004099800326f2144c019836702220d14bf38b93029221d4461869d07be1934027983508ee482c8788103053e36fa0b0d64b26b90286a438d4d3062046c24e406b84025034961405583a6578a000c367000604cc02a834512f202840b083ef237611d41b380030266000402a834512f202840b091b100d60fbc8dd81c5006604441c381cb2b621b1c23e950083970164217809d2fc6434c56c88612bc60c2a035c367000604cc0008055068a25e4050816107de46ec0e28033022209248d9843100fa01ac487848d039646c4252830b88fa46d20e5c05506ce000c099834512f202840b083ef08ad071602a8367000604cc000834512f202840b0874b0066044412481cb073a04ec3bc898d132a230c4338aa30d3a0e641ee81c5237611d423e91b1236a10bc02c89851082434c03e91b32ae258d436341c583960d1402a897902661d2c1b38003073a04ec3bc899112e6263c4238995123e219c4c68001014205840c881d5038a114c8da871508761af43cf830a88a7210c1b380030266000402a834512f202840b080330222114c8d98471236210bc02c95d515b2128c36390d288a70d9c001813300aa0d144bc80a102c21d2c12484310d2e196c44b439d839601541b38003026600041a28979014205840ea91b9038602740198387071a2c042898a37073a114c3dc85f7101e204c3d885d70b9e134403186e10b0213ac8d994ef0946493c10b821f01ce0b2c59b97e288a746ec4bc91b501ea5fe414790d308fe426c50797110a925c121cec38d00060154000809d068a25e41b38033039604cc5808a37014205840ea91b90222092423a91b1085e016423e91b501ea01ccbfc885521a62104507807d2365072e02a8367000604cc000834512f202840b081d52372070c04e80330fa6072c229893d0bee0e72229c00101ea0d9c001813300aa0d144bc80a102c20fbc8dd81cb0fa607548dc81c300660444124839d08ea17ac8d8842f00b201cc42a885910822b6448d807d21a6134cc4f91b287df01541b3800302660d144bc80a102c21cda1cec5d70ba6144c294857507de46da0e5c0a10fba1f4c02a8367000604cc000834512f205840ea91b9038a070c04e838d032204ec1ce8861122e2634a898799039646ec21d893d00c617dc2eb85d30a520fac2ba91b7094656d449288fd2baa3ad221dce7101ea1c544c284d909aa434c93b84a3094e1b1c8d941cb800604ec1a2805512f20d9c099839d131a544c48b8001014205840c887d50fba1f4c0ea91b9038a072c0e18e730066044412486770c8e11d48d8842f00b211f48da843b120a232c0078aa300ee268a21dc0f51ce239cc21d85eb0ac615642698d7b095612a4bee443b8cee1e6473985d70ba614a40658575236e4e3c495909b134612acb18439d80aa0d9c0018133068a25e4050816102760e1c1c6839d08a64bd423a87b31b0611f40658563236a60c49af811b0875114e001813311862a8c1cc884301421f543ee836700aa0d144bc81610e9609241db828f213648fc8d8842f2a76195c44b86930c290e76001813311862a8c1cc805506ce00041a28979014205843ea87dd038a072c739874b00660444124839d2376114c3a391b088a7210c21795d50cae034444b869311a90e76001813311862a8c3c0805506ce0d144bc80a102c21f543ee8e711ce61d2c12483b70cee11d44d695b923621a4c03d41618222149c9e681c30be5028602a800102660d140018367237a264c8de8527085a3a0c74289790e9600cc088928124524f34477819303225ff428088c3104626bc34e405580020274001813302220d141b393790a260154bf38477172647545db8bd480ab11dc31b93790a26000404e8003006604cc1c6836700aa5f9c0b08b2923a10156bf3800300020d9c07a864d009e0324165839d08f62e6c3934001868a000402a9129053e11ec8ed4055868a00047a18e831d0a04cc3a58003006604441248367237a25e421685270142476c44989ab11da2abcbfe882311de070c0c981910f36230c1f6869d2c0243640d4805513161a6c32986ec81430d1400091bd1e863a14099800306ce19dc97e90d90a4e10b43a58033022209244768aaf25025ff4280819311de208c461805515461a740d489a28003) (ReplayFast.packedGroup 6 0x1c3433b879910521a3c070866701422adc2198090810b0d9c00181330002008c32380810e1a003431b87e30066052433b874b022209241db92850ef21dd428985270f3220a49bc868f1a9a4e3c32886670122038423e80c7010a1a4c38886e9216228cc8ef40c78c6e0f8c34a89e0810b024431b874b04920284b3488c70c161a5c063808481c311f44e640c780b2092405096691192240c42784552a7201d4251877f093a3a24adc40a188365ab2048c42f0862021604890da801b1f8c31b874b05ba0f7c34c869d0afa23144c688b30eea1f9c3cc800d0d1e19444f04081800204cc1b3808105ba1a642be830a81030d9c001813300021f8c3a5808308260202041c47b004502060018001010a02040e982f3010502468f191dd141e4782041c36700021f8c20b88e712ea180a040c02306ce0e340018133000218dc3f192fd08ea00cc0a48111068a0edc7a68def1bda3d14048805903860b4c2898fc501423d1c34b80c70282064c0c8808112de5d9c35f4081885e1d2c088824911862104040889700f62a8c04188710cba5cb2063c6370e96092443a8879118601ec4b98aa31df21afc1cc82cb273d024601192fd00021f8c31b86470266000c0198345071a0d9c0488513018d02463f1863700660d9c23e8091018f2e0c16940918fc6147c063809118ce04ec1ea8c0c818f28dc80291eb05e62e82048c6cd2e3602449ca85ce81235c6c2fd85f90b761e3441993d70f821f1433480912f320b22042c367000604cc019800102921f8c31b834521c60214782923317660aa487090dd0a26160405085cf0baa17e4b8d86cd0df502861c6880303e102161b38003026600cc000814921c61f8c011874b022209241a291a70596021428984750f6602849f080bb018e11f486f40c7a18603e43d740a1a1b6016421790c30fc6191c019847d21be03e40508073050e04ec83b938f290e041459740a1a34e0b2c023885510b221044b98075312a03040509250810b18dc3bc8b71131a1a449288923038d008e099874b0002000c01983670046021431b87e3018e0524070841302f2040c1698779038626341f688c31246438c34e8403038a2dc43489251038f4b2c04796910aea2afc87041c58e2e430a0bcc7e30c6e1d2c16e83df0d321a742be88c512de263445986bf0eea1f9c33c800d13c1040e08180c700060d9c099874b000202143f180e108260a7c86141038006147c28980c706ce04cc3a58001010a1f8c070841300460e1c1c683ed1fde091c17a92fb046606cc64784390c1a533c06d828f059a07b4b7a90a881c3040c07041498fc618dc29281d705a5040e00080850fc604cc3a5800306ce104a070c0c700020214099800306ce038489a869d118a23943f1805b082103860638023000204cc1ee83df048e4392063c001010a1f8c31b802302661d2c0018033070e0d9c326937925f6144c53282d30ef2075c4c688c30d3a031cbf390ee818f5f9c14f8af8810b008c0238001000600cc0998345010a193497d80c707be43cc318983501c2598487640c7810a4de428981330002000c0198111068a0d9c34e88c910fa05240eb80c701c35f9c14f915c818f5f9c90540858266000c04280c72b561a72063c1330e96000400183670826101c4764085868a1b2c01181330e960924001838d23fa05e434e88c9118e03847988acd010a031c04782ad2d2247943488657085e182a063c003006604cc0888249068a47a4218884f00ae016485781cb23c902161c68345159a000c7988513026605e434e88c91206003403a80c703ce02148f286572baa278434884852ab647a2042c345070e0ab42a491e913b202141fb8102818f011c04e80c681c3000c099802302f21a7446188c910fa0d148fe86cb008e0274000803302220d9c070814900ea070c063c0c7053e496a0bcc00102660d141ee83df0207091c87340e19d2e3a54023809d0e9600cc0888875131a05240a381c72b7a1de4a8981c3039a064434e87d70fbe103c3cd83ed118a439c45987f305560ac4a0186ef061a496a011c1330e9600040018033022209241a2836702061b2c01180e103a607148fe81790ff60524873887510860a148f2842f00b2195caea96c9112e128c24286c723d10a16001800103a600cc1b3813315320e641a2923f0fd505e61a2802306ce000c099800102061b2c0e280e103a600cc0888249070e0e347988acd03a205e48f282ad0a9247a4188843123e252fc07a90af014e015cb06417986ce1b2c07081c51e622b340e8851f23fa3a5c74a81d300660444124842f00b20a144278845109614fc46488fd10f60c44551869d2baa05048f8897102f20f8425581932c4907460e8807d141e47a2188c513159a3cc42fb847123ca47f40e9803306ce276418880630ae6063cbd5814109a221d427588432b490c468fe85f708e2479432b83cf0f621eac50f8a2f07ea1e9433a831d0fd5071607081d30222149c9e640e18e9600cc0888f5d1ea2149c07093cd088a104c0e688ef0fbe22445da402380021f8c1a281030d9604cc001838d06ce008c0e281d305e60aa420a8bb3152e47d48fc90e5141e479a0e2c7e30e96104c7a7402380021f8c1a281030d9604cc3a58003071a0d9c0e2802308263c142bb831114ca0f7c34c857d1e8e144c2928fc511c625bc7a681c3312a))) (q (ReplayFast.packedGroup 6 0x4cc040814301e60a6c84c81631efe000404e843d00b61c6c0e9838102f642f4a0c80210106521c58e417b870205a63f1846a82c7000401e805b0496012cb059315217a183c9a488f911ea23cc434896712e602acaf081c321661c6c5bd81d906de153c84a966d0242024c3a04143826602a480a829b053e0a1c84c80010a4e3dfc025851b03da42e2040c1330102144c054901505363bf414f8287213200040b485271efd04ce054901505360a7c1439099039642b2040c0a900b6405414d8efd053e0a1c84c937d008e428c00090bd04be2b0483c87e314ca1a6484a80810cca3dfa054d015047a42640009345269606f412380a91e3e5504560934322be4bb486482cb0d322c3c3f180810cca1cba054c247202a08f484c8001268a02a450c915e81534bb4123908b00ae394c72a9015047a42640009345269606f401b863905e64d2447788f911ea23cc454887f10d2259c4b9886302861cbc025944b0c221f8c5bd93210c060dbc30286090d261a5488287732dc60484414839904de02a407a9256815321a40558005026602a40e181c9039e22fc45e807702c60844406818f0efe05ea0a1c14303a62ab2123d015047a42640009345269606f41478633135623d4479896712e6091c39798732c160b2c84692ed0fc64c8430186090cfa1dca123d015047a42640009345269606f44d588f312e60a3c1238ef52a822b049a1908d25da41cc16587e307021a643bd867d3129091e80a823d213200049a2934b037a4bb44d588f910d218cc01b838103a62a94553800b2c7d06f60de85270e5d06f680a823d21320004025851b03da06f211ec2a10516422a0dec1bd22ad087e179932083db068c4f641db83d255c45fc831b15ce1fe20e8c83b28a10736000818304c905a602283ad0ec2071c0b4816703d22b9a0d8c1b10729065ea808a41159d04be0978fcb16b2065a097cf9d06922d7c0978fd7006e07347ce8acb0d2e3f3434c8f8701f218e44cc88f112321c74c5041cd80b63e720cbc47b1fa904be097985503a104be7ce8349025e3f3c0cb84791f95065e0978fcf0e6610f458980ae825f04bc2638f9d015e521c0108fc305223d9c17d8108825f02bc097883b0a6a076a097cf9d00b6005c7e9812f1f9e073432481d1290e4e44084928f2952065c2c58af114ea30742b18a8283a304bc7e78f9d015e016c07c8b38839b3e742f3829b1f85072e0009344825f11dc2f3847d1faa0a847e1402b8002011c9e081c7049627ec06c80dd01fa087c10e8761268609949a280bb0c1a183cbea81cb08fe38ac23485490aaa00ac2af8c35025e168c1ed87f706aa1c948e841cb842e1ef406c80dd290e11fc71584690a921554153959e838f085c21080010496011c4fd812101fa035c10b987304ca18343de87611cde4ca41ed881115e50716000934283270b2c0c99343000259ea0d8c0010721064e16580db01ae521c865831f20861ab40c982cb2196036c06c80d72bd240520c9c7a71a9905e637f96d882931934909414185fa06c2099d575015201dc18a4103832a234a070c00102d903469a282d72831031e51d84be814b3c8407a9152810b0e0404240a1834624b2048c323060502061da876101765822011c00323fa0a7c89b400380024d14bdf80810006299c01181f923f646f43fb8671010b1f946264023810200049a291bd2f7e3d44011800302da0b2c9e0802f0022299c338913701e60a1c85798852bfa0e648bc8aa315322324566886703a20292041ce1931aa51a46aa8b4a810300049e08011002a0204675808322520a1c852408380025efc9e0816d0596000c0118011002a0204675863d0a4e0e049e6800b15da3bfc1438f20810300043d993c10022191c04180812839020e000802300064d1453382f711da0a1c84b40238002299c32393c10022008c7c0941d0f6602069c7802788fa2742011ca670479000e00097bf14ce000c76d802301e63eb2011ca6700063eb401182871f01008e5338003004611d47f5402394ce000c0118f97000205b49e08011283a364cafe802710e64d14bdf8edb1fae3f940e182cb089e02043638ff300fa18f44574081a42a57949ca872480470004bdf816d054a0c0a001c7b300025efc9a2864701024e3c23e948703862e4c001800d0045020600097bf00060a1c9dc90a48047032c0828b0d0ada175a006c0f301f23d52001d12903a63c82000c00108fa008a000c081001a008c1a2800308f647c407c87b308be00043e980230c8e4e3ca4386f6800711ec89b400181060d14040800d226e00040118647226e117c1eb938e800302040068023000204cc1a28003071a0d9ca43808501224bf47a880f30196041434687ae8123439c1ef88e305960b6c8d38576810b070c3f6804725fa469c06090e70596023c3db40818002000c019813306ce0156293863d2b810036099874b0002000c1b387e30106104c0998001000602144c688c30d3a0f8c1f08aa308362654433887d10860d9c011864701021c340068637006605243a5811104920edc050809108ea1ecc23e868f271e194406386b700aa3d2449e90b123be429c5d9814108aa10bc1cd819301a2245202ac71d00aa3c52063d2fd21be1c748614091810a26341b3800302660004011864701021c340068637006605243a58249156e10cc23a80908143) (q (ReplayFast.packedGroup 6 0x12dc1044237873e208c9334083a42a020a115d7110041086640291a483270424a4386dd020f064c08341e1847639740f08756842351fca43883b19a21b5c7fe420180b61aec9f541e184ba33c20efd03906e629420e7c61f2abd06f600094188357170c50341a983c64a9c0f4806082c72b74a9082191b7a16ac6dd41558b5608a4a2792eb03bd050e525875481ef0a6c59d40e9aafe03a481d40f380b640d4177915e813f1a9441d80af0dbd02562b38c5a80d708c46fa4063812a526c04a80f300c6027cac7806b256e097496e847d1582403204fc09f0286025423e8aba813f025403189ef00c64b7404a814301ee03cc55d809f13f234aa04fc0f7012a4d6c0319447313a0a940a1809f259a0f248cc414382c6025407980632a6662749ad944702aa050c203841e82c7025407995332b1d03de99c809581e6018c04a825d07960f5407b9335050e03cc04f8163067a19f4585969d1715058e5ab8b8c812b03cc04f879900c6016c0f083db02c6036c11d81ab0352073c0358ca7012a6384c7a93350379073e0d581a9013e018c0b1944728fe34443b58d648357058c04f80f31a3a51fc3b58da08353058c02d8201035251fc65c41a98402027c41483dd03c2018c0b192dd098e4adc11d80db0f320f6c00b947f2ea202e405981cf181a34843928c6713d227d40d58139035217946ce8a83111d080604f83dd03c2018c0b192b7013a08ec96e80db0f320f6c00b805b0fa608046499751017202cc0e78725188627a44fa85e51a3250242738d1a84031dac04f41cf847654a4a6b41ab80c65bcc0b1c09f0f3207841ed80f300c6563cb4c944702aa073c5c6882902c6018c00b9335106a4f845c5842716424b0410981ab17122e143e197a50b7e0f945119336839f03cc0e781e181e6027c3b0944d2d32058e3b5814282ab358419e8b7682872e4419e8da081ef351c19e8b6a81e741ac41e80630dfe521c39f888d107a018c23e92b0813f03cc04f81550d1a03ccaff814301ee018cac79447248a38ec100833d18c634746b09883042105560a180f701e6027c5c8833d0d1a36820a1c0f3013e1eccc3a40f7a8fe03cc04f806301ee563c0a180af2e35050ec4e80170d161ea207bc0170dfe1a1a079c09f00c6016c65b80f327c2058c63294870dfe1b4ca2a8d63026e3ac4c4e8c0b01ee347cc6b80011516621207bd3e106ce0ffc09c812f2f8e4f5418340f380b632dc03181431b46016c65b8063171e0cf46cf9335107a04dca2394691b365eb46b18c650bde209c07984c701ee5f4495840f398ca358c6d18ac7158a4fcca29409f80c6016c04f80f3196e368c0f08b8f067a367c37f81550ea64cd4a239469098e1acc6cd8d63103631920f0c0f300b632dc04f80630287036cba892dd04ba511c2638dab1a3e4fcc2b18d9a81e7027c03181430ec208ac11b856b0ace0784079825d02cd03ce2eb806301e6318462d93cf16ea097424140f38bae03cc5ba8ae3279e28b20f0c76100c630345dd8c0725ba097495b9447098e04cc392809d03c103ce031825d01e508de04f8143045615ac0de422b846639720dec76100c6016c65c8bcb186e32cc96e825d256e131c649809d0c45050e0a18063037a57fc71d9447248a080419e8da11812318c6b08d1d0456084610885ad0b5636042b28d98842357fc60481392f6a539c1088d46840357fc5c88b0b16422ddc5ae988302721dc45c282012f6a539c5b58211867e4b5a100c5ab0aca2e2a0dec14300c602bc0bb414380b62ce4aff8a08813f005c02d8143037a521c41887390da61b243678b39196e1e1c77b933527c24e54bad80c5013e506413a41bd8286018c0b1882f28fe4f84aff958f28aa4914c6f8adb037a073e19e8b56837b2ddc5ae8b2116d60ffc1a083e68287018c37f814302c7367c19e947f171d050e100858b10322f7a031c1bd0286018c3698eef02c6050e0a18063290e2e441988cf882c706f403186d30209050e108816300c6521ca3481cf02862c841e187228287058c11b840d0422073c3b5814307860cc46459786846f018ca348236842308f42b58210847b058c3b581428423018ca43821082c7058c0319487266a08465c5833119e5058e0319487104e058ca3498d7248a050c0e78211119e253c1fe8b21046f0cc461e421180c6521c5b5833119c9073e0318137290e2f5c1988b0a837b018ca4394b882c7018ca43823716b9050e0319487171e0cc467b4063abde058c03181430cde5b920b1c76102c651fc0e78211037a091c1e183330479091e3b58e6f19ed08f6a3f81c31ae906f60de8cf88423073ca3f876102c64bcc922953326520edc1e5882104220abc6d0421184220ccc6798cf719ca16ac33e94388423367c6a384ef1b31073e2b18062837b0ccc6d04063a586018ca3f8e6f2a660bf40008daa80c7018c0a1d2c301765b92031c1c328fe4b0c05c8e6f2a664ca499a8821101e175c0a18dab079600040de8062839309e401040638ec254cc0b1800107960edc99a823b03620cfc0e4827926d243acac58063272107260e18021202619dc9c285ad163e352a0dec7611a0a5bf408f97a904ee164c2d1901282c730241998bd6828733c41998d808267070c0798c01027a2f82079c13902763452054c07d0d2e6032041d571103902062b0850c804302a414f8287202a) (ReplayFast.packedGroup 6 0x7fe0ff82410509084601282d305220842142c2d303560a12148c2d3006604c40e8863d03561114477884310a60904142c4711d45090631e844511ea251416998b3040f11c474f40fb8c7a00ec0d58dfd1bf201b612098b2804b06ac07d8e9700da009473987e3002e0b4c08e8e0d0bee17842ee85df0bb6391402d8207016a02f49f08db31ba2372c2e081851b820b3428f8a3b0a0a3a3a103c5dd0bb6333c2e18cd4804b03ec0368025008e387c07d82931c89009607d82d300da047470681ab1d2e177401285291d1e2afc491898d317106f64a48e1e804b0b4c2fb85cf0bae1f0c3e980fb00da047470681ab1d2e18dc2f085dd037a3a2c34b820700ea006c012808909225c0448788fb114e25bc14280c50596252435f8e1f0e1a5f34a7742858bbe176c07f893b016639142a6805b1995081e16985f70bae247403641bd81f60b4c036811d1c1a17dc2f085db011e1c140608e8f09be147c6d340fb80da0b4c08e806d05a600dc2ad81bd08e203ea0dec0370ab60b4c0de81ff0a7a38520dec63d037a07fe1039280837b384418b885281f70b4c2fb81ab1c1e3a74751852701f6021c74c406d807637bc0368ddd0076010429382d308e237c4148847d1bf503ee2ee85db0a5216046dd4087b15a241c223406d807606ac6fe80871bbe06f46fb80fb1be61a5cc5688fb12de01b20dec043007606acc588dfc810f00ec0438df7007637ac28d84f51246263449488f5007606ac6fe86370fc660241bb8de914ce26ac6fd4087807603ec0438df281f700ec6f5853105a617742ed8581141e5c7cae197e51bc255ac6f3875507be17f46b44087807606ac6fe8697315a23ec4b7803b035637f46f582b1264101b601d81ab1bfa256c6f5404d808a07bc53f980e807706f40d5895f052a253401d89c70fc20a9c4e6808700da14cc02689c10c9a07fa043c087070203ea043c5250fc2176c196894512ea251c4ca89b70c12087c07d404d8fc20a9c4e6847b0532272a01dc1bd0356257c14a894d0a5201344e082f10076273404389572e3e27141b99400810f18dc2f08285010d00ee14a894d0a5e00ec4ab404d837a06ac4af8295129a1784026829b139a14bc236895708f6244424689cb1d56242214dc295129a14a431b809d0bba177c2ed843d2502149c15588ef11ea1604b8f88431186259c6db8dbb138a15242ae83751546544c488829b1825013612581bd0356257c14a894d0a5218dc04e85e10bba01b4091804b01f60bcc3f1924f12ae1604b8f96b5138a15241b7865f13861b1c63695010dfa5c6c68089cf0212374c19a8ba680771784246890f114e21a414a894d00760bc4afd92972aaa0134036429585522734b3989c708f65f9c14a89ca855300f4c58429b8ffe177c02e953b135901361b381c300990a16246890f114e18dc17888d680bb17842ef805c837b06f423b821188fa39ac74941bd842211c40de863d091200f40d582851d5a3a8c14885130a4e148470d8ebf024616042fb96b52c6e17342e7854d0b710a1631e8489007a4c9c47788f5108625142288e99050a62ec74f42858bba176c2c085f71b210846238803d035611f47508ec1264e081e94f8852837b00f42ad81ab1d764c9c477884310a611c474e41ab83560a6c16b81bd0c7a084410382a9007a1224142855b1d4e1a8c96386db1d72192c14c8e26855315bc6fb420783560a6c16b81bd040e084415481571bd211f41508dfa855317842ed84e709be0ac465d420785360b5c0de81ab042217842ee85db040e1a8c14286dd0db61f4c32582a7055220ec27384df1b5e32ec2c082d485531a8c53d88d902ae0aa426d85b30b023af41508e6c855313acc6185630ab217fc7e442858bc2176c26e84e51ae5081e16b81bd0c7a12240d5829b0422081c1578284840f0b5c0de863d091200f414d86dd1cee0aa422088ef11f2495445389d71c46192c36d95ed0d2238dc16d935127c20f7c61b8e5f03a6081a154c29b05ae06f453d85271c2229b42af9855003108464b5803d0ab6253431e848912ae1a8c17b89cb042201b41548521138e1604ae182ad09325fcc5e28a7a85ef611492186831062531c3968754842300f42ad894d0c7a12244ab92810a4e23bc42182a9139611d410842a9807a0a4415489110fa60ab415389c685af177423b847b08da272c4888451120224a4c51806d05322afc4e0908f129906f64e6829b08fa3a4c1508e69037a18b2169c063139d0ac602d8de2855f016c72442ab92d6255c4e6863d0a4e021a154c6a30dbe192c14ac9c1052a273a153c5dd0bb62754290984285370a6c0d58a1a810f021c48396a0853702bca438b128523110494f845084df0764576421190a624420d5c1ab05220bec10889cf1c6638747208035127e227447d8e4f1c9209bcac24211852202bc14884b10bc2176c14d82a709be36c4199821119f50a9e273829b85220bec14989c0852312c436e947f1d49074629085271c2d06ae14881ab139e0a4441d87331fde387414c8e54835707444c082f91076031437a86dd0b660fc40d541d183a213944e7829190760be40468e4d02ae4ce441d82f929f2016c2f085df0bb632ec6659871018a0a14a3141d185f2518c0e842858bc2176ca4384e509ba02bc65d4275807a4c9a137c4df015d091e66c8d1c832708cc0c9423d8b22))))) (q (q (q (ReplayFast.packedGroup 6 0x48f213dc31b04f500b600b8afb1c7200b417f806901c655ea095c19f24261844a5481cb062e0ccc23b804908f611b499a923d046a15cc408880f1c72154409582fd03de353ca8d93772f860b44a0b42fd8e764f8400b81f50b9a14bc19698ce825704acbca419f83960c5c0e18477002e012423d846d0a5614e429a856728d248f411a8019102651e463682fd2e661fbc0cf433383960c5c19985390a6a63a2199c47b24261834b7a802086633fdc8d492033066481a196cd2b097a031c40c95db025a121c0d889e2864b36842678d9c863f0e5c0d88129074e0d9218ed4432ae21e442c843178092031406080af2f150b8696585c1191a282c170414daa02053218ac19503ae2a4a188c00127810abe10e8a1684fb198c5f88785183d081e46082068383494caea414b80c63e6a06fd5ff00c620e42138629247a085c1eb80df061a0084330814b116a2acc1d8827d2a2e4a4a0a5c62907ae0c340108839084e08ec91e95ff02961984062927f2e85052e31483d7061a0084330923f01be20e4213823b266a018c0a593a72c66584469181793009052e41c862907ae0c340108661247e037c213823b042e4cd40318adb0382130c0a540df8c521ecc31483d71072109c109802101be09e413b86170036007416287c881bf18a41eb80210cc220e4213823b042648f499a95ff00c6037c188827d003a1f24c008d070dc24db415798d2862318a41eb80210cc220e4213823b042e48f499a95ff00c61e243368a3f257a0c942a587c5055e141cc64414b829660149108d22855f2ef403882ae86171d2c185430d90723282185c3752ff90bf656a8d2a85ef13942b942db8a4e44d210cc7a322bd08461199479002e4e740fc815d0bd9082ea4f821082e30254a438b2107d204dc04ac0950f32549c63182db02e231743bf91a51342254c1058b2100e261b410c8bba8417318c16d809502e231743bf87992a4e46944d089530ec22eec99a8c6104165bfa16dc09505b60f245dd42db812a0f14c468c42843315b4630417182e215845dd417182e201c4590417182e2521c2ac820b8992131c3c94171812a521c631876117761e6403181710ab23184b7f894f133a086449b41718ec22eec04a898912a65bfc543409585b62c8404a87611775025616d8b2105fa0bdc2f5823b012a131ca1284c8812b0bf463182f7061631941e98c4f02e20edc1eb882d0416120c04a42db85b60c2e3148c6485fb41aca438b2105b70b6c63242f798c215ac632421998ca0f24386952704310b6e1ec83e885af0a848a840878d1a021c0bb861d290e51a4ab082d584f600820acc08902b231aa169d487274e20f439f420d903e0834b66416b968e2cd40b58b4285a3023cb379578804b011401297c6814b228c304884c80a302f4028400d801a0292158d7fb01f22c92157ca950b4a2e9c2cf8bac855b0bbc89042ab80ca0aa674096fc83ff45347d281ff18a2611a153c63d30590a1e14982871ebd07560ea8fa4853728fc13d4295802e27c2148cf611f5a0bbc097401f803e56e203fc01f00fd0a1600f89ae84c7007c4c54243803e4962120c01f10e1084600f8894841f007c42f4207803e2592102c01f12c107fe02d948e807f00fc92f9028807f010c01f8f9e833348ac0cc833683a3325c6408b331b9232620e3c50b0daa14220dec1e303661e0a0d5c1051ddd067e8178e031f4906660e383ac82d72c0c116816b129e17c42cc819916924f8461b859f0aa62d020ccc5f10b321da44d4859d167a30dc5a081b5151a1dac599416b8f020f040b8882b11a2267483e83a282b306640cf816a810f056423b8d8b010d03fe0328204810f021ca43814b02ae1ed207dc3a526f5021e39687a7002e1a043218a3105a101b6c0787612fe901760228123285a1fe4061403b85de0df200fc2d308ee007a012c0c10332067c57d401f85a600ec0d58025003e01b40438def1d2e3a4429285171c1a3a3c1d68e1f00ba2274107405d908623ec02e98ad1d15017609180452e2e10ac23887f91d0e0174717408780da007c01282d3007606ac29081d11d7e37e41d68e29010e22744218853040d021e9578e7c80db03fc01b806d004a03fc01b80fb003e06f41d68211008a06ac75f80871d525c5c16582431cf901b631e844511ea25140d585dd0bb601b42d787e51d0906f601280ff006e07fc0de4211835638a40368e2c837b06ac70b806d1c3503fe00f8025007606ac2ee85db1bde3a5c74887e109ae3a2c04780ff113a25042d881c3085603040628e0d008e0b2c0de40ff90860b4c42984711d0d007e1088761004a0b4c01d81ab048237bc74b8e911c1a03f43f080451c8a016c00f826301fe3a3a131c7e10c6e0b4c2ee85db09ea249c4918943131a16c4c0481c306ce5e8207fc761302614b4ba887f71991007e012821104820b4c01d8def1c8a016c70680fd01fe2b9c0d58e971d221f843b085df0a26145c00b97571d1e078cba8939d0fee1c0400f8ccc84831d84169803b0356177c12082630a42146c0e88df91d6e011407f80fd002e604c0938e5103c65d449ce87f700b639f4380801f0fc63332131c03705a601b42388e9f10a64a7c220406d8c7a01b2120c1ab1c3606ac169803b1bfa395c02d8ebf0a42011407e80ff0ec217742ef856f1d76604c29681e32ea2098c6608503197d) (q (ReplayFast.packedGroup 6 0x1ecc23d912f2dd22bd4125902f265e5862088c0cf032a44448a88111053240ba088c1cb03d903460f69804819f033c817980301a2044c01981ff10f6033c81781312d2e051c08890ff02160514096875d04a22bd413f8669074a18ac1b29369057e1892096c1130a520a348a740d1819e40bc14c91510c8619148a9912f055a0a72067c033026204ac0c988f910ba23bc42181ed22a2191c897811308ea2abc89d90ff00b204b43ae8073019e0004ae597bf210a034495985290a7e1432067c113225e11d489d81ff10f600cc2768e4b22220dec081828b028a043c0869085044e033c996879909d1033e02c86070e8a54e422a8545019e24cc12041ff84ca23d48178285053207fa142c969225d099647a8033032604ae0e5812b2221064e220912e825711ec16b41138256044c23d98ce822704ac8a68749032609947d2811330090996c028537229e3084817829722221ecc897803514ba2bd48a9824b89724c8a095d14d0e92064c289812b225e07b401b863d22a2044c7d28537229e092c89087e52b59092e0f691510096191c1b38264825711ec0c985391f4a00cc29a914f229a45443189661224103468a78fa5025603420c9c1931f4a092c14298ce8327092cc67824b15ea4534125847b061e09fc361912f0a36293c18e8045205e297cb0c87d305962c1c15a819305d90c7623d810906390cb60ab827e863b44bc817961904fe055c997430f84962bd413f87b303462aa2125d14d04963e94025830f225e146c0f691510c8e0c741968f19269223d4479896712e60cc487f838b04c90cc657082cb14ce44441b588b122410cb6533953307590c768a9937d04963e94187914d225e146c0f6915114ce444489083770c8e00dc3a481090882605447788c3077e369487f80af29f50c3e1258adf1f49092e125828588f6044a125d15126f207b20ffc47b22a107b689780370cee10b4725847f049626ac0ff88ef11f223d4461887f12ce07b47d2830f0b320c7487f950702221d2c1ba830b155e1a743d6841300fe1e7c0c8822505090c7633b831c861f19dc23f81ff03da0c3c18ed2ff00410c3e8a78fa5225e43fc3a58375061e104a146c1d7224107b612581ff0002012c0f6914d034644bc4d588f312e623d44a2896711de248c3198749051a14dc8a7830f0ef20c74b2790ff06de448218ed12f006e092c0ff80010cee012c0f6914d0e9218cc4d588ef124623d44b3894511e625cc0d1828d0a6e453c18794ff0ef2070c2db85b50aea0c7487f81cd00410c769f09525078e2a12146c001009607b48a68749225e00dc53982e103864f8487f9525051a453c1878779182e53fc1e385b6851b07bc8908f1902120dbc5bd815722a5092e33b847f049644bc2898b611f4a012c290851b229e4534146831b800207b2146c5490246142c2c296b50cee4444146908505c628ec077890d02ca1ed42de8572846f0b5c88841ff85424442068c0010262453c89081f9010a03443fb4113a29a04c418e832d205e0e0c089864303fe4482089d14d225e18f418d831d065a40bc1c183b70e921474089867714be60549c5828100e22bd41a3938f21fe08dca4380cb074a2db2196d12f0c8e00041918f19250223e443f95f122410c76897914d0a3a044c081911086371e643d98a6322210c3e3f2912085fb20240d842e1871237fa168c1a331ed0ad66cb9523061d09ee81b8373220d09c613882b483ab1b0c52c414d86ce0f6a095c1d51e3103ee3bf8242813f053429a852b08da11ec2258449013e2f14c7286fd043a03ec350873a81f75244a4380171af2498c2499359015e564204fc46d0a5614d40a6847b0256053423d873b08da007429585390a6a018c0a6847b0ac6027c2249487015e0b4413d8831267a005c40380212ee6277c80680fb0ebd09ee638870d04f607e454142d198e2005c3868cd727f60abc541827b88c644fc863896d228d027e22494870e76027c057883119ae53dca1e801b0f8a073e14d8020829b14d4295846d0ac6067c00b8d2b08961124a8081cf029a0c74af284bd018e5ca41ad95a2839f073c236819f0ac6007469581a50605073e236819f0ac634ac0d2801d032e3c3420c41a5815e29e4c1284bc833f0074084412b8e76277c2c78593043a4d045aa40539112456a00ec01d267202cc029801d2fce4d6c18b40538166007423d847700a61cec0578a5480a711dc05980170256122c029846d06e2023c56f864d26f2423c53482e1066e073a095c053025611dc059801d009211ec2368adf0c9a423c9be83230b1e1fdc1c883531a560694198412b901e007421140b3803a012423b8b3100a62b7cbf38e31025602cc279412b809208ec8e44053803a11ec806401da66a00740e5847b00a614d423b8b31272204ac2eb80bb033d04aea3f801c80a711dc0958049003a11ec236939104f660d43068053004109ee2c985911032023c08d8a68833f064cba08b23319d04ae23b9335025600740e5847b08da1d9ca3f81891506633c05d8193164504ae29a85e32c8100760e5804908f611b423b8333062e4f840cf92132952183430786110e7604ac0d185610ada08c471c82ff05a20b342e682fd003a09ec01042fd802e27cc016809316890b4611893e1002e07d419b8371035e0f340638487036234ac624924c8257072c18b812b0f62) (ReplayFast.packedGroup 6 0x5be0aa8bcb266a301c09e8c0d020a30240698b0b040605c435d80db17ea10143dd93ef0b322a140da823526ba505c40b880f10324c3c0fb40db81aa2f5c0aa8bcb266a301c09e8c0d020a30240698b0b040605c450280db057a05bc2cc85a7148a51846008a77064105be0aa8bcb266a301c09e8c0d020a30240698b0b040605c40bc86e1067e03545eb8235045e5a0435d8063265638d47108201129e2f8437488d130ee0d2c5ff8c0b17d2039c3d183a102de2bba0bcc0db01aa2f5c0aa8bcb266a301c09e8c0d020a30240698b0b045e5a0454295e504021b8c3748bff01ce488a06dc15517964cd4603813d181a041460480d31616080c30d817081ab05545e59335180e04f460681051812034c58596810d76018c37583af0ffa0d0c1528bf52c062a12069c13d181a0414604815517961aec36e806302f205c454880d304ba036c5f091192d6e09540e2903681a7034c0bc8171027a30340828c0902aa2f2c5eb89bb0ffa25fc5fa92f103662ffc06a89b317d21f2c1a58c0b0ed62f820d9c17902e2034c0aa8bcb027a30340828c0917ae1ff45fa81b32e82137c0bc817101a605545e5813d181a04146048bd70ffa2fd40d98a9104761aec36e91d52356102c5a78be1000242da069c23b01a505e611d813d181a0414604815517964cd460380d3081e08a42d586bb04022004a0f4155a66a301c0828c09027a30344128155047605e40b880d3289e25444bd824b04ba49145eb94a31815034e99a8c07020a131ca1280d2849704f46068be102aa39bc128417982aa02ec9ad81511c31055699a8c07020a30245858179266a0414b408c07027a30345fa824b02e24b3440d94b302a9092e09e8c0d04ca4cd46038b0b045e0414b408c0930ee302c9ad83b70ed2300433e8c83049509961329335180e2c2c0828c0902f3511c0bc426597ea04f46069335180e2f840829681111605c471d82518ed6302a083c1070211092e2aa8c0282f30c145eb413db13a0edc0828c0900c64f84a3f933502e22c2cc419681180e013427581330496302c33e8c831806116c09e8251079600045f48307137e55845eb94d102f25b0c439939484a32f843b78555180104f65e58265018a269407092d2826751fc2b593e1026600a40ab989c826720bc2b39410820b09440828be128d205c409983ff08122fd43108bca826751a483582510fa604145f094870e1a018c13282cb0da644a4301897711ee04cc18390272f8e0c5c01a812f223604f4223413380c644a4a4381330a26072c88d84472692010478983ad025d09960b88b0b00c62f2c06298fa84a330340828be100c64cd4a348c0702e2545420691250bae1dac2b38c0a849f58f41934105a0d6093c41e948704965c6c0828738849f49146059335180e20f4a43906b076e0f2c5f48781247a54542d0867705a60082125c02902ad090623b804c846f11ec0ffc063013f11dc026809f26f240320a2d76f15c500a623b8028812b018c0fe81f9012900a6014847b00c6013400e809f26f2018c07a818a8167018c04f804c80530514031804d0c9202cc36e95ed27c2067c59c80c5013e4de401440b3815e02cc2304145828a192451886df0d3e2a3a0a2d4870e1a018c36993e1028a4cf40b881ff16ba0954204902683ff005c418864908f65dcc4ef802119ae2cac14d8e47069a1d7c008983483db521ca3141bbabaa44d20c9d1192216161c8874163809601140a0411f808a047c1d68162823f1d8411d82e1084e63844078165023e0fda0b1c19305f257340b14193811a0114a5b98e102420b841e89867058d058ea238045049e058c6a798e082c74cd40c983d5320a0d2c68281630ba209dc9cd4193a56a059cb3281bb14264ed20bdc6832741031e00b80c682b700dc01a80311dcd051e3b08167046640ea029c83700a504ce0b88167026604ba0a1c1430a1d049ebbc812680ff0dd403f4145996a521c59c412d90265f02095c6f32d5d03ce02d80f3224d044e263809e822312f406381212b4503460319126819f018c02640438086111a054c04b0635013606780d108f644bc0268521229d01360888113009a034408880a9025a11ec084832c8153044c067851301a2044409180a90eb21d7487f812b0f66157c34685710f4e4444b5a980f06d60a2c0a3908515c21304b678302825702a4068812b158502a68a9811101a211ec89780cf0a26044c53693772b8615842ba9145301e27fc0548f188257044c067851301a211ec08881230d1204ac3ae814528964844527954a828b0d9c0a281478222034423d8113205e552cc0781a30655051608880d114ce41aa095c0171ad6034434486830e1a454c08980cf0a2611ec088912f006e29b431585590ac21a444d3980f141a175c6d582cb1b2e056c982411181a211ec89780cf0a4e3e92068c0d1319e3e94067812b16c10346c67811300960c6c11b40cf819e034408881cb046d044606798ce81a303448a840cf8222033c7d2847b225e00dc13f93d506ce0e2c096912121fe454c3f186b0825b1a9c5704111819e3e9423d912f006e299c817896911f2229c08891211842292449f96191e32431457a82cb29f220ec19c4111a25e00dc8a992ad2241033e0678195222204440968001039603843238323225e0b2c78c8109015e454c0bd9120825b033c0ca91110222))) (q (ReplayFast.packedGroup 6 0x230c55181b682bb08ac0304127860e055a08dc11b024e026c0388e6f1709049e2b8811b8236521c5c28071026e026a08dc11b098e4cd4ab787932b3d046e093811b00c6013427382e6824f15b408dcd812a06049c9da883d1b02540c08d883f024e1d840ae88351b09049e6bf8063013601c411697f7024e2e1208dc83d2a06204c4108d83107e131cab7959f0ec2046c04d844f08b60f2421b8d7a82bb05745c295ff02bf01c404d415d970a01c404d87d3311a36aa057c147015d030e2fc85fb103e160c061415985fe055a096c307025a25f20a9c001017e0c1a035c88d026e11f40ac815705fe5e2c1838153002e0f6c41e842712fa084cbac806b0c4d05660a980010622191cbdf801308fa055c446868d026e614418183db107a109c4be82130df25d6414a83572e91054e23e815282af11ec013c0e1111a009c0ab946900c6032c63d825482af11f4446985a82a722344e84027859649fc8658153004e59620a9c47d0df225f2014c0290bcd053ebf688f910d2074c60a800b279902062b48080828f54cca3f9497142211dc0cf41438002524a093c6eb03c1047e3a5836f0fc62af2082c001039a004467f40df87a6037a07fc10502e103a60ef837902b9036612589f681ab5c4c65640c3824e050a058cec70a4e3c52043c2db1f5501ae1ab945d02f5018600e847e80bb0a7c96a402d83de2c44016805d00c201aca1f80870ae501ae04382f680c301840168b1100ba132a030c06b008a01746a7801703de078c0f487b10f5621ac03080bb0162071400e8063018603644fd87cf01fa4a9c091860104e1030e030805d008a0f5c0a340618ad6078c0f487b300d60eb4061801d0c9e02d443587b1008a01746a7802d002e07bc58880ff035201844f6903b01aa5e9c1048e6101d20b449e387d081ab005c22e84bb2b46039c15d828501a903fe016805d0f6601ac1d680c3003a193c05a87ab0f6201146a7801703de11fc27580ff029e5f0c51d811f1a6212d450e411fab4613141fd820c81ff030c588805d0f66078c0f4801d08fe13ac05a83ad00d621ac3d880451a9e07bc4f6903b2afe08f407380d5023e054a06ad50d04fd030e588802d008a03fc06182ed079e0632035c05d03da2bfa02ec05d00ca14e42b1856728d207a40f79479002e02d4c808d2d02be2c4402283db13d20cbc1f58d2b075a2bd202ec15f03de078c58880bb04222bdc0c3856707b500b62aa81510ab200b40f180451a9e01745cb83ad03d22bfc8659467084e204c035801b02b2022404783cb29de10649498af480d7109c40894671622005c0c2822100d6053c1e58a3b21d62794470802080d727b4bec80e880bb00b40f48045084e204cc1e402d81760eb400e804502ae15546a782ff0aaa007405d8157075a005c51a80b503de07a4022811f084e076c408880f282e01ac091854900ba143c30f802c80d7157c05d81e903c6005c51a8221016a2c44bec855105d206a43ca83da80a34d6c1ea805107a208c4a338b110ada1d8403584eb01aa05f40cc98d5096e0c8c2b4861127c20b020bed35b07a20f545888231053605f43e6419d87023e6206ac19d00d608c4a3387610ada13ac9ad83d500a20f4458881af01aa4f0c01041b586de5baa06ad3f901aa2da40da81f0835f4d6c0ce806b0462519c3b0856d09d60f4462a8020833b11f4035d35b07aa01441e88b110ada15a403581f927c25eaa035d3452f7e11fc91f802080a34d6c1e883d50462519caff856d0ec215a414684c70372347c02884eb01ce4f8468a87691a1e2d9c671986f1a6d01469ad8b11051a11dc0288471033a0f441ea823128ce15b43b0801715de088403581af036a01a40a084eb01aa315413c92ca83734d6c588819d07a20f5411881b90536121a0dcc28d0462519c3b0856d09d64d6c588847700a215a41e883d5002e0cdc51d84b727c2173424381b906bd0a369ad83d5046215b43b0828d055a519c4f142ada6b60f543b082310ada2c44a3383d1033a15a424392b905360874c6a8d2b003a039c87583632add0a6e57787cc851b15a49ad819d07a20f5451c8b110ada4f8468b830705fe2bd43548c49059a4932143c287025e0dbc7df428786ea0e048b742798c2e09e41e884291b710a1650e8c7c84ff3b942cd42718b22086c54498fd1a290996999860914b909563fb824e84a363141f9424f8fde32e2122c8292945076e0ed935c80f7091403d424b86ee3eba0f6c0bb03d908a6323938e8407018c278407980f2220a100cb9d201907de1a3830a82ff18cc0bf41f385ba218a0d9c063110905e6000827082eb0a1c97740f981f205d20a9c01702a505be02289da817f1d8405f415d86d60dec7b14155aec206c209ec0a3171a1aec5c841058a322d7206dc301196d03569fc873129a1034e3e185bf09f5026e99a8c07027a30340828c0900c605545e586bb01a62c2c06a8bd702de026c04e886f27f22ffa04dc16f02aa2f2c99a8c07027a30340828c0901a62c2c1018171046a1aec06d8bf5080a1eec9f78a8529be30046468599036a2a341278be101aa2f5cb4086dd140a07cc157815d0442026c19089e90e022fa4194918c8137281499a8c0702aa2f2c0698b0b020a302409e8c0d01b62fd420294df18021aec3dd93ef0b32080c0b880d517ae0abc0b78a850136120424a833b17fd) (q (ReplayFast.packedGroup 6 0xaee015935e830b005c0c240c180560302062c02b01890ad60158b66855f00ac5a442ad80562cca155c02b16f90aa60158b50853700ac5d5428d80562e62142c02b175109fe0158b6a84f300ac5c5427780562e3a138c02b16c908ee0158b6e846700ac5c3421d80562d720cfc02b162905760158b2c828b00ac5b9410b80562eba084c02b1719041e01584ea81bb00ac5bb40d780562ce205dc02b172102565c4802ba66a0254084802b046602ec06b40b9805240dc89b810b22b902de16c819f155500ae04a823b284a02e405b80dd012a4b7411d953300524b1410e802b03122e8c9cd40ddaa6602dc06e821128fe4cd42eb85d3012a4b74a4385290ace3534515957b2a6600a417f823b266a035a06ec09525ba057405b40d7aa6600a406b809504e102e6a3f8095047654cc014810701ba02e499a814481bb4cd454140b98b32037400b80b7266a035c04a8b230172279c962427196624e4408385e9164509ae8858121852e40a206ec0dd0241099e15080d084c3191c347425d84b608a4bc141e383c6046a128ca812f35042e014896911ea259c1b386410b3200043f79129157a60240eb8ae90e864564c35810b0aea143c2aa96148497012c1c5824a849f01f4aaa81c30d2e23bc47988fb12e6123cb4f85752c8d092e5888dfe84870414010423d885a4f9c13a423184a649fa0d5c175035508aea439561039f05d4c2e81ce842700b4154416fa2be1f848ad4147abc21a5ca3b4121812a4b12080c045121503ae3fb90cb049d025e0ba814702dd01fe031843d01a20a64813810521ee025c165925d025e565403f409781a25a5414c9027020a43dc00088f312e623bc49188430b3200f404e80eb0902048404b804d0f1e06cc52d810915a205fc42481010d22128c1284097812e128c25995d5223904862ba85812246146cada40eb81a25a5447c88f312e621a447788fb007a18bc88f8bb9091a578494a804d094603ac386958880cf04840334211808e0c42106c52700fd08060ba89d0836705d439d41ada6b65ea20d2c1750db905ee2fb804c82eb00a4835416f898e05bc695846d034905be014933882a32d946258cb482032df40d68ba4815b0bc405640fd84d226f4134852702e9035e04a80ce816f025408440978932126c3078c22812b39bc23e8147012e11dc2738761290e008405b85132a660f6c1d283a9012a03f40b780d7059651fcba88063013604040a88ac10db2347ca788d1c82a3018c309872505be04bc03f90f6820305c4031805d1f5a2b0409c8a5280ab0db402a40d780c611f404a809726860084a9987611cde0f6c1d4816f016e144c23b817a812b137c23e80211cde08ec0a3809709ce5b1408092b72746185c04a904304c227aa04ac23b02025b1423e8021256e4e8c30b97d50c1a035ca99814709ce521ca3f8307262a07c404a941b060502dea99847d004239bc04b84e70ec20f6c1d4815102de06cca3f8c49028a080405d80b704bd054623e80210ec239bc04b83db075608ec23b84e72d8a4adc380981902a2079c03194a50235079e2e793950bad05460a881f0836711f401087611cde025c1ed83a920ea06cc05d81e7268606220d9c47d00421d84737809707b60ea483a83ab09ce08349a181890366173a106c47d00421d84737809707b60e94273947f0bae062417a86130e4a5122101c0292832403204bd47f012d078e04d813b02e106ce2c28180812f097416781b3012e078c27384c70ec22f4426f82032f5a08344a592f100c635246bb8a7d19ed08364168761290e290cbf5822d1785080e101898912a65bfc04d4203848a018c9ff8cee812f0b3c26f8bd12a6600a400081b3012e078c2638761290e08345e08c2f17b6303c5f7944f04d6080a106c1b3098e521c1068b4d1a110836a438d470366025c0f184c7290e2cfc1358ddb18fe36d4a27820392964bc417f82a5063106ce04b84e70ec2521c11d950f04ba54cc014800107960bfc26f82a50366309c6ea8d031aa236c4135878b2a3d06ce04b95330052000417f82a50476137c12e950f09ce131c0d988b90405025e11d81e3012e07b412e823b2a5a09da104c67d0b29078e9ad81e3005211f449c41ed88fa00820f1c02d0f2d059604d813902e1017602e9536827f0594bd4813f0ae5078631d825683bf0d6415541d38f3a1e843d1824283a30f2c03540c98a1a0e3a00cc30d0cee191c11480e126720324924826728be108c21095331d1a004c00a8811101e084c10a83b300320744c5482eb058907461fc8f0d06ba03640e8401981c254cc186801881932b8407084210426108c407830d04523a3400b81b101920fe41a88d4d0c8e2ac431540c9861a08a407084231022108410a83b30362191c5618cbd0191024604882fe839b00d412b41278052049a0cbc475032d06e60008029060d06de37492e7282906be0198f6882b300a40ac41a98ac6046a0a9d309023501b623e81af0c861fdc366971b0352191c30793e1060e0bfcbc5957b036e0e3c0d8815300da5fd498d93912cae1f0c2df859717be22da0dbc6470c860c1cb8d8a712f1606bc9f0947f266a50b424389e3019d06be0d496a5313906a632195cc82ab0f2c0aa419fa552095a0ccd4e913a506360b38b190295061e3e1933682fb2c44512417b807e33141cc80210a860e9422281fb11de) (ReplayFast.packedGroup 6 0x9c1bf825315d500b623e804d0462094c07a8034804f094c0118027009a11ec002802d0e2a3c7c52b8035860e035a016c011060e32d2013c477004700140138035005a44cc3f08023225a558c177911a8047010c0028027005a44cc3f080350046094c31b80b72186017c78a8c47252e502c44e88a10c0a182434a8693108625cc90289b91052131c72186c72aba128c89595d500b203ec22c405f8fee046c02f821a80870014013802d22661f8401a802304a618dc02680b72186010c88d87f7255e228c4b384e32262017e09180450d5e026418082d305b6348404980c903d20b6457781da808703e43fb80ba805b009c002802d1e2a4a5c44e88430086015600885f708e2041c89584a308fa06ea021c005004e00b478a9297114a219c0118043225a094c623804d130a578c86181c300220a6489a825304d652f423a87f507121aaa016c035000a18dc0f782d703be44b4165869704ae22844b9895b2235009e013802d03de077c1659400808702b427e817a805b094c93f9400804f008c08d802704a614842bf9400804f00dc0028637008a009c290802d04ae22844b987ef2d3e451c047830109e500b60218004804f00dc0118005004e00b4b0c804385de4492016c04314ba1f84b0c88f50e860b2c4a2937703be15d40e185b4804f00dc002802714ba58643a482ef2245009eb0c800d052e4452011c5130a7214dc2968023006e009c03282cb2c31009e12980050c6e1114b0c88f505e215fc4b3824d1e35008e12980050c6e44cc89880350fc21d2409087792216265c45381e1001a311a002c02d220e017c3cc8055004e001410c91190002068c054915902322b7c01188ef11860f6c1cc806b2cd100b6013802d22320414002802080bf00148af805f0542446202fc02700be00148af91372d2a23d44b3926b00aa0a3c8468105220e1d2c05491590a361ddc035c36f2251017e013802d03964462016c0050542457a013c05d000b11f402a8005061e40dc01382972231009e02a8301000900360168045061e0b2ca9190ca800b11ec89b8037000a144c22088f9114e3c840069119000601ac81b400d804e191c00880050ace0a2c9c7908c800b013423d9137006e015423a91430c7a016422188ef11f2230c434805f061e000c12593d515c23c840069119220e0d9c1658ac90e960014afc405f88f644dc01b863d088623e44539037052e446402f8f2100d7275c894405fa06e015402282131a9e0b2c13d95c880ab01ac02a915f000640dc06591371f5a0a7493f8011019601ac02a915f226e3eb40019037050242340ea829d0596069c0fb87b3220e4e3cafe818300be542416680b880ab19dc0358299206e0154121910680ab032c89b8fad00aa44a2065c06b039611ec02e406b8022446403582a10516457c84682290ace11ec0d3811a80d74464013c297206d006e2b096068023055c065906b004e05d4065806b20d6008441e813703920c7c0e781770df2004400d83cb04be0b14778826c819741ac03581ab02b206e46d580cb016711dc05940cb819641aa0acc68d07a605620abc47b036501ae115847d20d608ac34486830d1a0804035815686772c9c1e58afc867340dc3f190268457072441e946904550c6e5f2807105690c060168045061e0ca213bc5c91309083e04780c083234b4c068413f8c52108c408813e830f1f841c1852501490396c6b818701ca0f2c941833f069609e406e81910ac2026a0c8c22d0322155cc3b811b0bb205c20c8c2770ed2155408d40e5879609740318187021209e405d93673206026c1808133032209dc18d83c901ca25720c3c56102bd039617485550236131c12e8769017603943b782ec81cb155422d8e07079613040729605030d06462cc87f68047008cb4a915e817f02fc01240398276064409c8039041d0cd633e83339b8e5cc44028734866304cc68f432f80e20872106c05504190cb6133919c80ab010402a43258052321a109cb11042500960168024804700a4011431f82ea2722001c029000501e610a831e807300e403c42bf84ba5042148c3250175075e02d8290837b0b2c0de408583ae0212081c5270205029631d9297014a502a0d9c47703650a562938aa6814705c465b80a304ed0976014989d03a302bc0d241c982ea1d4a096cff904ba3eaa093d81f26d101ae0ba806b00020bfc0e4812d12fa520c09341c983a241aa0bbc175069d05660ba861d02ee0722093c0010df21bfc14a82bf06a2049cabd815884db026c03880d683cb1604ae187e90c3e1534b3696912fe60794077826c832f11f40cb425dadde01320d7c037006a06ba0b5d3e10189005e00b825c805700ac0b542138056084a195c02b2dbd0546015815084a300ac128432980562c12193c02b2e85077e01581de818700ac0614111802e044209ec02b02790c5e015831681ff00ac07f402580560092190c01732010c760158b848127005c049431b805653b218cc02b102901960158064861f00ac1d6430b805653ba144c01705110b0e01582c2860b00ac6b74301805617ba17cc02b0be90bde00b8a3a85db00ac4f142eb805652ea174c02b1a550b9e0158fee85bf00ac71242db80565b2a16cc01714690b5e015843485a700aca1642d1802e2852167c02b2ac10b1e01597c4858300ac2e342bf802e280215ec02b2b41)))) (q (q (ReplayFast.packedGroup 6 0xb02061c011271d030600882aa817f004461640b98022309a05bc011050902d60088270816700445f740ad80222f02055c0110215029600881088147004469b40a18022375204ec0111aad025e0088cf48123004468e408f802230ba044c0111b9902160088d58809f007404f8029011200040478fab009e456c0fc87f7010a0342027c089003a3c7c027847714ad013e04f814305961934027801d1e3e00c401480050c6e051c2269148811f0224326853b013e0224000817d22ae007478f915b0a2e11dc050853914ae4f841464089a06a007478f809f005200140138fab2d0602240c380a522b6147c29791568113612c8a440878fc6034203fc09700f71c540024073a6f2044c120401380da1c1c00982430125004e0e5801280db0c1c0398063116a36b40d1836700da059a039c07b00c601ca03dc30724fe4f8465c4073916a36b4016833880db158c008805703a201b4031800500e6037c06d876b055e01c42b48bd280e7004402b81d100da018c00280df01b601cc3b5829080e70d9c031804d00e64d0c02b81d101665d9c2aa801100da018c059805703a2001406f804d00e60384365810709464c5c06d83b70a2615a492e954f0ed6111447788430022026c6d080bb1b1e08b40b983330efe57542a340738022041c251806d00c602cc02b81d1000a144c3688025188e3bc4aa1819708e21114a8e88ef10865754692802d205500961b38025116901b603183671b5a61cc383405780c60044c4e83b704ba1fdc195971b0b8a04cc9f0836700ae028ca2695cd106a1fc40368c37196a32cc414807307fe329a039c59903ba026a036c00524fe3c34179949301c24c9488d807f2f31015e789838106fe3b1c92e8ee0805f09743fb4015802a21940d4401580220974002800306ce01342b1811b2612021c3b787710e2a15642b581c71bb65afc23240038e0e191c1b3802901c20244009838101c20b2c18880150126041400182a5223641fcaca928111de210c0178057202e447c23a867b2d75015e3b280030c6e1ad403d84752d7500be008928111e625cc47a896711de22a44218367070238fc31b86650c06181430486950d261dcc3cc8829158609841b0866707325aec9ab9631256651943bf82068027000c31b80e105960c4401780130126041410880290cee3e7c7638f7104ea015c47788f911ea23cc421885d10d2259c4b9812f12b2087c3f186050c121a4434986971f4601b403980ab044a07f4b3580890e32023ca7f85132e3e2de2047c011076e19dc3cc923104c254e433396ba8113584c21282790236171405d406d9f463b1c33b80f501da0ac423984252d761dccb188829036d010e05f8250806b00d400a8045313a010c41a825d2e3606c43f887c50675012600482fe8087002401a856904ba04ccc4e83db0092010c41a87f10f7e5c6c75882ff04e61384036877c8087097441a87f10f8257340049856806b09749f08329001300249f082bd006a017c16783232f7e183416a403580120bd402397cd319900260318008806700440834009861e022400483670e0e5efc1214009803a002417d8005006a144c17a830f059600cc3f18042808318e404e4033808e022417d8009016e010416582f5006a13cc05a808f006602b4ad440b78622090a056d0c3225a00143f186370aea291a020c2fb000a00243f182cb0cca18242094033800a00cc30486992186431c0208a5c80671fbc019409da512111a019c005008e00cc332913500420a84082910a8067144c1888665264244cc18a910a80130bec002803505ea0c3c165812f21821a6401980d108f6446c00487ef0cc90026023831122124304187812f0a26166488d8e3f013a065431b843f02060a54477800b0012043408792552d2618fc0668227041500ce17d800505ea430434c830f025e00d41658033003a446c940817f11de01340568529224611c40928657223902b600287ef25150226187808901275bac0da819c811300d42b4830f036201ae197809a80bf0004c4e40439f3e3e0c31c843f250e2e5201ac0430ada046c02f804300c60bec023830f26f20304107983f261202242eb857101025c6c0d8803480bf0144021c11b0086018c02f937927c2011c187983f26121734b5f806b0022041c71d923d0ae6204c28282f7061501ae00893e1061e013414882e90ee2288417682fd0641017ec2680438236018c17a804705f60c3c02187f72e361b340a482bd018263340f3801126122194c5780c2806b004418580350099010e9bc830f00c631ecc1f403580220bb43b782ba80470044021825d00460c3c031804d0c8e012c188847506060c34114803526b64ce4746960930260ba4ad88110806b004402585690ada092c174966f0069010e0088019004500d606381230221008e0318011004614dc12e804d0ac61fdc3f782908047097423d80430046077c0f78035206640a4290811a80470b2c021804d08ea097423d805f005a36b4011405f800a40a48158339006e4c9c02c928b11de23cc3028697108625cc22a902d0c06133416b87f720661484146404384ba0014026847508f6009c0ad90291dc24c9c47c8869130a4064183804d1dc240a4002902b13ba57d48164035808a094c01a82db01d500d60168253008a5e2c279402d80520c04013c231004e0dfc789802d0462) (q (ReplayFast.packedGroup 6 0x4a6a02dc0630122016c0068d1b066a0ab2037c06f0386144c41a82be80df144c0e18d1b0bae16a4048805b0ed20ad433e833d009a11f48ad40658f020efc2bd405f876e616202dd33501bd01260248302808b058c38480e729a22b9c38089fc805f0f24baf4025813a0ef405f4023833e0ef40a240199e6a053c06840138e3e01ea006c2cb004a004c0d2802f0596031402d8005004a003435d809b00e20292006c04500b600640068023116a0014865802500260b2c99a805f0b8203b407d95e5009a031c1e58c5503d9017e022805b0032003401188b5005e432c046802500260b2c19b923d148a08d441c8ae52d1e183c30f80c302aa03cc4d880a2808b016c00c800d004622d4002802500260b2c1cb80ec804700bc1658064801b00bc0228023001a4d6a022c04500b6017c0a940458032432c01782cb008a0b7c0374045805e0064865808d004a0b2c0118045001a0404a8d8123019206f40f49319030a35c444380e3044101be02d8005004a004c16580d50032075c02d80052b2a0bbc9ef405f803a00ba023c071016d00be00c927e804b006412e927f059605ac00c825d24fe016c002949b07aa006402d82cb004a03b2011c019059649fc17590ca80330064187825d005e008c0d192e4804700bc16580190046017c187825d00b6001402592e51e1a01fc00085372b5e517c1708c6b0c1e0eea017c01904ba008c187802e804700641658ae080332edc037825d2ece01bc12e82cb0032029c070819080330974040805b176e01bcaa78019004619dc0398047000a029c00a84710486046c35c8633088a23bc421805b00ee02d412486330e9608f432b820d1f4102d635d805b059643ec3f086572baa440c84084a3018e1dac08540a780de0064972408180de006433b80470596080c01092e5008e008c082805b0026024c18d40779d8e0834787407380b656040398029000901be037804780ee0064000825d008d01de00c800104ba4b92023c2e725d1008e5db80230596038401083d1014d008e02d825d000a063c00c814b221618dc55790f50102444c38398208033097416580190046011c02d80050596099c16e933d00de0d9c31b807700b60b2c0ca82a1226a4324a9181c3052901de1508faa8047008c017d21f04cd008e011805b000a11ecbb3863901d611d4841847d009a00bc0ca8ac905163bd2017c0eb01ed008e01185710025008e017883900b6001403b923d07ae4ce4aff805b0ace046c039847d004653f203bd5ff00b600141658567023601cc23e802302da01da058c47d0045029e000866080ff1acc02d82cb24fe5d9c025807f1e3a3c4c12f852107163c3c08f899511ee5a8a03fc05b0d6649fc3f797670c720bcc01e91250a420a9c47a896700fe0d9c1c5981121ed01fe16586b330e649fa039c6b32ece00dc28d80730a26004c03f824b0096016c31b80a71e3602a40d640a78d663c341658161085a016c1798103223e43dc06882750d2e01f4124874b11f223dc44088690cae029c88e847114b501fe359927e80e7016c03940779d66149c623405f80b60b2c0a1809e805f11dc017405781ea0292017c05b059608dc0a1847b0075004e017805727c20b2c02f80c500b6004c3e993b708ee553c03b8f150162046c29485010e923c6a03bc01300ae0b2c9f080fe80af4f8416580c504ba015a039c0b105e6565202fd33500b6013412e801327c20b2c06280df00af017c93f401380264f840b2401386ce0b2c02b801300b61c1a009d3e100b60b2c0148073000a004c0eb805b07da2d4a009c05b0052004a039c36700af4f8402b816680df00249a140538a86148c0c44039a67200560148005009a00e438a862f002a00ec0008021268a041423f971100a63c5407c8277016a430c03782cb0566446c06083ff08022ec2037c001268a497456b40538012071201cc015007601cc89a40158052001431c842d0076000412983b7009a00841348105006e4c9c47788f9118621a400a87152436394c1518249115601fc16580091e3e19ccaf18aa1031e01bc0e1822500ee00e43c7812d03b24edc029407f820a00a4026921b00024974330812d07322a8a00ac037007600840828269009a00a4002800104a60edc99388ef11f223cc491886912e601fc00a82a32da2441445680a9061e61cc47591571e3e0b2c28d95b52aae578ca09860280ff00ec0008090802b00a4002804d264e23cc4b9843d08fe00ec0108105000201fc165925d2686125c00a80f505ca128cbc282e326120c1203fca0d0c0618143b590808077036c01d9035051e401c03f92ff244101fe06d803b009a00a4002807f205240d438a828f200e00dc99388ef118619ac97f839903f63694818854905c652fca6e84a30d5e4cec07a8ee12ab60994819403b853201fc01681af0052001489a8fab264e23e4453803b01a1036e23f807f80520074026811308da036c0168ee1206a03d403f40db803a062c02680f501b640d403fc07f0149036e02680f509fe0014178829922825a0c7d580591292227c45288672bc604ec18e40cf81b6033a008c01104c1005e0088016821700440a8401980220062084c0110319035600880d4820f004465a4103802204f207dc011052103b6008824681d7004411440df80220bb206dc01105d103360088d4c81970044b8540c78022) (ReplayFast.packedGroup 6 0x49c00d89bc807b00e40318029000a0e2412986d106ce00340e688a311ce00f4aca9309008255241ee87e3082101061d28020807b003412996190a8500e6003825300d5006e99380048027051400d823a800311ec0008a67002500de01b801500720edc01e813307ae0f4c02d809b0196159c08d8771124202240cc8084807b006c01e4039803600e401ec0ab00e202fa01cd50b0072159c922810880730c3413380392a1604cc04780ad081a017a01cc3c300bd00de2af8037003601c405540378036157c05f401b8036026a00fc1b900b5006e03880a5002a107403186eb007a006c01b809b0bd6012c07d83c9099e19f400f8038803719f400a86eb00c6006cbfb84cf007a0974020804480970974ae64045ab9a0b1c02d403d806e00f402084cf002a1bac41580450472034c0b8809501ba2c2401c4045806e133c04d83c9007a010403180150dd619f420e80390176007e415877f16c6007c3ec962c8083026c3cc85eb008203942b94041802a21b4267827e807b00f402d876f023500f602d809b079219f400a86eb10561074031801b0a2600f43bf92310e062d8c00f962d027204d44d087d9126a2f342bc874f2cea13e201ec037099e00e62aa8232806f018c00d8209002900c6a238014805f0f2c02d402d81420f2405c40278016133c017402587ae016a00dc22d01350056154815f2bfe018c154801502e24cd46798cf7012e19f45378a6b099e089c00685690666371c67886e70eda1da4039401585520034642805102bd000e23d80032731003e00a80b1001d0056058924500c611ec009c00300b5003e031847b0abe159c03b8152801700941e483bf0165001e031800f000e09743f7400780162b7c005830f000e003400a825d009a00149358013014a180c34280f8802b0054005804b08e20974013802d00364d6cc09401b8016012c09182f70a5a003c006819b0342006c077858d037e020c0248254805b4cd40194027801e09740028471002a001c0068027227e4434895913d0a2a5a5411f88f50c12259c916402784ba0014003800b061e0054238800f24d6009c3878713016200340168e3d222a3c4488591130326280c28a9695047e12042a088ef11f21a5434c8843124621a410290bf2baa244c04c84a30f8e1282016c2a1000d009e006860312ee23dc4cc82a122150056007801500521fba00ad335001602a400780b1002a11dc10d83b7034604c408d809b0ace15540138d9d1b4651c46c7402780521fda005c00b01624032005c007001e02c40068029005a001481993d3002a11dc81480370a4208fcb7b86090cfa53fa003c0b1000e40d4016900c800f001c26380b1001e456c729800d0262094c18784771e3e44d40188027076e00a400080a9000a1b2c0b7805b22ae086c22380412dee1d2447788f50d2a1a4c49189672ca620a400f87290efe260ca9284f7119a002c1378384804f09740589117000e11dc89a84c7000a18e44cc88f511e6259c4b980390496009c8824039801e02c48ad8e53001a144c2969157136a1d24b2989b90d2a1a4c0e940278162003c01380050c72456c1b387ef0a426042013c0b1004d001e058825d002a445c0488021013e001a013c05b06d20342003c30f1e3e012c002804d001a44d431c8aa1000e11fc03a80672209003e058800f0bee00e2007c5370162003412e8005004e0c3c0078015009a00f4040862f023601144cc88f111e6211c4b986030d8218143b4867e808b01140ff8f14808b020402b403d84ba009c007804d0162005429b824b000a441488b800703fe44d2003c30f1e3e003431c8aa11332001c00588ef1592230c1e183bd2cd1003e29b802726f20c3c12e80050162003400791351e3e18e44cc803d2292079408d851b22ad003e12e8537004e4de4935824b061e012c0028471001e00cc2c481e5096a12dc07780591e2a015488d803111fe07cc861808b2b6201140f58a73027d016612e937924d6266447788430066128c08d95d50a3644f2007c25d24d6009c18780050a6e0a0c0078059133223bc04e88432baa44e202cd12d1e2a44ac34b807d0381003e141825d24d614dc013824b061e001400680a31c8644b478a912b21f21a5c018807d0cae016425684af0492029c430896f2bc2555494a86c501e2070c38987d30ba215d4395890f10a2003c4408117022a1d443a68262814f092402c86571086225c55a953b0e8644c429f8a28814714dc0138999013a14dc12590fd0542443c000911f06de016a04ec25d000a1a5c125830f001a23bc01e8f0f1e2e092432b874b112d00f647c8869007a093a013c25d000a02c40488477023a11c4013902b206a40a4770805904ea23bc4218955094600ca048c0b100764032046c0ab02ba0a6c16198968103097400940778a1a01da03fc00100b5010e99a813304ba010c0d886cd2e3606042e581e6805f00bcafb407b81b201ba011c0230792026a03bc39301d2016a037c1b100b501ae1dc839700b5017e922805ba66a087402d80710ad2026a02dcd15001a01ac68d82ad045e144c0378d1f00e2016c5e4805f025501be006806b2bfe0c9a035c06f00d601dcaff944d1a3e1da4626407780de0c64035c05100d501be0378d1f2bfe01dc037833080ef070c2898d1b0b52175c0b3806303c63ea2039c5a90ec61e8c71096130dca))) (q (ReplayFast.packedGroup 5 0x11f457a801f266a00d407d80630035004e037807f0112030c01896a48017001c00e935b0016007419680130702052a009c37704cd002e00e800b002a004c037401580da017c00e93390016022c2b94013867e01b402f9339015e0124010900d0ae6002413484231022108410a82a5247e1544aa4801500c6006404d86eb00e20c4c00988bb077a28f2005c01d084620842108223015e0124152949b004209a4c4e800b0ace4ce40319777013e012c23f8029098e1bac18988bf25e2254c4bf82f9259e0914015807101190096412828b004900a601b802c804b1bac20e94eb00e2267c3ed827d040d006601b803c80170074040802500da01cc04180090ace02bc16580290032002c19e80228033144c0a581ff053e1b2c00c91a280530074012806d00e60204041989d0ace02bc002804b16360a840434025a01a00760578025009200a400e8063046a4e2445a80930012314cc6a80470c3e01da00ec01d004a38ec9f08029247a204c4078235309a0144033802f001207c4aef81f8805f02bc024805727c2050424380bd064201f4168812903ea011496c95dc805302bc0128049046a6134017807f0282008491f86a900c200cc62a86af245e01d439082210062186403c402580c6009401088b5020a024a012c063003a0094014933500fe050402683170076175c029811a803b159c2b4801d029a00841d28093053e0a1a00ec513015e0b2c017807f0282017400e86350a8606bc22288f911d22bac03787e30a02105c208874303860f7415e8364803b01fc00e8140807701fc026803f003e4cd43e9804f015e1fdc29385010e9200ec2b980410a9a010a025c0af009600247888513000a0b2c0a591170c5e027c885814f221100de184803680270c2400940438086016a045c0e500b5006e00d833881130c24093805a802f005c02d407980f2016a00ad8f1002902161b3812a8107016c0bc8014810327bc00a407d802a0d9c7b5407786ce5ce203ac30921d501ce746801480db623402d406786ce535c00a405984b6016a02bc2b70029015612c805a809f006c814404d80363d82025c01b2049011e18482c8808b039c00a4041803640c201ec047017100e600d80fd201d00ae05c867d1851006e00d8007007201ba014c3d500b5006e129801b08f6403400d801d007a094c00d847b07aa00a402e8aeb0fc64cd41eb8041001a0c9403181070056013c038867d181500f600d801d04ba016c129806c8037006c02d80070073094c14988b4803700f400d847508fa540499a80ce8037001c031801b00b6094c45a401b80c600e41c4802904a61b441b3800d039a229447b81af007a) (q (ReplayFast.packedGroup 3 0x1e006815f001e57fc00485690ede001a001c0630005003e036815e80030034000400b8002002c032800e80030004083401180020212007c0011949002e0008cda8013000466940078002330a002c00101ad000e00387068003001c00280010016018c00140058016000400780af267201ac03d80cd0022016402a80eb0cce01b4002989d084201240398467042a085c0318029002e01a415c802316360a240138024800b002c000806b001211ec05782cb00c6052c002910b1e224424ac081688003002c3d9800b0026018c0004013800e004c03188b48027002c23d807f000e004c01c811b001601fc0038013015e) (ReplayFast.packedGroup 1 0x266a00340028001001a057caff800f00060f44003986d129e2674004944d00150026006800f02be57fc3e985690021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39049 : (runProg 6 (evenMask 217) (s39049,get4 s39049 0) p39049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h4 h20 h38 h58 h88 h94 h96 h100 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3238 63),Z7167,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4074,Z7799,(R u15 Z731 15)⟩,⟨Z1507,(R (R Z5022 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2504,Z6107,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z207 1),Z3430,(R Z7310 u88 88),(R u1 Z207 1)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4376,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1871,Z5313,Z1871,Z1871⟩,⟨Z2678,(R Z6523 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3647,(R Z7495 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1125 u88 88),Z4733,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2116,Z5502,Z2116,Z2116⟩,⟨(R u127 Z2846 127),(R Z6932 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3827,Z7603,(R u79 Z544 79)⟩,⟨(R u58 Z1307 58),Z4848,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2326,(R (R Z5799 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u63 Z3025 63),Z7066,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3264,Z7200,(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4128,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5047,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2535 113),Z6199,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z258,Z3491,(R Z7349 u94 94),Z258⟩,⟨(R u20 (R u4 Z990 4) 20),Z4466,(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨Z1923,Z5348,Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6591,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3696,(R (R Z7515 u88 88) u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4759 u38 38) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u58 Z2153 58),(R (R Z5558 u38 38) u102 102),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z2880,(R Z6957 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u108 Z604 108),Z3863,Z7646,(R u108 Z604 108)⟩,⟨Z1364,Z4893,Z1364,Z1364⟩,⟨Z2354,(R (R Z5815 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u58 Z3084 58),(R Z7086 u88 88),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z7224,(R u1 Z44 1)⟩,⟨Z811,Z4180,Z811,Z811⟩,⟨(R (R Z1734 u36 36) u38 38),Z5099,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),(R (R Z6359 u88 88) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3543,(R (R Z7400 u88 88) u94 94),(R Z295 u102 102)⟩,⟨Z1070,(R (R Z4608 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2027,Z5398,Z2027,Z2027⟩,⟨(R Z2776 u38 38),Z6703,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z480,Z3742,(R Z7536 u88 88),Z480⟩,⟨Z1236,Z4794,Z1236,Z1236⟩,⟨Z2203,(R (R Z5618 u38 38) u102 102),Z2203,Z2203⟩,⟨(R Z2911 u88 88),(R Z6989 u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z669,Z3894,(R Z7698 u94 94),Z669⟩,⟨Z1404,Z4918,Z1404,Z1404⟩,⟨Z2381,Z5849,Z2381,Z2381⟩,⟨(R u127 Z3152 127),Z7105,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,Z7265,(R u65 Z127 65)⟩,⟨(R Z912 u84 84),Z4302,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1799 100),(R (R Z5161 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2619,Z6423,Z2619,Z2619⟩⟩,⟨⟨(R u79 Z341 79),Z3596,Z7447,(R u79 Z341 79)⟩,⟨Z1087,Z4678,Z1087,Z1087⟩,⟨Z2064,Z5428,Z2064,Z2064⟩,⟨(R Z2805 u102 102),(R Z6903 u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z505,Z3773,(R Z7567 u94 94),Z505⟩,⟨Z1285,Z4820,Z1285,Z1285⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u58 Z2966 58),(R Z7039 u88 88),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z697,Z4020,Z7735,Z697⟩,⟨Z1453,(R (R Z4970 u38 38) u102 102),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6043,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u58 Z3194 58),Z7133,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3244 63),Z7175,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4092,Z7828,(R u15 Z735 15)⟩,⟨Z1517,(R (R Z5026 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u49 Z2518 49),(R Z6125 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3451,(R Z7316 u88 88),(R u65 Z221 65)⟩,⟨(R u20 Z977 20),Z4400,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1892 u38 38),Z5321,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2685 100),Z6537,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3663,(R (R Z7501 u88 88) u94 94),(R (R Z405 u68 68) u88 88)⟩,⟨Z1129,Z4738,Z1129,Z1129⟩,⟨Z2130,Z5506,Z2130,Z2130⟩,⟨(R u127 Z2852 127),Z6942,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3831,Z7614,(R u79 Z556 79)⟩,⟨Z1317,(R (R Z4871 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2330,(R (R Z5803 u38 38) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3049 127),Z7072,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),(R Z7205 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4138,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5052,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2539 113),Z6219,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3498,Z7356,(R Z270 u38 38)⟩,⟨Z1038,Z4496,Z1038,Z1038⟩,⟨Z1983,Z5360,Z1983,Z1983⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3703,(R (R Z7520 u88 88) u94 94),(R u65 Z449 65)⟩,⟨(R Z1181 u95 95),Z4764,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2163 108),Z5568,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2884,Z6965,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z621 15),Z3873,Z7669,(R u15 Z621 15)⟩,⟨Z1375,Z4898,Z1375,Z1375⟩,⟨Z2361,Z5824,Z2361,Z2361⟩,⟨Z3106,(R Z7091 u88 88),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,Z7235,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4188,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1752 100),Z5111,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2573 113),(R Z6371 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3560,(R Z7408 u88 88),(R Z299 u102 102)⟩,⟨Z1075,(R (R Z4616 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2038,Z5402,Z2038,Z2038⟩,⟨Z2781,Z6888,Z2781,Z2781⟩⟩,⟨⟨Z484,Z3756,(R Z7543 u88 88),Z484⟩,⟨Z1260,Z4798,Z1260,Z1260⟩,⟨(R u108 Z2217 108),(R (R Z5623 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6994,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z679,Z3959,(R Z7705 u94 94),Z679⟩,⟨(R u20 Z1414 20),Z4938,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2390,Z5856,Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z7112,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3380,Z7276,(R Z139 u68 68)⟩,⟨Z917,Z4324,Z917,Z917⟩,⟨Z1817,Z5173,Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6455,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z349,Z3604,Z7470,Z349⟩,⟨Z1091,Z4692,Z1091,Z1091⟩,⟨(R u100 Z2075 100),Z5440,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z2814 63),Z6910,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z509,Z3792,(R Z7581 u94 94),Z509⟩,⟨Z1289,Z4826,Z1289,Z1289⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5698,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u58 Z2977 58),Z7043,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z708,Z4036,Z7746,Z708⟩,⟨Z1470,(R (R Z4982 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6055,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,Z7139,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3249 127),Z7181,(R u65 Z19 65)⟩,⟨(R u15 Z741 15),Z4106,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1522 u32 32),Z5036,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2527 113),Z6139,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3458,Z7322,(R u65 Z232 65)⟩,⟨(R u20 Z981 20),Z4420,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1897,Z5326,Z1897,Z1897⟩,⟨Z2700,Z6555,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R Z7505 u88 88),(R u1 Z414 1)⟩,⟨Z1148,Z4747,Z1148,Z1148⟩,⟨Z2135,(R (R Z5523 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2862,(R Z6947 u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u4 Z567 4),Z3845,Z7621,(R u4 Z567 4)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z4875 u38 38) u102 102),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2343,(R (R Z5807 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3061 127),Z7076,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u127 Z3292 127),(R Z7209 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u79 Z785 79),(R (R Z4154 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6283,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨Z275,Z3517,Z7363,Z275⟩,⟨Z1048,Z4510,Z1048,Z1048⟩,⟨Z2001,(R (R Z5385 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2750,Z6639,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3718,(R Z7525 u88 88),Z459⟩,⟨(R u20 Z1188 20),Z4784,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2169,Z5580,Z2169,Z2169⟩,⟨Z2896,(R Z6971 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z646 79),Z3879,(R Z7688 u94 94),(R u79 Z646 79)⟩,⟨(R Z1390 u95 95),Z4902,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2371,Z5832,Z2371,Z2371⟩,⟨(R u108 Z3116 108),(R Z7096 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3326,(R Z7242 u94 94),(R Z87 u68 68)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4262,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),Z5120,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,(R Z6387 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z315 15),Z3575,Z7421,(R u15 Z315 15)⟩,⟨Z1079,Z4640,Z1079,Z1079⟩,⟨(R (R Z2051 u36 36) u38 38),Z5412,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2792,Z6893,Z2792,Z2792⟩⟩,⟨⟨Z492,Z3761,(R Z7549 u88 88),Z492⟩,⟨Z1268,(R (R Z4804 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2241,Z5647,Z2241,Z2241⟩,⟨(R u49 Z2930 49),Z6999,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z687,Z3986,(R Z7714 u94 94),Z687⟩,⟨(R u96 Z1426 96),Z4950,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2397,Z5865,Z2397,Z2397⟩,⟨Z3175,(R Z7122 u94 94),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3405,Z7290,(R u20 (R u4 Z158 4) 20)⟩,⟨Z960,(R (R Z4336 u38 38) u102 102),Z960,Z960⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5177,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2635 113),(R Z6493 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u4 Z364 4),Z3633,Z7484,(R u4 Z364 4)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z2095,(R (R Z5474 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u63 Z2823 63),Z6915,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3811,(R Z7586 u94 94),(R u15 Z518 15)⟩,⟨Z1296,Z4835,Z1296,Z1296⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5790 u38 38) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u58 Z2984 58),(R Z7054 u88 88),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R Z718 u94 94),Z4046,Z7752,(R Z718 u94 94)⟩,⟨Z1491,Z4989,Z1491,Z1491⟩,⟨(R Z2477 u44 44),Z6067,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R (R Z3225 u94 94) u122 122),Z7149,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3254 127),(R Z7188 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4116,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5042,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6159,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3465,Z7340,(R u65 Z239 65)⟩,⟨(R u20 (R u4 Z986 4) 20),Z4450,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1918 u102 102),Z5337,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3690,(R Z7510 u88 88),(R u1 Z426 1)⟩,⟨Z1155,Z4752,Z1155,Z1155⟩,⟨Z2143,(R (R Z5554 u38 38) u102 102),Z2143,Z2143⟩,⟨Z2873,(R Z6952 u88 88),Z2873,Z2873⟩⟩,⟨⟨Z594,Z3854,(R Z7636 u94 94),Z594⟩,⟨Z1341,Z4888,Z1341,Z1341⟩,⟨Z2348,(R (R Z5811 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3071,(R Z7082 u88 88),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u96 Z3297 96) 127),Z7215,(R u1 Z40 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4172,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5085,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6323,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z285,Z3536,Z7385,Z285⟩,⟨Z1057,(R (R Z4598 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2015,(R (R Z5389 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2762,Z6663,Z2762,Z2762⟩⟩,⟨⟨Z471,Z3733,(R Z7531 u88 88),Z471⟩,⟨(R u20 Z1195 20),(R (R Z4790 u38 38) u102 102),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u108 Z2177 108),(R (R Z5589 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2907 u88 88),(R Z6982 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),Z3883,(R Z7693 u94 94),(R u79 Z657 79)⟩,⟨(R u20 Z1396 20),Z4908,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2375,Z5839,Z2375,Z2375⟩,⟨(R u63 Z3127 63),Z7100,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,Z7250,(R u4 (R u1 Z92 1) 4)⟩,⟨Z907,(R (R Z4279 u38 38) u102 102),Z907,Z907⟩,⟨Z1791,(R (R Z5157 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6405 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3589,(R Z7442 u94 94),(R u79 Z331 79)⟩,⟨Z1083,Z4660,Z1083,Z1083⟩,⟨(R (R Z2056 u36 36) u38 38),Z5416,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2801,Z6898,Z2801,Z2801⟩⟩,⟨⟨Z498,Z3765,(R Z7555 u88 88),Z498⟩,⟨Z1277,Z4812,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5651,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u113 Z2955 113),Z7031,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z691,Z4000,(R Z7728 u94 94),Z691⟩,⟨(R u96 Z1439 96),Z4962,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨Z3185,Z7128,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3415,Z7304,(R u1 Z199 1)⟩,⟨(R Z965 u84 84),Z4360,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1856 100),Z5187,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2652,(R Z6507 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u4 Z372 4),Z3641,(R Z7491 u88 88),(R u4 Z372 4)⟩,⟨Z1112,Z4724,Z1112,Z1112⟩,⟨Z2108,(R (R Z5480 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z2834 127),Z6922,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3817,Z7595,(R u15 Z531 15)⟩,⟨(R u58 Z1303 58),Z4843,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2301,(R (R Z5795 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u58 Z2990 58),Z7061,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R Z722 u94 94),Z4060,Z7763,(R Z722 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4999,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u108 Z2492 108),Z6087,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R (R Z3229 u94 94) u122 122),Z7155,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3239 63),Z7170,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4076,Z7819,(R u15 Z732 15)⟩,⟨Z1508,(R (R Z5023 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R Z6115 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3432,(R Z7311 u88 88),(R u1 Z212 1)⟩,⟨(R u20 Z974 20),(R (R Z4388 u38 38) u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1886,Z5314,Z1886,Z1886⟩,⟨(R u100 Z2679 100),(R Z6525 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z401 u68 68),Z3649,(R Z7497 u88 88),(R Z401 u68 68)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4735,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2121,Z5503,Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R Z6935 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3828,Z7605,(R u79 Z550 79)⟩,⟨(R u58 Z1308 58),(R (R Z4868 u38 38) u102 102),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2327,(R (R Z5800 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3036 63),(R Z7068 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3265 63),(R Z7202 u88 88),(R u65 Z28 65)⟩,⟨Z758,Z4132,Z758,Z758⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5048,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2536 113),Z6203,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z261,Z3493,(R Z7350 u94 94),Z261⟩,⟨(R u20 Z992 20),Z4468,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1977,Z5349,Z1977,Z1977⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3697,(R (R Z7516 u88 88) u94 94),(R u65 Z441 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4761,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2154,Z5562,Z2154,Z2154⟩,⟨Z2881,(R Z6960 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u108 Z607 108),Z3864,Z7649,(R u108 Z607 108)⟩,⟨Z1366,Z4894,Z1366,Z1366⟩,⟨Z2355,(R (R Z5816 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u58 Z3086 58),(R Z7087 u88 88),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,(R Z7227 u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4182,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5106 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R Z6361 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3553,(R Z7401 u88 88),(R Z296 u102 102)⟩,⟨Z1071,(R (R Z4612 u38 38) u102 102),Z1071,Z1071⟩,⟨Z2028,Z5399,Z2028,Z2028⟩,⟨(R Z2777 u38 38),Z6884,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z481,Z3745,(R Z7537 u88 88),Z481⟩,⟨Z1248,Z4795,Z1248,Z1248⟩,⟨Z2204,(R (R Z5619 u38 38) u102 102),Z2204,Z2204⟩,⟨Z2912,(R Z6990 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z671,Z3902,(R Z7699 u94 94),Z671⟩,⟨(R u20 Z1408 20),Z4919,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2384,Z5852,Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R Z7107 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,Z7272,(R u65 Z128 65)⟩,⟨(R Z913 u84 84),Z4306,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1800 100),(R (R Z5162 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2621 113),Z6437,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3598,Z7449,(R u79 Z343 79)⟩,⟨Z1088,Z4680,Z1088,Z1088⟩,⟨Z2066,Z5430,Z2066,Z2066⟩,⟨Z2806,Z6904,Z2806,Z2806⟩⟩,⟨⟨Z506,Z3774,(R Z7578 u94 94),Z506⟩,⟨Z1286,Z4822,Z1286,Z1286⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5678 u38 38) u102 102),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u58 Z2968 58),Z7040,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨Z702,Z4024,Z7737,Z702⟩,⟨Z1454,Z4976,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6047 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u58 Z3195 58),Z7134,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3245 63),Z7176,(R u1 Z12 1)⟩,⟨(R u15 Z736 15),Z4098,Z7849,(R u15 Z736 15)⟩,⟨Z1518,(R (R Z5027 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2524 49),(R Z6127 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3452,(R Z7317 u88 88),(R u65 Z225 65)⟩,⟨(R u20 (R u4 Z978 4) 20),Z4406,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨(R Z1893 u38 38),Z5323,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2687 100),Z6539,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z406,Z3665,(R Z7502 u88 88),Z406⟩,⟨Z1130,(R (R Z4742 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2131,Z5507,Z2131,Z2131⟩,⟨Z2855,Z6943,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z557 79),Z3832,Z7615,(R u79 Z557 79)⟩,⟨Z1322,(R (R Z4872 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2338,(R (R Z5804 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z7073,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3270 63),(R Z7206 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4140,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1659,Z5053,Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6223,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3508,Z7358,(R Z271 u38 38)⟩,⟨Z1044,Z4498,Z1044,Z1044⟩,⟨Z1984,(R (R Z5382 u38 38) u102 102),Z1984,Z1984⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3704,(R Z7522 u88 88),(R u65 Z450 65)⟩,⟨(R u20 Z1183 20),Z4765,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 Z2164 108),Z5569,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2885,Z6967,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z622 15),Z3874,Z7671,(R u15 Z622 15)⟩,⟨Z1376,Z4899,Z1376,Z1376⟩,⟨Z2364,Z5826,Z2364,Z2364⟩,⟨(R u108 Z3107 108),(R Z7092 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R Z7239 u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4254,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1753 100),Z5112,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2574 113),(R Z6373 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z300,Z3561,(R Z7409 u88 88),Z300⟩,⟨Z1076,(R (R Z4620 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2039,Z5404,Z2039,Z2039⟩,⟨Z2783,(R Z6890 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z485,Z3758,(R Z7544 u88 88),Z485⟩,⟨Z1262,Z4799,Z1262,Z1262⟩,⟨(R u108 Z2218 108),(R (R Z5624 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6995,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z682,Z3976,(R Z7708 u94 94),Z682⟩,⟨(R u96 Z1421 96),(R (R Z4943 u38 38) u102 102),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2393,Z5859,Z2393,Z2393⟩,⟨(R u127 Z3164 127),(R Z7118 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3395,Z7279,(R u4 Z146 4)⟩,⟨(R u20 Z922 20),(R (R Z4333 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1845 100),Z5174,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2632 113),Z6471,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z353,Z3613,Z7472,Z353⟩,⟨Z1092,Z4696,Z1092,Z1092⟩,⟨(R Z2080 u102 102),(R (R Z5445 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2815 63),Z6911,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z510,Z3794,(R Z7582 u94 94),Z510⟩,⟨(R u58 Z1292 58),(R (R Z4829 u38 38) u102 102),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5702,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u58 Z2978 58),Z7046,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z710,Z4038,Z7748,Z710⟩,⟨Z1471,Z4985,Z1471,Z1471⟩,⟨Z2454,(R Z6059 u94 94),Z2454,Z2454⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3250 127),Z7184,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),Z4108,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1523 u32 32),Z5037,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2528 113),Z6143,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3460,Z7328,(R u65 Z233 65)⟩,⟨(R u20 (R u4 Z982 4) 20),Z4424,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1911,(R (R Z5331 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2701 49),Z6559,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3686,(R Z7506 u88 88),(R u1 Z415 1)⟩,⟨Z1151,Z4748,Z1151,Z1151⟩,⟨Z2136,Z5525,Z2136,Z2136⟩,⟨Z2870,(R (R Z6948 u88 88) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u4 Z576 4),Z3847,Z7627,(R u4 Z576 4)⟩,⟨(R Z1338 u122 122),Z4879,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2344,(R (R Z5808 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3062 127),Z7078,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u127 Z3293 127),(R Z7211 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u79 Z786 79),(R (R Z4156 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5073,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6295 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z276,Z3521,Z7374,Z276⟩,⟨Z1051,Z4512,Z1051,Z1051⟩,⟨Z2004,(R (R Z5386 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2753,Z6643,Z2753,Z2753⟩⟩,⟨⟨Z460,Z3719,(R Z7527 u88 88),Z460⟩,⟨(R u20 Z1189 20),Z4785,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2171,Z5581,Z2171,Z2171⟩,⟨Z2897,Z6975,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z647 79),Z3880,(R Z7689 u94 94),(R u79 Z647 79)⟩,⟨(R Z1392 u95 95),Z4903,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2372 u38 38),Z5834,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3117 108),Z7097,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z7244 u94 94),Z88⟩,⟨Z864,Z4266,Z864,Z864⟩,⟨(R Z1787 u36 36),Z5123,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6389 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3577,(R Z7434 u94 94),(R u15 Z318 15)⟩,⟨Z1080,Z4644,Z1080,Z1080⟩,⟨(R (R Z2052 u36 36) u38 38),Z5413,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2794,Z6894,Z2794,Z2794⟩⟩,⟨⟨Z495,Z3762,(R Z7550 u88 88),Z495⟩,⟨Z1271,Z4809,Z1271,Z1271⟩,⟨(R u108 Z2269 108),Z5648,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2932 49),Z7018,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z688,Z3988,(R Z7715 u94 94),Z688⟩,⟨(R u96 Z1427 96),Z4951,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2398 u102 102),Z5867,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,(R Z7124 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u36 36),Z3408,(R Z7293 u88 88),(R (R u4 Z163 4) u36 36)⟩,⟨Z961,Z4348,Z961,Z961⟩,⟨(R u100 Z1850 100),Z5178,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2636 113),(R Z6495 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3635,Z7486,(R u4 Z365 4)⟩,⟨Z1096,Z4716,Z1096,Z1096⟩,⟨Z2096,(R (R Z5477 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u63 Z2824 63),Z6917,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z519 15),Z3813,Z7590,(R u15 Z519 15)⟩,⟨(R u58 Z1297 58),Z4836,(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u108 Z2291 108),(R (R Z5792 u38 38) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u58 Z2986 58),Z7055,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z719,Z4050,Z7755,Z719⟩,⟨(R (R Z1494 u94 94) u95 95),Z4990,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2478,Z6071,Z2478,Z2478⟩,⟨(R (R Z3226 u94 94) u122 122),Z7150,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3257 127),(R Z7191 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4118,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5043,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6163,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z244,Z3467,(R Z7343 u94 94),Z244⟩,⟨(R u20 (R u4 Z987 4) 20),Z4454,(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨(R Z1919 u102 102),Z5339,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),Z6575,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z429,Z3691,(R (R Z7512 u88 88) u94 94),Z429⟩,⟨Z1167,Z4753,Z1167,Z1167⟩,⟨(R u58 Z2144 58),(R (R Z5555 u38 38) u102 102),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z2874,(R Z6953 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z595 108),Z3858,(R Z7639 u94 94),(R u108 Z595 108)⟩,⟨Z1355,Z4890,Z1355,Z1355⟩,⟨Z2349,(R (R Z5812 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u58 Z3073 58),(R Z7083 u88 88),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3298 127),(R Z7216 u94 94),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4174,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),Z6339,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z287,Z3539,Z7392,Z287⟩,⟨Z1058,(R (R Z4600 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2016,Z5393,Z2016,Z2016⟩,⟨Z2768,Z6667,Z2768,Z2768⟩⟩,⟨⟨Z472,Z3735,(R Z7532 u88 88),Z472⟩,⟨Z1198,Z4791,Z1198,Z1198⟩,⟨Z2180,Z5594,Z2180,Z2180⟩,⟨(R Z2908 u88 88),(R Z6983 u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),Z3884,(R Z7694 u94 94),(R u79 Z658 79)⟩,⟨Z1398,(R (R Z4912 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2377,Z5843,Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z7101,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z7251,(R u1 Z101 1)⟩,⟨Z908,(R (R Z4280 u38 38) u102 102),Z908,Z908⟩,⟨(R u100 Z1796 100),(R (R Z5158 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2606 49),(R Z6407 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3591,Z7444,(R u79 Z334 79)⟩,⟨Z1084,Z4668,Z1084,Z1084⟩,⟨(R u100 Z2061 100),Z5417,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2802 u102 102),Z6899,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z502,Z3767,(R Z7561 u88 88),Z502⟩,⟨Z1280,Z4814,Z1280,Z1280⟩,⟨(R u108 Z2274 108),Z5652,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2956 113),Z7032,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,Z4002,(R Z7730 u94 94),Z693⟩,⟨(R Z1444 u84 84),Z4963,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3186,Z7129,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3417,(R Z7307 u88 88),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),Z4364,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5188,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u20 Z2656 20),(R Z6511 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z377,Z3642,(R Z7492 u88 88),Z377⟩,⟨Z1121,Z4726,Z1121,Z1121⟩,⟨Z2109,Z5484,Z2109,Z2109⟩,⟨(R u127 Z2837 127),Z6928,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z536,Z3820,Z7597,Z536⟩,⟨(R u58 Z1304 58),Z4845,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2302,(R (R Z5796 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u58 Z2991 58),Z7062,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R Z723 u94 94),Z4064,Z7764,(R Z723 u94 94)⟩,⟨(R Z1499 u95 95),Z5000,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u108 Z2493 108),Z6091,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3233 63),Z7156,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3241 63),Z7173,(R u1 Z5 1)⟩,⟨(R u15 Z733 15),(R (R Z4086 u38 38) u102 102),Z7820,(R u15 Z733 15)⟩,⟨Z1509,(R (R Z5024 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6119,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3434,(R Z7313 u88 88),(R u1 Z213 1)⟩,⟨(R u20 Z975 20),Z4392,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1887,(R (R Z5318 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u100 Z2681 100),(R Z6527 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z403 u88 88),Z3651,(R Z7498 u88 88),(R Z403 u88 88)⟩,⟨(R Z1127 u94 94),Z4736,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2122,Z5504,Z2122,Z2122⟩,⟨(R u127 Z2849 127),Z6936,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3829,Z7610,(R u79 Z551 79)⟩,⟨Z1309,(R (R Z4869 u38 38) u102 102),Z1309,Z1309⟩,⟨Z2328,(R (R Z5801 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3037 63),Z7069,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3266 63),(R Z7203 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4134,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5050,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6207,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z268,Z3495,(R Z7351 u94 94),Z268⟩,⟨Z1023,(R (R Z4480 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1978,Z5351,Z1978,Z1978⟩,⟨(R u113 Z2733 113),Z6603,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3699,(R (R Z7518 u88 88) u94 94),(R u65 Z446 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4762,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u58 Z2155 58),Z5563,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z2882,Z6962,Z2882,Z2882⟩⟩,⟨⟨(R u108 Z610 108),Z3866,Z7660,(R u108 Z610 108)⟩,⟨Z1369,Z4895,Z1369,Z1369⟩,⟨Z2358,Z5817,Z2358,Z2358⟩,⟨(R Z3096 u44 44),(R Z7088 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,Z7231,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4184,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),Z5108,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6363 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3557,(R Z7404 u88 88),(R Z297 u102 102)⟩,⟨Z1072,(R (R Z4613 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2029,Z5400,Z2029,Z2029⟩,⟨(R Z2778 u38 38),Z6886,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z482,Z3746,(R Z7539 u88 88),Z482⟩,⟨Z1257,Z4796,Z1257,Z1257⟩,⟨(R Z2212 u44 44),(R (R Z5621 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6992,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z676,Z3914,(R Z7701 u94 94),Z676⟩,⟨(R u20 Z1409 20),Z4920,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2386,Z5853,Z2386,Z2386⟩,⟨(R u127 Z3154 127),Z7108,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3376,Z7274,(R u65 Z129 65)⟩,⟨(R Z914 u84 84),Z4310,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1808,(R (R Z5163 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6441,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3601,Z7450,(R u79 Z344 79)⟩,⟨Z1089,Z4684,Z1089,Z1089⟩,⟨(R u100 Z2073 100),(R (R Z5434 u38 38) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z2808 63),(R Z6906 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z507,Z3787,(R Z7579 u94 94),Z507⟩,⟨Z1287,Z4823,Z1287,Z1287⟩,⟨(R u108 Z2280 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u58 Z2972 58),Z7041,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨Z704,Z4028,Z7739,Z704⟩,⟨Z1456,Z4978,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6049,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u58 Z3196 58),Z7135,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3247 63),(R Z7177 u94 94),(R u1 Z14 1)⟩,⟨(R u15 Z737 15),Z4100,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1519,(R (R Z5028 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,(R Z7318 u88 88),(R u65 Z226 65)⟩,⟨(R u20 Z979 20),Z4408,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1894 u38 38),Z5324,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2690 100),Z6543,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3668,(R Z7503 u88 88),(R u1 Z408 1)⟩,⟨Z1132,Z4744,Z1132,Z1132⟩,⟨Z2133,Z5518,Z2133,Z2133⟩,⟨Z2859,Z6944,Z2859,Z2859⟩⟩,⟨⟨Z562,Z3842,Z7616,Z562⟩,⟨Z1328,(R (R Z4873 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2339,(R (R Z5805 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z7074,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),(R Z7207 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4142,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6227,Z2541,Z2541⟩⟩,⟨⟨(R Z272 u38 38),Z3514,Z7359,(R Z272 u38 38)⟩,⟨Z1045,Z4504,Z1045,Z1045⟩,⟨Z1989,(R (R Z5383 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6623,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3706,(R Z7523 u88 88),(R u65 Z452 65)⟩,⟨Z1185,Z4766,Z1185,Z1185⟩,⟨(R u108 Z2166 108),Z5571,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2886,Z6968,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z634 15),Z3875,Z7682,(R u15 Z634 15)⟩,⟨(R Z1388 u95 95),Z4900,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2367,Z5827,Z2367,Z2367⟩,⟨(R u108 Z3114 108),(R Z7093 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,(R Z7240 u94 94),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4256,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),Z5114,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),(R Z6375 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3566,(R Z7412 u94 94),(R u15 Z308 15)⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨Z2040,Z5407,Z2040,Z2040⟩,⟨Z2788,Z6891,Z2788,Z2788⟩⟩,⟨⟨Z486,Z3759,(R Z7546 u88 88),Z486⟩,⟨Z1265,Z4800,Z1265,Z1265⟩,⟨(R u108 Z2219 108),Z5634,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2927 49),Z6997,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z683,Z3978,(R Z7709 u94 94),Z683⟩,⟨Z1423,Z4948,Z1423,Z1423⟩,⟨(R Z2395 u102 102),Z5861,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),(R Z7120 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),Z3397,Z7287,(R u20 (R u4 Z147 4) 20)⟩,⟨Z935,(R (R Z4334 u38 38) u102 102),Z935,Z935⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5175,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2633 113),Z6479,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u4 Z354 4),Z3620,Z7477,(R u4 Z354 4)⟩,⟨Z1093,Z4710,Z1093,Z1093⟩,⟨Z2083,Z5450,Z2083,Z2083⟩,⟨(R u63 Z2820 63),Z6913,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z511,Z3799,(R Z7584 u94 94),Z511⟩,⟨Z1294,Z4831,Z1294,Z1294⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5703,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u58 Z2979 58),Z7047,(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨Z712,Z4040,Z7750,Z712⟩,⟨Z1473,Z4987,Z1473,Z1473⟩,⟨(R Z2475 u44 44),Z6061,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3217,Z7145,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3251 127),Z7185,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z4110,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1525,Z5038,Z1525,Z1525⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3462,Z7329,(R u65 Z237 65)⟩,⟨(R u20 Z983 20),(R (R Z4436 u38 38) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1912,Z5333,Z1912,Z1912⟩,⟨(R u49 Z2705 49),Z6561,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3688,(R Z7508 u88 88),(R u1 Z420 1)⟩,⟨Z1153,Z4749,Z1153,Z1153⟩,⟨Z2141,(R (R Z5552 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2871,(R Z6949 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z579 4),Z3848,Z7628,(R u4 Z579 4)⟩,⟨(R (R Z1339 u94 94) u122 122),Z4883,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2345,(R (R Z5809 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3063 127),Z7079,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u127 (R u96 Z3294 96) 127),(R Z7212 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4160,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5074,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),Z6311,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z281,Z3522,Z7380,Z281⟩,⟨Z1052,(R (R Z4592 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2006,(R (R Z5387 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2755,Z6647,Z2755,Z2755⟩⟩,⟨⟨Z462,Z3722,(R Z7528 u88 88),Z462⟩,⟨Z1192,Z4786,Z1192,Z1192⟩,⟨(R u108 Z2173 108),Z5583,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2899,Z6979,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z648 79),Z3881,(R Z7690 u94 94),(R u79 Z648 79)⟩,⟨(R Z1393 u95 95),Z4906,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2373 u38 38),Z5835,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3119 u122 122),Z7098,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,(R Z7245 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u20 Z875 20),(R (R Z4277 u38 38) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1788 u36 36),Z5125,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6391 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3578,(R Z7440 u94 94),(R u15 Z320 15)⟩,⟨Z1081,Z4648,Z1081,Z1081⟩,⟨(R (R Z2053 u36 36) u38 38),Z5414,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2797,Z6895,Z2797,Z2797⟩⟩,⟨⟨Z496,Z3763,(R Z7553 u88 88),Z496⟩,⟨Z1273,Z4810,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5649,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u113 Z2952 113),Z7020,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z689,Z3992,(R Z7716 u94 94),Z689⟩,⟨(R u96 Z1432 96),Z4953,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2399 u102 102),Z5869,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u58 Z3182 58),(R Z7125 u94 94),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩⟩,⟨⟨⟨Z194,Z3412,(R Z7296 u94 94),Z194⟩,⟨Z962,Z4354,Z962,Z962⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5183,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2645,(R Z6499 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z366 4),Z3637,(R Z7489 u88 88),(R u4 Z366 4)⟩,⟨Z1108,Z4718,Z1108,Z1108⟩,⟨Z2104,(R (R Z5478 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R Z6918 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3814,Z7593,(R u15 Z525 15)⟩,⟨(R u58 Z1298 58),Z4837,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2295,(R (R Z5793 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u58 Z2987 58),(R Z7057 u94 94),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R Z720 u94 94),Z4052,Z7756,(R Z720 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z4993 u38 38) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2479 u44 44),Z6075,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3227 u94 94),Z7152,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3260 127),Z7195,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4120,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5044,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6179 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z247,Z3488,(R Z7344 u94 94),Z247⟩,⟨(R u20 Z988 20),Z4458,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1920 u102 102),(R (R Z5343 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3692,(R (R Z7513 u88 88) u94 94),(R u65 Z434 65)⟩,⟨Z1168,Z4754,Z1168,Z1168⟩,⟨Z2145,(R (R Z5556 u38 38) u102 102),Z2145,Z2145⟩,⟨Z2875,(R Z6955 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u108 Z601 108),Z3860,(R Z7640 u94 94),(R u108 Z601 108)⟩,⟨Z1362,Z4891,Z1362,Z1362⟩,⟨Z2351,(R (R Z5813 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u58 Z3075 58),(R (R Z7084 u88 88) u94 94),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u96 Z3299 96) 127),Z7220,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4176,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1712,(R (R Z5093 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6353 u88 88),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨Z290,Z3540,Z7395,Z290⟩,⟨Z1063,(R (R Z4604 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2024,Z5394,Z2024,Z2024⟩,⟨(R Z2774 u38 38),Z6691,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z475,Z3737,(R Z7533 u88 88),Z475⟩,⟨(R u20 Z1201 20),Z4792,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2187 u122 122),Z5596,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2909 u88 88),(R Z6985 u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z659 79),Z3885,(R Z7695 u94 94),(R u79 Z659 79)⟩,⟨(R u20 Z1402 20),Z4916,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2378,Z5846,Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z7103,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,Z7254,(R u1 Z104 1)⟩,⟨Z910,Z4290,Z910,Z910⟩,⟨(R u100 Z1797 100),(R (R Z5159 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2608 49),Z6411,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3593,Z7445,(R u79 Z335 79)⟩,⟨Z1085,Z4672,Z1085,Z1085⟩,⟨(R u100 Z2062 100),(R (R Z5422 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2803 u102 102),Z6901,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z503,Z3769,(R Z7562 u88 88),Z503⟩,⟨Z1282,(R (R Z4817 u38 38) u102 102),Z1282,Z1282⟩,⟨(R u108 Z2275 108),(R (R Z5674 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u113 Z2958 113),Z7034,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,(R (R Z4014 u38 38) u102 102),Z7733,Z694⟩,⟨Z1447,Z4964,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6031,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u58 Z3188 58),Z7130,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3418,(R Z7308 u88 88),(R u1 Z201 1)⟩,⟨(R Z967 u84 84),Z4372,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5189,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u20 Z2665 20),(R Z6519 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z383,Z3644,(R Z7493 u88 88),Z383⟩,⟨(R (R Z1123 u88 88) u94 94),Z4728,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2110,Z5490,Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z6929,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,Z7599,(R u79 Z539 79)⟩,⟨Z1305,Z4846,Z1305,Z1305⟩,⟨Z2318,(R (R Z5797 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z727 15),Z4068,Z7766,(R u15 Z727 15)⟩,⟨Z1505,Z5001,Z1505,Z1505⟩,⟨Z2494,Z6095,Z2494,Z2494⟩,⟨(R u63 Z3234 63),Z7159,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3242 63),(R Z7174 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z734 15),(R (R Z4088 u38 38) u102 102),Z7827,(R u15 Z734 15)⟩,⟨Z1510,(R (R Z5025 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6123,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z218,Z3437,(R Z7314 u88 88),Z218⟩,⟨(R u20 (R u4 Z976 4) 20),Z4396,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1891,Z5320,Z1891,Z1891⟩,⟨Z2684,Z6535,Z2684,Z2684⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3661,(R Z7499 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4737,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2128,Z5505,Z2128,Z2128⟩,⟨(R u127 Z2850 127),Z6939,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3830,Z7612,(R u79 Z555 79)⟩,⟨Z1316,(R (R Z4870 u38 38) u102 102),Z1316,Z1316⟩,⟨Z2329,(R (R Z5802 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3045 127),(R Z7071 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3267 63),(R (R Z7204 u88 88) u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4136,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5051,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6211,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3496,Z7355,(R Z269 u38 38)⟩,⟨Z1025,Z4484,Z1025,Z1025⟩,⟨Z1981,(R (R Z5354 u38 38) u102 102),Z1981,Z1981⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3701,(R (R Z7519 u88 88) u94 94),(R u65 Z447 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4763,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u58 Z2156 58),Z5567,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z2883,Z6964,Z2883,Z2883⟩⟩,⟨⟨Z618,Z3868,Z7667,Z618⟩,⟨Z1370,Z4897,Z1370,Z1370⟩,⟨Z2360,Z5819,Z2360,Z2360⟩,⟨(R u108 Z3105 108),(R Z7089 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z7234,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5109,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2571 113),(R Z6367 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3559,(R Z7407 u88 88),(R Z298 u102 102)⟩,⟨Z1074,(R (R Z4615 u38 38) u102 102),Z1074,Z1074⟩,⟨Z2030,Z5401,Z2030,Z2030⟩,⟨(R Z2779 u38 38),(R Z6887 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z483,Z3747,(R Z7542 u88 88),Z483⟩,⟨Z1259,Z4797,Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R (R Z5622 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6993,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨Z677,(R (R Z3938 u38 38) u102 102),(R Z7703 u94 94),Z677⟩,⟨Z1410,Z4937,Z1410,Z1410⟩,⟨Z2387,Z5855,Z2387,Z2387⟩,⟨(R u127 Z3162 127),Z7111,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,Z7275,(R u65 Z130 65)⟩,⟨Z915,Z4320,Z915,Z915⟩,⟨Z1809,(R (R Z5164 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z6443,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3602,Z7451,(R u79 Z346 79)⟩,⟨Z1090,Z4688,Z1090,Z1090⟩,⟨(R u100 Z2074 100),Z5439,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z2811 63),Z6907,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z508,Z3791,(R Z7580 u94 94),Z508⟩,⟨Z1288,Z4825,Z1288,Z1288⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5683,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u58 Z2976 58),(R Z7042 u94 94),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z706,Z4034,Z7745,Z706⟩,⟨Z1464,Z4979,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6051,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,Z7138,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3248 127),Z7178,(R u1 Z18 1)⟩,⟨(R u15 Z739 15),Z4102,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1520,Z5033,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R Z7321 u94 94),(R u65 Z227 65)⟩,⟨(R u20 (R u4 Z980 4) 20),Z4418,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1896 u38 38),Z5325,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u84 84),Z6547,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z411 1),Z3670,(R Z7504 u88 88),(R u1 Z411 1)⟩,⟨Z1145,Z4745,Z1145,Z1145⟩,⟨Z2134,Z5520,Z2134,Z2134⟩,⟨Z2860,(R Z6946 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z565,Z3843,Z7620,Z565⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z4874 u38 38) u102 102),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2342,(R (R Z5806 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3057 127),Z7075,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3291 127),(R Z7208 u88 88),Z35⟩,⟨(R u15 Z767 15),Z4144,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5055,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6255,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3515,Z7360,(R Z273 u38 38)⟩,⟨Z1046,Z4508,Z1046,Z1046⟩,⟨Z1990,(R (R Z5384 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6631,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z455,Z3716,(R Z7524 u88 88),Z455⟩,⟨Z1186,Z4767,Z1186,Z1186⟩,⟨Z2167,Z5577,Z2167,Z2167⟩,⟨Z2888,Z6969,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z645 79),Z3878,Z7683,(R u79 Z645 79)⟩,⟨(R Z1389 u95 95),Z4901,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2369 u38 38),Z5828,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3115,Z7095,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R Z7241 u94 94),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4258,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5118 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2593 u122 122),(R Z6379 u88 88),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z3572,Z7420,(R u15 Z309 15)⟩,⟨Z1078,Z4636,Z1078,Z1078⟩,⟨Z2050,Z5408,Z2050,Z2050⟩,⟨Z2790,Z6892,Z2790,Z2790⟩⟩,⟨⟨Z491,Z3760,(R Z7548 u88 88),Z491⟩,⟨Z1267,Z4801,Z1267,Z1267⟩,⟨(R u108 Z2223 108),Z5640,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u49 Z2929 49),Z6998,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z685,Z3980,(R Z7712 u94 94),Z685⟩,⟨Z1424,Z4949,Z1424,Z1424⟩,⟨(R Z2396 u102 102),Z5863,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),(R Z7121 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z149 4) 20),Z3399,Z7288,(R u20 (R u4 Z149 4) 20)⟩,⟨Z943,(R (R Z4335 u38 38) u102 102),Z943,Z943⟩,⟨(R u100 Z1847 100),Z5176,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2634 113),Z6487,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z356,Z3632,Z7483,Z356⟩,⟨Z1094,Z4712,Z1094,Z1094⟩,⟨Z2084,(R (R Z5473 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u63 Z2821 63),Z6914,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z512,Z3810,(R Z7585 u94 94),Z512⟩,⟨(R u58 Z1295 58),Z4834,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R u108 Z2287 108),(R (R Z5789 u38 38) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u58 Z2981 58),Z7050,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨Z715,Z4044,Z7751,Z715⟩,⟨Z1490,Z4988,Z1490,Z1490⟩,⟨(R Z2476 u44 44),Z6063,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3224 u122 122),Z7146,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3253 127),Z7186,(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4112,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1526 u32 32),Z5041,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3463,Z7330,(R u65 Z238 65)⟩,⟨(R u20 (R u4 Z984 4) 20),Z4448,(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨Z1913,Z5336,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6563,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3689,(R Z7509 u88 88),(R u1 Z423 1)⟩,⟨Z1154,Z4750,Z1154,Z1154⟩,⟨(R u58 Z2142 58),(R (R Z5553 u38 38) u102 102),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z2872,(R Z6950 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z588 u44 44),Z3849,Z7630,(R Z588 u44 44)⟩,⟨(R (R Z1340 u94 94) u122 122),Z4886,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2347,(R (R Z5810 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3068,Z7080,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u127 Z3295 127),(R Z7213 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u79 Z788 79),Z4168,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5079 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6319,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨Z284,Z3525,Z7381,Z284⟩,⟨Z1053,(R (R Z4596 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2007,(R (R Z5388 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2757,Z6659,Z2757,Z2757⟩⟩,⟨⟨Z470,Z3724,(R Z7529 u88 88),Z470⟩,⟨(R u20 Z1194 20),Z4787,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 Z2175 108),Z5585,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2906,Z6980,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z656 79),Z3882,(R Z7691 u94 94),(R u79 Z656 79)⟩,⟨Z1394,Z4907,Z1394,Z1394⟩,⟨(R Z2374 u38 38),Z5838,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3124,Z7099,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,(R Z7246 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z889,(R (R Z4278 u38 38) u102 102),Z889,Z889⟩,⟨(R Z1789 u36 36),(R (R Z5129 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6395 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3579,(R Z7441 u94 94),(R u79 Z328 79)⟩,⟨Z1082,Z4658,Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z5415,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2800 u102 102),Z6897,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z497,Z3764,(R Z7554 u88 88),Z497⟩,⟨Z1274,Z4811,Z1274,Z1274⟩,⟨(R u108 Z2271 108),Z5650,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2953 113),Z7023,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z690,Z3996,(R Z7727 u94 94),Z690⟩,⟨(R u96 Z1433 96),(R (R Z4957 u38 38) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2400 u102 102),Z5870,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u58 Z3184 58),(R Z7126 u94 94),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3413,Z7297,(R u1 Z195 1)⟩,⟨(R Z964 u84 84),Z4356,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5186,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2647,(R Z6503 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z369,Z3639,(R (R Z7490 u88 88) u94 94),Z369⟩,⟨Z1109,Z4720,Z1109,Z1109⟩,⟨Z2107,(R (R Z5479 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2829,(R Z6921 u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z530 15),Z3816,Z7594,(R u15 Z530 15)⟩,⟨(R u58 Z1301 58),(R (R Z4840 u38 38) u102 102),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2300,(R (R Z5794 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u58 Z2989 58),Z7058,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R Z721 u94 94),Z4058,Z7757,(R Z721 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4998,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u108 Z2491 108),Z6079,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R (R Z3228 u94 94) u122 122),Z7154,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R Z3263 u95 95) 127),Z7198,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4126,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1651 96),Z5045,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2534 113),Z6195,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z249,Z3489,(R Z7346 u94 94),Z249⟩,⟨(R u20 (R u4 Z989 4) 20),Z4464,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1922 u102 102),Z5345,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),Z6587,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,(R (R Z7514 u88 88) u94 94),(R u65 Z437 65)⟩,⟨Z1171,Z4755,Z1171,Z1171⟩,⟨(R u58 Z2146 58),(R (R Z5557 u38 38) u102 102),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z2878,(R Z6956 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z603,Z3861,(R Z7641 u94 94),Z603⟩,⟨Z1363,Z4892,Z1363,Z1363⟩,⟨Z2352,(R (R Z5814 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u58 Z3082 58),(R Z7085 u88 88),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R u96 Z3300 96) 127),Z7223,(R u1 Z43 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4178,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5095,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R (R Z6357 u88 88) u94 94),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨Z294,Z3542,(R Z7399 u88 88),Z294⟩,⟨Z1064,(R (R Z4606 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2025,Z5397,Z2025,Z2025⟩,⟨Z2775,Z6695,Z2775,Z2775⟩⟩,⟨⟨Z478,Z3739,(R Z7535 u88 88),Z478⟩,⟨Z1235,Z4793,Z1235,Z1235⟩,⟨Z2189,(R (R Z5617 u38 38) u102 102),Z2189,Z2189⟩,⟨(R Z2910 u88 88),(R Z6988 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z660 79),Z3886,(R Z7697 u94 94),(R u79 Z660 79)⟩,⟨(R u20 Z1403 20),Z4917,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2380,Z5848,Z2380,Z2380⟩,⟨(R u127 Z3151 127),Z7104,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3365,Z7255,(R u65 Z126 65)⟩,⟨(R Z911 u84 84),Z4298,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1798 100),(R (R Z5160 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),Z6419,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3595,Z7446,(R u79 Z340 79)⟩,⟨Z1086,Z4676,Z1086,Z1086⟩,⟨(R u100 Z2063 100),Z5424,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2804 u102 102),Z6902,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z504,Z3771,(R Z7564 u88 88),Z504⟩,⟨Z1283,Z4819,Z1283,Z1283⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5676 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z2961 u122 122),Z7037,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z695,(R (R Z4016 u38 38) u102 102),Z7734,Z695⟩,⟨Z1452,Z4966,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6035,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u58 Z3190 58),Z7131,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3420,(R (R Z7309 u88 88) u94 94),(R u1 Z206 1)⟩,⟨Z969,Z4374,Z969,Z969⟩,⟨(R u100 (R Z1867 u68 68) 100),Z5190,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R Z2668 u36 36),(R Z6521 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z394,Z3645,(R Z7494 u88 88),Z394⟩,⟨(R (R Z1124 u88 88) u94 94),Z4732,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2115,Z5496,Z2115,Z2115⟩,⟨(R u127 Z2841 127),Z6930,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3826,Z7601,(R u79 Z543 79)⟩,⟨(R u58 Z1306 58),Z4847,(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2319,(R (R Z5798 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z7065,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4072,Z7783,(R u15 Z730 15)⟩,⟨Z1506,(R (R Z5021 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u108 Z2498 108),Z6103,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3235 63),Z7160,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39049 ok39049)
