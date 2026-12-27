import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 91268592222216) (lf 57349)) (node (lf 778255) (lf 981891932693938220) (lf 129757136912476) (lf 778255)) (node (lf 14430036103) (lf 83569326800920) (lf 14430036103) (lf 14430036103)) (node (lf 136355080093924) (lf 138552693194864) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9739988966106397196292) (lf 3342661) (lf 9932406804) (lf 9739988966106397196292)) (node (lf 1333122668064702472) (lf 116561118781504) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12470512453668972421186) (lf 85768350056476) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 1004423672578670604) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 3506545) (lf 118753161871396) (lf 14161191059)) (node (lf 12282388627) (lf 702645106632753168) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956297302) (lf 9150566939844758159404) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950812216) (lf 12819251250) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280507029) (lf 136352529055760) (lf 8560262118987189125158) (lf 119307280507029)) (node (lf 138001260109995) (lf 117655261069328) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 1135023666813173818) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1004413780731969604) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597575) (lf 3440927) (lf 8117396129536604045320) (lf 1597575)) (node (lf 2214830105) (lf 107214061289518) (lf 8560262128882793775160) (lf 2214830105)) (node (lf 1908953) (lf 981868289167409176) (lf 1908953) (lf 1908953)) (node (lf 16846250155) (lf 1135043453861691504) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3162451) (lf 127553281785876) (lf 13624500363)) (node (lf 129205167055019) (lf 1135012670153392192) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 9150566931048665137180) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1675407239156768882) (lf 1004421474092253204) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 86321931657363) (lf 3375485) (lf 972888576092618788) (lf 86321931657363)) (node (lf 31339772796967) (lf 864776894657298448) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 95663954706478) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 14497079384) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822190145161560200) (lf 107212584894488) (lf 8707854088174666743850) (lf 7969822190145161560200)) (node (lf 11658900734477227884572) (lf 7895909108658213191704) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925283) (lf 1135012667535769664) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 1004423676470984774) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 882782497342259212) (lf 4630814725)) (node (lf 352291) (lf 878307492667850806) (lf 7748524331441874059332) (lf 352291)) (node (lf 1053962173196812426) (lf 774704904257503260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484325) (lf 860288693024784392) (lf 16980484325) (lf 16980484325))) (node (node (lf 11611119757) (lf 3440987) (lf 91263491948580) (lf 11611119757)) (node (lf 59926403915789) (lf 14228676704) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 819749696624312364) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 122608700391460) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910035) (lf 95668450910254) (lf 8707628905994274553894) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 1135001672419213328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1135002771931267118) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1004411580500721714) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 783715955829489692) (lf 127555697705016) (lf 1286173)) (node (lf 140750441922744) (lf 783709903281045528) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 105560633245760) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 1062972121699680338) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 107761535320076) (lf 10134560903)) (node (lf 1035927981531652258) (lf 107214866595898) (lf 8117540278809540624454) (lf 1035927981531652258)) (node (lf 1941645) (lf 7084387479601361141788) (lf 1941645) (lf 1941645)) (node (lf 16040911023) (lf 122604942032908) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 3228003) (lf 13556596772) (lf 10035172900632860393480)) (node (lf 11142328850567594852366) (lf 119859854442586) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 9150449846254446313516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 1004400584578973734) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 105557613084688) (lf 8117396146029278461990) (lf 1253401)) (node (lf 136902151184567) (lf 981890277923356688) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135028616763703452) (lf 1116992771199860790) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 1062972119954849848) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 89620667564060) (lf 129755526299716) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 7084387477402337886232) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257831) (lf 7516979278) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 630578717038575624) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 93467615510536) (lf 90119)) (node (lf 1319055) (lf 94568939651116) (lf 134156257230956) (lf 1319055)) (node (lf 13356277897) (lf 963886878691082264) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 117655261151318) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3260743) (lf 990873288056274964) (lf 2885787659)) (node (lf 58827026571307) (lf 981890277923356707) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953392339) (lf 963886878959517724) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 122605478903828) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3277173) (lf 134148203708452) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 837753097467133968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564384981) (lf 1135001672419639340) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554793) (lf 1564732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307817394325) (lf 878287699444989976) (lf 9003056034351061729318) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 136347495694352) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106994141370981130044981282) (lf 9298140900131284402234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 972885277557686335) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7969876220142187741192) (lf 1335443)) (node (lf 2214797329) (lf 981880387217866798) (lf 891820483057057852) (lf 2214797329)) (node (lf 1044953874094915720) (lf 1116976278525444120) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68727060930667) (lf 122610042732607) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559941) (lf 3342675) (lf 945837291111677972) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 119859854393422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330785989) (lf 1116978477548830748) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028083) (lf 122606686879780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 3506557) (lf 1044953867785797668) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1116978477548142608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 963886880167477294) (lf 51133398212635) (lf 51133398212635)) (node (lf 9187586568371679461560) (lf 15570821224) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107127827) (lf 963877532842246168) (lf 115460666966066) (lf 6107127827)) (node (lf 516143) (lf 9150287705672744402968) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 116561118363712) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 1099000917913403462) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 1062926485121433612) (lf 10000375941)) (node (lf 1466531) (lf 981884785264377910) (lf 7969903274725300846660) (lf 1466531)) (node (lf 1663117) (lf 7084333436405832597532) (lf 1663117) (lf 1663117)) (node (lf 1135037413930598572) (lf 891787499385962504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973575) (lf 3178845) (lf 990883183660941348) (lf 1140973575)) (node (lf 15839109290) (lf 14228676720) (lf 15839109290) (lf 15839109290)) (node (lf 9003002018649834406036) (lf 7084387488397454164012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 122609103093796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838659603) (lf 107212584452112) (lf 107763280150566) (lf 5838659603)) (node (lf 66524816023607) (lf 95663954444304) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846489067610) (lf 954868686333149238) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846119099) (lf 1004423675128807474) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 13556596796) (lf 33537050976269)) (node (lf 1597507) (lf 783709905562746904) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 1135012667536048192) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050873) (lf 1004423677678944344) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 127552744914956) (lf 13355835527)) (node (lf 3825524773) (lf 102265520914490) (lf 8560280160873489334360) (lf 3825524773)) (node (lf 15906611341) (lf 837755300114546716) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 9396019212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 3211625) (lf 15570108452) (lf 1224996691971784712)) (node (lf 131403384971407) (lf 1135026963804553306) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 963886880033259564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 1004411579695415334) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 14228414480) (lf 909818389160493094) (lf 31337759285257)) (node (lf 16711622809) (lf 1135012667535654928) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 954868686601584698) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 108856349286460) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 1135014318951071772) (lf 118760812511306) (lf 8117288054694580748428)) (node (lf 1876165) (lf 9150422813661565763608) (lf 1876165) (lf 1876165)) (node (lf 16577781927) (lf 117661972037718) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 8117197971152999383048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 9127297032) (lf 1106053)) (node (lf 1269903) (lf 1135001675037114412) (lf 909828284765143096) (lf 1269903)) (node (lf 14564253833) (lf 1117009266021957656) (lf 14564253833) (lf 14564253833)) (node (lf 7181262891) (lf 9298276023513268551766) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3195211) (lf 765693304540315668) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 105564055797824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410819158163) (lf 1117009266290393116) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 828743701672427540) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 3277175) (lf 1044942872669356068) (lf 15944596496403)) (node (lf 16443187349) (lf 981868287690473488) (lf 16443187349) (lf 16443187349)) (node (lf 14564384921) (lf 954863188238057518) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 13154115652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715631349897) (lf 878297595049787416) (lf 115460130095146) (lf 101715631349897)) (node (lf 68723839311931) (lf 1135043453861691408) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1135009369001164858) (lf 1876163) (lf 1876163)) (node (lf 909375) (lf 1044942872669577284) (lf 909375) (lf 909375)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 6509830161) (lf 95668451278894) (lf 1098986069003108412) (lf 6509830161)) (node (lf 58829979607051) (lf 9298275989428408090648) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930605) (lf 74773166325768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997285959254020) (lf 3490135) (lf 7748515297854340235284) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 13087146062) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 954858790057263148) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549875) (lf 1826852) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 3408255) (lf 1098999263142838308) (lf 10268876933)) (node (lf 101717107859607) (lf 864785690750451728) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 1117009267498352686) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 15839518828) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 83570400190488) (lf 129754318340146) (lf 12550643867)) (node (lf 1564847) (lf 774702704026288152) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 963875879816708160) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 990902975072010314) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 8707610877302113878028) (lf 1006706695)) (node (lf 1368103) (lf 100066497790006) (lf 8707836088069808390212) (lf 1368103)) (node (lf 15906611403) (lf 783712104586002460) (lf 15906611403) (lf 15906611403)) (node (lf 7584211023) (lf 945830694914506760) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3375457) (lf 972870983906312228) (lf 5301723147)) (node (lf 15839109260) (lf 117658683703382) (lf 15839109260) (lf 15839109260)) (node (lf 1761367) (lf 9150422824656682041388) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 120952655151140) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 107213926793232) (lf 120957419880486) (lf 10268893319)) (node (lf 4362543129) (lf 864791188308672528) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 9150449851752004452406) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 1004410481391730744) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 89620667285532) (lf 15570108476) (lf 85835946946058649289785356)) (node (lf 680003) (lf 7084369463003828371480) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 14227865678) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1062972122102333528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 891789696731414540) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 1116999922454822970) (lf 7046897703) (lf 7046897703)) (node (lf 12322920488879339946054) (lf 954868684588318748) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200706664) (lf 882782499154460684) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570207763) (lf 3260781) (lf 101159096746020) (lf 5570207763)) (node (lf 1071961176664227982) (lf 136347495694371) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 1117009267364134956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295513) (lf 1004423674323501094) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84626873552489231146975240) (lf 119859854393360) (lf 1062940778772791334) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 136347495546896) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695256) (lf 9150449853951027707962) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139104664527069) (lf 122610311200828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489035404) (lf 837764099630121004) (lf 120960372670546) (lf 990879889489035404)) (node (lf 56630687948871) (lf 7896071238244798824472) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161895) (lf 119860995293274) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 7231790284410349322248) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 127552476479496) (lf 1597573)) (node (lf 1826967) (lf 837765199141748782) (lf 8117450199120411656248) (lf 1826967)) (node (lf 1613961) (lf 963853890657894424) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 1135026961187209306) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3359055) (lf 9932603412) (lf 11476787339)) (node (lf 129204361732267) (lf 105560633008192) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 9150548916650155622428) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867123) (lf 1004410478975811604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891927830546) (lf 3506553) (lf 945864778902454308) (lf 1243008891927830546)) (node (lf 134152768077972) (lf 1134990677302771728) (lf 134152768077972) (lf 134152768077972)) (node (lf 136903762026649) (lf 864786793483468846) (lf 136903762026649) (lf 136903762026649)) (node (lf 136905641238713) (lf 13557555274) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969714099905612644488) (lf 878304192119652376) (lf 129753781469226) (lf 7969714099905612644488)) (node (lf 35738221912093) (lf 6862891440528599253016) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 981890277923471424) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 1004413780866187334) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 9395535884) (lf 2483134469)) (node (lf 12953329817) (lf 1135002774548742190) (lf 990902974870536252) (lf 12953329817)) (node (lf 12175328519691862294538) (lf 774704903049543708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 9127583752) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988683) (lf 3293529) (lf 8117540251321749930004) (lf 11610988683)) (node (lf 59927477723179) (lf 117661972848726) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307415701) (lf 7084369473998944649260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980582645) (lf 122607894986788) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 3539327) (lf 93469628776486) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 981879282806915088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 9150548926545760272430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1004403883919212594) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1116982327987077144) (lf 111063023042616) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 774702706307989528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 981890278326222912) (lf 7852564517) (lf 7852564517)) (node (lf 8658067553) (lf 1062972121162809418) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 7748398199865981878284) (lf 4764852231)) (node (lf 100617059360903) (lf 1135014320695902262) (lf 8707908145663846449220) (lf 100617059360903)) (node (lf 1941701) (lf 954863187030097948) (lf 1941701) (lf 1941701)) (node (lf 7449927727) (lf 1044909887320743944) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3490145) (lf 12348489764) (lf 11745222791)) (node (lf 61026049810447) (lf 1117010366271782998) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 7896071249239915102252) (lf 65426915254343) (lf 65426915254343)) (node (lf 113038991888536552793096246) (lf 129757338239012) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642899) (lf 107214597963792) (lf 7453286337776762372134) (lf 14429642899)) (node (lf 12953526455) (lf 1135009369000722448) (lf 12953526455) (lf 12953526455)) (node (lf 16980353237) (lf 1117009268035223606) (lf 16980353237) (lf 16980353237)) (node (lf 68726792364093) (lf 1004418177973239864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 981874339434151964) (lf 115461874925636) (lf 86322065875085)) (node (lf 1728707) (lf 819738701508034584) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 981902372551442510) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1099000919389798492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1677795335) (lf 3195205) (lf 7748515293456293724172) (lf 1677795335)) (node (lf 7046733833) (lf 105564055650368) (lf 7046733833) (lf 7046733833)) (node (lf 1728595) (lf 864776897878818844) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1004413776973873164) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 1062950674377408548) (lf 82814444134824463330082835)) (node (lf 63225878470707) (lf 138551552344160) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 9150548925446248644652) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 14966669354) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 10939662352) (lf 7748542329347709157414) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 14227996688) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450662432) (lf 981901279482298426) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606910172) (lf 134155384815676) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221207) (lf 107213927071788) (lf 127557845188696) (lf 221207)) (node (lf 12027664488512300269574) (lf 9150449835259330035736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121098345) (lf 14227996768) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 74770817515528) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 747672308961034248) (lf 90117)) (node (lf 86441664369572614215221262) (lf 94568939520044) (lf 134155183489116) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 83570400542744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1135043459767304312) (lf 1925227) (lf 1925227))) (node (node (lf 10268778631) (lf 3162439) (lf 891794094777729044) (lf 10268778631)) (node (lf 1400875) (lf 116561320345664) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 85769423798300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 1062954524816015372) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3539313) (lf 120952453562404) (lf 12013723795)) (node (lf 16308953267) (lf 774702701744422928) (lf 16308953267) (lf 16308953267)) (node (lf 1549291054346977304) (lf 9298140892434703007788) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 113643491687329514818043960) (lf 14966734898) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462601) (lf 138549404860432) (lf 8560280133385698639910) (lf 101715094462601)) (node (lf 855786745484361882) (lf 1117010363385823248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 963872581281824826) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 945863679390810175) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3473695) (lf 972852292208787464) (lf 1204363)) (node (lf 2214830097) (lf 116559910821934) (lf 8560280143281303289912) (lf 2214830097)) (node (lf 1777801) (lf 9150566928849641881624) (lf 1777801) (lf 1777801)) (node (lf 15772246187) (lf 14965792804) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 129752305074196) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 1135014321366990912) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 85769423945756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675405039932162148) (lf 1044916484390510612) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10268876947) (lf 3391869) (lf 972892974139195428) (lf 10268876947)) (node (lf 31339772796951) (lf 116558701756432) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978131) (lf 95665028448302) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854497302812360920) (lf 14496292952) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 116559172534296) (lf 101167015591986) (lf 1269787)) (node (lf 532543) (lf 8043483061248158040088) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 963886881375436864) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 1044943972181205062) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 891789696731217932) (lf 9463472261)) (node (lf 417827) (lf 107214598160438) (lf 7969885260326791331908) (lf 417827)) (node (lf 1663173) (lf 774704905331245084) (lf 1663173) (lf 1663173)) (node (lf 139104127590573) (lf 1004403881100640264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 3473755) (lf 882796790993436708) (lf 774704907278172292)) (node (lf 59927477723149) (lf 14227996707) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 819749697698054188) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 108858027065380) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 119859854393379) (lf 97867675353126) (lf 1677910023)) (node (lf 1515577) (lf 864786790262095888) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1116988373153480750) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 1004413779524010034) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 878297595318222876) (lf 129754720993336) (lf 33537051025429)) (node (lf 1153027620231119008) (lf 954858788715085848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 1116998268757999680) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 1098993765584617535) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 115458116829196) (lf 11208302727)) (node (lf 1035923583015338118) (lf 116561320296506) (lf 8707836089169320017990) (lf 1035923583015338118)) (node (lf 15906611397) (lf 837755297832845340) (lf 15906611397) (lf 15906611397)) (node (lf 131407344877742) (lf 1004393985764278284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035172900632860393480) (lf 3260771) (lf 14093533220) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 119857707090010) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003799) (lf 9298023798844391161900) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 1004403883113906214) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 107215269134352) (lf 8707691956389057855526) (lf 13745439023113)) (node (lf 136901614297241) (lf 105559559241744) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1116992771199991862) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 1099000916973879352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 107212853608476) (lf 134153572876356) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 954865385784950808) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 136347495694414) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 76974940848136) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 8560054936911655288840) (lf 155655)) (node (lf 1564833) (lf 107213927350316) (lf 828760191998033970) (lf 1564833)) (node (lf 1777863) (lf 981901277200597016) (lf 1777863) (lf 1777863)) (node (lf 7449960523) (lf 1117010363385905238) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033271307) (lf 3293511) (lf 1044916484390027284) (lf 5033271307)) (node (lf 32438613270539) (lf 981890282822516800) (lf 32438613270539) (lf 32438613270539)) (node (lf 133605092925651) (lf 981901277469032476) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 1004393986301149204) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3309941) (lf 891820483057057828) (lf 14161436819)) (node (lf 12416606357) (lf 864774695634010128) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043093) (lf 1116987273641852972) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775554777) (lf 778300) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715094446217) (lf 774708756306296856) (lf 101166478721066) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 138546787385360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 1116994970223116346) (lf 1892581) (lf 1892581)) (node (lf 1007679) (lf 1004421477313478724) (lf 1007679) (lf 1007679)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 8117450172732132589576) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 981891932828155950) (lf 945863679390810172) (lf 4362346521)) (node (lf 1663051) (lf 1134990677303361560) (lf 1663051) (lf 1663051)) (node (lf 62129722712109) (lf 666607518017028104) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957921293) (lf 3359063) (lf 972858889278554132) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 10939531342) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206611) (lf 1134992876326748188) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 122606955348004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321931657349) (lf 3539325) (lf 1098997064119549988) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1134992876326060048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 981901278676992046) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302006923448) (lf 15570108511) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 981891931351760920) (lf 118759201898546) (lf 6107389979)) (node (lf 1581247) (lf 9297861658262689251352) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1117009268706312256) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 1004418179181199434) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 1098955282677268492) (lf 13221601413)) (node (lf 3020201989) (lf 981891933365026870) (lf 9002956971651933814852) (lf 3020201989)) (node (lf 14832722117) (lf 783712102304301084) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 1004411577682149384) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3244381) (lf 1062940778772611108) (lf 3154255887)) (node (lf 129753983303820) (lf 136353670520952) (lf 129753983303820) (lf 129753983303820)) (node (lf 9002984002601856041108) (lf 954865387127128108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 122609640030244) (lf 2023543) (lf 2023543))) (node (node (lf 5838659591) (lf 89620666875920) (lf 111061815083046) (lf 5838659591)) (node (lf 3825655833) (lf 95665028186128) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287716380) (lf 8043645207327418089526) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2072701) (lf 1062972119552196658) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 14093533244) (lf 51129237020685)) (node (lf 565315) (lf 9150368770466037219352) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 9298276011418640646208) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 1044953867785797695) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 129751768203276) (lf 11208417415)) (node (lf 2617548809) (lf 107214866743354) (lf 9003074085033454960744) (lf 2617548809)) (node (lf 1062970471896088716) (lf 9150422815860589019164) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657386792662171752) (lf 14966423564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 3506539) (lf 15838576676) (lf 1224996691971768328)) (node (lf 855780147877691534) (lf 1135026965952036954) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 981901278542774316) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 1004413778718703654) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 14228676624) (lf 972868784883204134) (lf 48929945329673)) (node (lf 136902151184537) (lf 117653516173328) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 8043645209526441345082) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 122608834625596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084564) (lf 783720904101576748) (lf 127556905664586) (lf 990879889489084564)) (node (lf 1613957) (lf 9297996766251510611992) (lf 1613957) (lf 1613957)) (node (lf 15503777959) (lf 117661972168790) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 666607514057605128) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 107761266884616) (lf 1138821)) (node (lf 1826971) (lf 1135014320024813612) (lf 945857082320977976) (lf 1826971)) (node (lf 15637995657) (lf 1135023664531472408) (lf 15637995657) (lf 15637995657)) (node (lf 109412288176133265261412394) (lf 119854284406874) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403029131) (lf 3244363) (lf 7969759133148945661972) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 107215269396544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133604958691475) (lf 1135023664799907868) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315699) (lf 81368088805396) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 3375481) (lf 1062957271447273508) (lf 15944596496389)) (node (lf 12349489300) (lf 83569326358544) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043033) (lf 954865387261345838) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 14966882372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119309428072601) (lf 819744752580083736) (lf 118758665027626) (lf 119309428072601)) (node (lf 33539064438813) (lf 6346382606463792283672) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 9298276008120105762874) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 1062957271447494724) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 666609713080860684) (lf 2483101701)) (node (lf 6510092321) (lf 107214061568046) (lf 909835981346619452) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 6420241642551826022428) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 122604673597448) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997286160605188) (lf 3178841) (lf 8117450179329202356244) (lf 9887652997286160605188)) (node (lf 24741897609229) (lf 136352529055822) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319253) (lf 783720899605282860) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662549) (lf 122607492284452) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441557) (lf 3441023) (lf 1062977062656868388) (lf 14295441557)) (node (lf 135802102669479) (lf 94563234840592) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1135023666007867438) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 16376127604) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 89620399128600) (lf 12348522552) (lf 14698127515)) (node (lf 1581121) (lf 954857689203441688) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 963875880890449984) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 1004423676739420234) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 93467883945996) (lf 2617319431)) (node (lf 3691372583) (lf 107214598438966) (lf 9002983993249698086980) (lf 3691372583)) (node (lf 14832722061) (lf 9150368772665060474908) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 1004418174752014344) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3408225) (lf 990885382684229668) (lf 5301723143)) (node (lf 1433647) (lf 117660831187030) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 9297996777246626889772) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896983) (lf 122610311200804) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282175639) (lf 95668450738192) (lf 127554489745446) (lf 12282175639)) (node (lf 8120705081) (lf 100063074762768) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 963886880704348214) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 891813887665029176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 107212853329948) (lf 15838576700) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 819738700300075032) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 14227996750) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1099000919121363032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3522881) (lf 945832893065166860) (lf 1122313)) (node (lf 7046750217) (lf 1135009371618508858) (lf 7046750217) (lf 7046750217)) (node (lf 12322848423038629232654) (lf 7896071240443822080028) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 1004410478438940684) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 3309933) (lf 882806686598234148) (lf 5570224147)) (node (lf 8781505959233624260750) (lf 136350381572192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 1135023665873649708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122649) (lf 1062972118746890278) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054144109948558278664) (lf 10939531280) (lf 7969876236634862157862) (lf 84628054144109948558278664)) (node (lf 67624059232299) (lf 117661971955728) (lf 67624059232299) (lf 67624059232299)) (node (lf 12986944728738600517664) (lf 9298023806540972556346) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445872513900345131228) (lf 127556167467068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 864785697394393132) (lf 127557442535506) (lf 270363)) (node (lf 47834057990151) (lf 8043645190834743672856) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032807) (lf 119860995424346) (lf 8121032807) (lf 8121032807)) (node (lf 3440913) (lf 8117233999950018412552) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 129751499767816) (lf 1138823)) (node (lf 1826959) (lf 878304193596047406) (lf 8560172056890246201400) (lf 1826959)) (node (lf 15638143173) (lf 9150548914451132366872) (lf 15638143173) (lf 15638143173)) (node (lf 15906726059) (lf 136347495825504) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3457359) (lf 107762072190996) (lf 13624270987)) (node (lf 102815948431499) (lf 107215269527616) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 9298122869240100470812) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 891794096455729172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 990900775847247908) (lf 1243006692703223812)) (node (lf 16376021140) (lf 774704900767711248) (lf 16376021140) (lf 16376021140)) (node (lf 16711884953) (lf 9150449847353957941294) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 13556768842) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576596) (lf 864774695634100248) (lf 828755793951522858) (lf 7969822190145161576596)) (node (lf 68723839311917) (lf 7084252369413516525592) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 105559559356480) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 801717702841630732) (lf 4630618117)) (node (lf 105563922071704) (lf 1135014320159031342) (lf 990907372917112892) (lf 105563922071704)) (node (lf 99740291233317385788735498) (lf 954857689471877148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 14966390792) (lf 16980484331) (lf 16980484331))) (node (node (lf 95118293049477) (lf 3342681) (lf 765703198936973348) (lf 95118293049477)) (node (lf 59926403964941) (lf 119860995244067) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771093) (lf 954863188103839788) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 12818284580) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 107212584542232) (lf 765703200144965670) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 94564442800144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 981880383795314734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 122607492366386) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 1116999920173121560) (lf 115461069619256) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 9150359763266782461976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 981890279399964736) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 1099000918181838922) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 7969759128750899150860) (lf 4764917767)) (node (lf 127005875364007) (lf 864793393975787578) (lf 9003056050843736145988) (lf 127005875364007)) (node (lf 1613965) (lf 819740901605031964) (lf 1613965) (lf 1613965)) (node (lf 7449731119) (lf 1062924286098661384) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667109314694) (lf 3514795) (lf 491556) (lf 95667109314694)) (node (lf 61026049777679) (lf 1117010368419266646) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 8043645201829859950636) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 134155384815652) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 102265520603152) (lf 828753594928267302) (lf 12282159239)) (node (lf 12416639129) (lf 105558351282192) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 963870382258569270) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658419804) (lf 972882535221231672) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 981891931620196380) (lf 118760409858116) (lf 121506572230805)) (node (lf 1613893) (lf 819738702581776408) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 117654187327566) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 1062977062656868447) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1140924421) (lf 3227973) (lf 7969876222341210996748) (lf 1140924421)) (node (lf 7046897673) (lf 105558351306816) (lf 7046897673) (lf 7046897673)) (node (lf 63228026216531) (lf 9150449837458353291292) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 1004418175020449804) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 3441009) (lf 1098979471933243428) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 136352529055856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 9298122878036193493036) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 882798991828877354) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 7516741648) (lf 8117477210822571278374) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 136353669906448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 116560715579450) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 891820484734795844) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221199) (lf 116561320181804) (lf 129756868477016) (lf 221199)) (node (lf 12027736546106338197510) (lf 9298023787849274884120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 136353669906528) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391763) (lf 882780298319003656) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 8117315064743311228936) (lf 155653)) (node (lf 1319067) (lf 107213927219244) (lf 129757942218856) (lf 1319067)) (node (lf 1630405) (lf 1116976278525296664) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 981902372954128470) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 3211591) (lf 945837291111481364) (lf 10268778629)) (node (lf 32438747504683) (lf 963875884313002048) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 1116978477548552220) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 1062926485121916940) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3178869) (lf 127550328635428) (lf 14161207443)) (node (lf 12550824083) (lf 783709901133381648) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510616) (lf 94565516967980) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445145505848) (lf 12819300408) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88520954912905) (lf 138551552344080) (lf 8707854085975643488294) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 119854284357648) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876579) (lf 9150548933142830039098) (lf 876579) (lf 876579)) (node (lf 1056863) (lf 945863680263340100) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335435) (lf 3490079) (lf 990866690986704904) (lf 1335435)) (node (lf 4362346525) (lf 116561320198190) (lf 8707908139066776682552) (lf 4362346525)) (node (lf 1908873) (lf 9298140881439586730008) (lf 1908873) (lf 1908873)) (node (lf 9224444023324234301610) (lf 122608834625599) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3277139) (lf 891794094777925652) (lf 1155085)) (node (lf 6862972516324592599178) (lf 14228676686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771155) (lf 1116978477548699676) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407238955417700) (lf 1062972117538930708) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312403) (lf 3416479) (lf 1098993765584617508) (lf 10537312403)) (node (lf 30239992635415) (lf 85768349646864) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278171) (lf 1116988373153202222) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 14967046232) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 116561320017944) (lf 11945869362) (lf 3959660571)) (node (lf 516155) (lf 702645111196188696) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 981901279884951616) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 1062958370959122502) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 945832893064970252) (lf 10000343173)) (node (lf 1368227) (lf 116561320263734) (lf 9002902928456405270596) (lf 1368227)) (node (lf 1810635) (lf 9150359765465805717532) (lf 1810635) (lf 1810635)) (node (lf 15906676909) (lf 882780300131205128) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3490139) (lf 909818389160312868) (lf 1171471)) (node (lf 130303739125901) (lf 14228414576) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 9150404810258172526636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 122608834625572) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691192343) (lf 13087014947) (lf 101166210285606) (lf 3691192343)) (node (lf 4362543159) (lf 95662746484752) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 1135002771931398190) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1004418177570586674) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 819744752848519196) (lf 134152767569976) (lf 33537051025421)) (node (lf 140750441922720) (lf 7895990173451506008088) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676933) (lf 1135012667535917120) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 1099000918718709842) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 118756651761676) (lf 13355786375)) (node (lf 1035927981061849222) (lf 963877535123947578) (lf 8560262138778398425162) (lf 1035927981061849222)) (node (lf 14832672909) (lf 954865386053386268) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946281) (lf 860280996711710732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 14496235556) (lf 1224988445433233416)) (node (lf 96218744414351) (lf 119859854573658) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 94564443078700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 122606687060006) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 10939383824) (lf 9002839861568947552294) (lf 48929945346069)) (node (lf 12953526425) (lf 105560632983568) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 9298276005921082507318) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 107758515421244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 118760544075846) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 7896044216647034552344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 136347495825486) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 630578718649188360) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 97865662087176) (lf 155659)) (node (lf 1826977) (lf 1116987276527599660) (lf 972875381952970802) (lf 1826977)) (node (lf 1908935) (lf 116558433878040) (lf 1908935) (lf 1908935)) (node (lf 7449960491) (lf 1135024762163822678) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3342663) (lf 91269397528596) (lf 2885804043)) (node (lf 58827831877675) (lf 981890277923381312) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211795902611) (lf 116558702313500) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 14966489108) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 945863679390810148) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 116558433288208) (lf 16443187379) (lf 16443187379)) (node (lf 119311441764505) (lf 1135001672419770412) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905775554745) (lf 1826876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307280490633) (lf 878296495538143256) (lf 11408998442) (lf 119307280490633)) (node (lf 35738222026797) (lf 136347495825424) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1135009369001033786) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 990899676537126980) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3260709) (lf 8117540244724680163336) (lf 1089541)) (node (lf 6509830169) (lf 95668451147822) (lf 972885277557686332) (lf 6509830169)) (node (lf 58829979639883) (lf 1116976278525575192) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 1004384089891045384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 990873288056471572) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 13087014990) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 9298275991627431346204) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114419) (lf 516132) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537345173) (lf 3359103) (lf 1044956066809085988) (lf 10537345173)) (node (lf 101717107957927) (lf 783720896249823248) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 116559910273070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 15571083368) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361555) (lf 89620398997528) (lf 120958225186866) (lf 10537361555)) (node (lf 1564859) (lf 6862963498122637312024) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 1135023667215827008) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 972888576562495562) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 91268860657676) (lf 13221666949)) (node (lf 6778363941) (lf 100066497658934) (lf 8117540277710028996676) (lf 6778363941)) (node (lf 15906463941) (lf 954858788983521308) (lf 15906463941) (lf 15906463941)) (node (lf 7584211051) (lf 909801897895477256) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3277149) (lf 1098969576328445988) (lf 5301739535)) (node (lf 129753983303820) (lf 138552693776508) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002017000365523092) (lf 837764095133827116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 118753631862820) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 107212852920336) (lf 115459861659686) (lf 5838921751)) (node (lf 8120639543) (lf 1116988373152940048) (lf 8120639543) (lf 8120639543)) (node (lf 14832853205) (lf 864791190456238134) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 1099000916571226162) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 864780749122306076) (lf 14496235580) (lf 51131384569877)) (node (lf 581699) (lf 9297942723055982067736) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 117661971955790) (lf 7449944167) (lf 7449944167)) (node (lf 17249018049) (lf 1044953867785855064) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 134149814779916) (lf 13355901063)) (node (lf 7046750245) (lf 102265521045562) (lf 7046750245) (lf 7046750245)) (node (lf 61028197556295) (lf 9297996768450533867548) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 1004400582834143244) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 3178861) (lf 16375513124) (lf 1204243)) (node (lf 1071961176664260774) (lf 10939662432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 116559776055340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1004418176765280294) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846101) (lf 117660831105040) (lf 990883183661121574) (lf 48932092846101)) (node (lf 1116998273120780440) (lf 6443089936) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 864793389479493690) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 122609103093820) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084556) (lf 878297596391964716) (lf 134153975529546) (lf 990879889489084556)) (node (lf 15369674949) (lf 864774696573861912) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 1117010369560117334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 81372987424776) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 118756383326216) (lf 1204357)) (node (lf 1237135) (lf 819750800632234030) (lf 990893079265771576) (lf 1237135)) (node (lf 1777861) (lf 8043744270026546003992) (lf 1777861) (lf 1777861)) (node (lf 16040960235) (lf 1117012562409160794) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3260747) (lf 8117333085738890510356) (lf 11476770955)) (node (lf 102816082665643) (lf 105560632983587) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 8043744272225569259548) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 122605479100436) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182728842672787832836) (lf 3424633) (lf 1098986069003108388) (lf 10182728842672787832836)) (node (lf 16376070322) (lf 83570400100368) (lf 16376070322) (lf 16376070322)) (node (lf 16711885013) (lf 864786791201767470) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 13288333382) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119309428007049) (lf 878301993096364056) (lf 120957688315946) (lf 119309428007049)) (node (lf 68723570860077) (lf 6420169582758764707864) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 116561118085184) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1099000917779185732) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 81373255860236) (lf 4630585349)) (node (lf 10805813401) (lf 1116988376039227438) (lf 1098987168514752572) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 6715389547731715719196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 1004393985495842824) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049483) (lf 3211609) (lf 7969903248337021779988) (lf 95118293049483)) (node (lf 59926403964965) (lf 138549404860494) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007239381) (lf 9150368781461153497132) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028069) (lf 105015708942372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 3473791) (lf 1099005860212703268) (lf 10537312389)) (node (lf 100617327796375) (lf 116559775629328) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 963865984212058158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 16375513183) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 83570400452632) (lf 107764488110136) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 7895981166252251250712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 9150548936441364922432) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 1044946171204460618) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 765688906493804556) (lf 4764803079)) (node (lf 3691307015) (lf 1116999922186387510) (lf 8560280149878373056580) (lf 3691307015)) (node (lf 15906463885) (lf 9297942725255005323292) (lf 15906463885) (lf 15906463885)) (node (lf 7449960527) (lf 1004421473286946824) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3440993) (lf 1044928579017981988) (lf 5301985295)) (node (lf 25841409253391) (lf 117658683834454) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254355) (lf 864785691690139692) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 127550328922148) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 107214061027344) (lf 129753513033766) (lf 14429659287)) (node (lf 66524816023577) (lf 864793387331960848) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 116560447143990) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 1004411580903374904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 116561320050716) (lf 16375513148) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 954863186761662488) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 136353669906510) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 1044956066809110620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 972854491232043020) (lf 13745036271623)) (node (lf 3825508361) (lf 1135014320964337722) (lf 3825508361) (lf 3825508361)) (node (lf 12322920488879339945998) (lf 8043645193033766928412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 1004411577950584844) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 3211631) (lf 972878680487821348) (lf 5570256915)) (node (lf 1466419) (lf 136352529055840) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 963864884700430380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 1099000915765919782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 13087014928) (lf 8560172046994641551398) (lf 84628054252200188107210772)) (node (lf 67624059232283) (lf 119860995244048) (lf 67624059232283) (lf 67624059232283)) (node (lf 106390194929471084095537184) (lf 1135009369000886330) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975724) (lf 129749620613180) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270359) (lf 878307491996762156) (lf 129756465823826) (lf 270359)) (node (lf 56630687883271) (lf 864774697781821464) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584161893) (lf 1117012568583372890) (lf 7584161893) (lf 7584161893)) (node (lf 3457297) (lf 9127100424) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 134149546344456) (lf 1204359)) (node (lf 8191210140627507527822) (lf 864786796906020910) (lf 8117459206319666413624) (lf 8191210140627507527822)) (node (lf 14564237449) (lf 9298122867041077215256) (lf 14564237449) (lf 14564237449)) (node (lf 16040943819) (lf 138546787516512) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3490127) (lf 118757188632596) (lf 11476885643)) (node (lf 129205167038635) (lf 1116998271643877440) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 981870487116922908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681444) (lf 1004411578487455764) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243008891726479364) (lf 3187075) (lf 1098987168514752548) (lf 1243008891726479364)) (node (lf 16376070292) (lf 783712100156669968) (lf 16376070292) (lf 16376070292)) (node (lf 1117012018962530456) (lf 9298023799943902789678) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141303956185305) (lf 14966931530) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7969822186296669536392) (lf 864780748853870616) (lf 972870983906459690) (lf 7969822186296669536392)) (node (lf 68723839311901) (lf 702645109988229144) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 105560633098304) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 1004421477447696454) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 828739301008506892) (lf 2483200005)) (node (lf 303139) (lf 837769597188259894) (lf 1062964968028782652) (lf 303139)) (node (lf 15772377291) (lf 7895981168451274506268) (lf 15772377291) (lf 15772377291)) (node (lf 139104127639725) (lf 801715506838388744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246853) (lf 3359067) (lf 11140382756) (lf 10537246853)) (node (lf 33538124849165) (lf 119860996104282) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 7896026213243641315372) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114405) (lf 14965768228) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822122132367603810436) (lf 107212852977692) (lf 7453250308979743342630) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 94565516541968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 95665028595758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 882803389875388466) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1135014318682636312) (lf 118759604551736) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 9297933715856727310360) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906709733) (lf 9150566950839874437184) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 1004421478253002834) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 101164465455116) (lf 4765048839)) (node (lf 127005875298439) (lf 878307492936286266) (lf 9003074065242245660740) (lf 127005875298439)) (node (lf 1941725) (lf 9150404801462079504412) (lf 1941725) (lf 1941725)) (node (lf 110620845065368920025317422) (lf 1062972116733624328) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9346855575561) (lf 3539297) (lf 13153894436) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 1135024766928781398) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254295) (lf 864785692898099244) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130791) (lf 12819152934) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 105557411520528) (lf 7231952430489609371686) (lf 14429642887)) (node (lf 16711622839) (lf 116561117970448) (lf 16711622839) (lf 16711622839)) (node (lf 139103053717661) (lf 9150548930943806783542) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 1004421476508172344) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 89620667432988) (lf 120959433146436) (lf 121506572230797)) (node (lf 178127595151426) (lf 9150404799263056248856) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577798375) (lf 1117010363385823310) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1099008066416705644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677795333) (lf 3260741) (lf 9002893890470824935436) (lf 1677795333)) (node (lf 1333122668064718884) (lf 107215269249088) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 50033618214931) (lf 9298023790048298139676) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1004421473555382284) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 3457393) (lf 108856349261860) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 138551552344176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882073) (lf 981879283209945132) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943320) (lf 1004421475568648234) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84122774184073) (lf 13087146000) (lf 8707773021182350671910) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 138552693194768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 116560715710522) (lf 876645) (lf 876645)) (node (lf 1153060609204256988) (lf 1004411581708681284) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 188431) (lf 963877534184423468) (lf 134154915053656) (lf 188431)) (node (lf 12027736550504384708614) (lf 116558433730584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 138552693194848) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 990866690986508296) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 8707610875103090622472) (lf 286725)) (node (lf 1319063) (lf 94565516541987) (lf 134155988795496) (lf 1319063)) (node (lf 15637995717) (lf 1134990677303214104) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 9150566962934502342742) (lf 7315742795) (lf 7315742795))) (node (node (lf 83572078723204) (lf 3227975) (lf 972858889278357524) (lf 83572078723204)) (node (lf 25841543503883) (lf 963877535526600768) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020456222074355730) (lf 1134992876326469660) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 1099000914021089292) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3195253) (lf 129749620326436) (lf 12013756563)) (node (lf 16308986035) (lf 819738698689216528) (lf 16308986035) (lf 16308986035)) (node (lf 1549304248956297240) (lf 1116987273641721900) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 113643749955257345633878072) (lf 14966784056) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715631349909) (lf 734172511369134104) (lf 8707908129171172032550) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 7516979216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942115) (lf 981886979791339578) (lf 942115) (lf 942115)) (node (lf 1056831) (lf 1004418178778546244) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1597579) (lf 3522847) (lf 1044909887320457224) (lf 1597579)) (node (lf 6509830173) (lf 963877534318641198) (lf 9003056044246666379320) (lf 6509830173)) (node (lf 15638143113) (lf 83570400690200) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 122609103093823) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3293523) (lf 909808493555843092) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 117660831105102) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311307530389) (lf 1134992876326617116) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407239156768868) (lf 1099000914557960212) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 117108525670547) (lf 3441021) (lf 990910671452045348) (lf 117108525670547)) (node (lf 65424633258023) (lf 85769423388688) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1135002771931119662) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812229816) (lf 14967079004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 963859940656201752) (lf 107764085456946) (lf 6107144219)) (node (lf 516151) (lf 702645112269930520) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 116561118232640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 1062972120894373958) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 972854491231846412) (lf 13221568645)) (node (lf 1400995) (lf 963877534855512118) (lf 7748542345840383574084) (lf 1400995)) (node (lf 1941707) (lf 9297933718055750565916) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 1004410478170505224) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973579) (lf 3539291) (lf 972868784883023908) (lf 1140973579)) (node (lf 11611226252) (lf 14227996739) (lf 11611226252) (lf 11611226252)) (node (lf 8117540287063797563540) (lf 9297978762848117375020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 111057050353700) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 13087146019) (lf 11140562982) (lf 5838675991)) (node (lf 35737953558553) (lf 116559909863440) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 9298276001523035996206) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 1004421476105519154) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 878301993364799516) (lf 13153894460) (lf 51129237069837)) (node (lf 1153027620231119008) (lf 783709904489005080) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 1116998268758130752) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 990910671653404760) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 120955675049996) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 981891933633462330) (lf 8560262143176444936274) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 837755299040804892) (lf 15906414733) (lf 15906414733)) (node (lf 70926084186217) (lf 12818939916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 3342691) (lf 14764703780) (lf 1224996691971784716)) (node (lf 131403384971431) (lf 1117012567442522202) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 1116987273641574444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 1004410480183771174) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233365) (lf 13086867472) (lf 882796790993616934) (lf 48930482233365)) (node (lf 16711688377) (lf 1116998268757737488) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 864793388271534138) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 122608700391484) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 1134996726765027356) (lf 115462277578826) (lf 720662262378037388)) (node (lf 1745093) (lf 837753100017549336) (lf 1745093) (lf 1745093)) (node (lf 16577781959) (lf 981902380738756694) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 7231754255613330292744) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 101164197019656) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 1116999921515298860) (lf 8117540267814424346674) (lf 1269911)) (node (lf 1630345) (lf 116558434009112) (lf 1630345) (lf 1630345)) (node (lf 8255266891) (lf 1117010363386036310) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3162443) (lf 93468420816916) (lf 5033517067)) (node (lf 32438747488267) (lf 981891934036115520) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 116558702444572) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 801722103908155412) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 3252619) (lf 972885277557686308) (lf 1220629)) (node (lf 16443138197) (lf 963853888912556048) (lf 16443138197) (lf 16443138197)) (node (lf 16711885015) (lf 9298276000423524368428) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 13154902084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119309428007061) (lf 783715955561054232) (lf 107763548586026) (lf 119309428007061)) (node (lf 35738222026781) (lf 138546787516432) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1116994970223247418) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 1004423676336767044) (lf 909407) (lf 909407)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8560280116893024223240) (lf 872488965)) (node (lf 4362346513) (lf 107214061436974) (lf 990899676335603772) (lf 4362346513)) (node (lf 50033081278475) (lf 1134990677303492632) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722662957) (lf 105012487553032) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652997286160605194) (lf 3424599) (lf 7305793440084505690132) (lf 9887652997286160605194)) (node (lf 1417261) (lf 10939662414) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 783720898397323308) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1564708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525703317) (lf 3383707) (lf 1062970465587003428) (lf 117108525703317)) (node (lf 101717107957911) (lf 819749693805658128) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 116559910404142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 15839256684) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 107212585041944) (lf 127555295051826) (lf 10537361547)) (node (lf 1564855) (lf 7084324427007554584600) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 8043744292016778559552) (lf 7047258149) (lf 7047258149)) (node (lf 1827007) (lf 1004421477716131914) (lf 1827007) (lf 1827007)))) (node (node (node (lf 882786900221427845) (lf 3326259) (lf 747674507984289804) (lf 882786900221427845)) (node (lf 10773348923200854310916) (lf 107214598307894) (lf 8560262135479863541828) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 783712103512260636) (lf 13624713357) (lf 13624713357)) (node (lf 7584211047) (lf 1004413776705437704) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3318163) (lf 11408850980) (lf 3154239499)) (node (lf 129753983303820) (lf 981902379597906006) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002018649834291348) (lf 837764096207568940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 122610042732580) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 94568939094032) (lf 118758396592166) (lf 10268893331)) (node (lf 66524279136281) (lf 1135002771930857488) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 864791191529979958) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084797) (lf 882806688410271800) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 14764703804) (lf 51131384569869)) (node (lf 614467) (lf 6863008534118911098904) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 119860995244110) (lf 7986815079) (lf 7986815079)) (node (lf 141304157634752) (lf 1062968266563772504) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 801717703512834060) (lf 13356032135)) (node (lf 3825524745) (lf 107214866874426) (lf 3825524745) (lf 3825524745)) (node (lf 43435743043599) (lf 864776895597117468) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 882810539720867852) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 3244397) (lf 1044932977064558628) (lf 3422724115)) (node (lf 1071961176664260750) (lf 13087146080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 116559776186412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393817) (lf 1004421475300212774) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 48932092846089) (lf 119857706909712) (lf 1044926379994873894) (lf 48932092846089)) (node (lf 1531963) (lf 7516831760) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 864793390553235514) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 122609640030268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 819749701120606252) (lf 118761349382226) (lf 990878240020267148)) (node (lf 1630279) (lf 954868684319883288) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1135024768069632086) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 666607515668217864) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 120955406614536) (lf 1335429)) (node (lf 1564823) (lf 878301994572759086) (lf 1044936275599523896) (lf 1564823)) (node (lf 1908933) (lf 963853889584152600) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 1135026961187078234) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3293515) (lf 97866467393556) (lf 13624254603)) (node (lf 96218878664843) (lf 105564055928896) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953375891) (lf 963856088607408156) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 882786897200971796) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 909835981346619428) (lf 10182728842672787832836)) (node (lf 134152768077972) (lf 1116976278524854288) (lf 134152768077972) (lf 134152768077972)) (node (lf 14564368537) (lf 954868685796278318) (lf 14564368537) (lf 14564368537)) (node (lf 141303956283577) (lf 14966898758) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6789122479188201341064) (lf 837759151089598488) (lf 127554758180906) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 6715317487938654404632) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 963875879145553984) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 909835982755938374) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 747674506507878412) (lf 1409392645)) (node (lf 12953329821) (lf 1116999921649516590) (lf 945866977925742652) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 7084324429206577840156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 12818907144) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3277145) (lf 7969939277134040809492) (lf 10537246859)) (node (lf 33538124898317) (lf 138551552344142) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510599237781) (lf 9297942734051098345516) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104933028053) (lf 101161445556260) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 3506559) (lf 1099008059235991588) (lf 117108525670533)) (node (lf 135801968418983) (lf 963864884028997648) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 963865985285799982) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 16376389748) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 107212585173016) (lf 108863999754296) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 774702705234247704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 9298122889031309770816) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 1062960569982378058) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 7305676342096147333132) (lf 2617368583)) (node (lf 6912663591) (lf 1135007172595253302) (lf 9003002007648207601732) (lf 6912663591)) (node (lf 1810629) (lf 7084369465202851627036) (lf 1810629) (lf 1810629)) (node (lf 7449960495) (lf 1004423672310235144) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3473761) (lf 11945787428) (lf 11745222795)) (node (lf 61026049810471) (lf 117660831318102) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587159) (lf 954868685662060588) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 129749620613156) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 100066497314832) (lf 134151559610406) (lf 12282159251)) (node (lf 8120639513) (lf 116560715268112) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 116560447275062) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 1004413779926663224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 111063828348996) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 7896026202248525037592) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 138552693194830) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 1062970465587028060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 3178821) (lf 7305793435686459179020) (lf 1140924423)) (node (lf 7046897701) (lf 105558351282211) (lf 7046897701) (lf 7046897701)) (node (lf 12322920488879339913230) (lf 864776896805077020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 909804096918732812) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 3285391) (lf 990893079265738788) (lf 5570453523)) (node (lf 32439284424723) (lf 138549404860512) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 963864885774172204) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 12819185706) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 7516479504) (lf 8707745999584586399782) (lf 84628054252196339615170568)) (node (lf 32439015923739) (lf 14227865616) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 963886880972783674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 129757338239036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270351) (lf 94568939372588) (lf 120960775323736) (lf 270351)) (node (lf 12027736550504854511682) (lf 864774698855563288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121032805) (lf 1135026967092887642) (lf 8121032805) (lf 8121032805)) (node (lf 3490065) (lf 828737101985251336) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8560090965708674318344) (lf 1335431)) (node (lf 1318945) (lf 878307492130979886) (lf 8117513249515194957880) (lf 1318945)) (node (lf 15637979273) (lf 981868288093667352) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 1135043453861691488) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3539279) (lf 120956211920916) (lf 13624369291)) (node (lf 129204227498123) (lf 1116999922857476160) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929188018558074372242) (lf 981870488190664732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 945837291984273428) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243008891927830532) (lf 3219847) (lf 945866977925742628) (lf 1243008891927830532)) (node (lf 1499191) (lf 837755296490422288) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 116559910125614) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 14966997074) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7969822190145161576584) (lf 878307490654584856) (lf 7969876238833885413418) (lf 7969822190145161576584)) (node (lf 68723570745373) (lf 954848893110288408) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 1116998268757852224) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 990900776048754758) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 76969840771084) (lf 4630683653)) (node (lf 319523) (lf 864791194952532022) (lf 7453376426261984362564) (lf 319523)) (node (lf 14698504331) (lf 8043555121041219354652) (lf 14698504331) (lf 14698504331)) (node (lf 15906726061) (lf 1004400582565707784) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 3391835) (lf 801731996492808228) (lf 11610988677)) (node (lf 59927477723173) (lf 14227865635) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330671253) (lf 8043600165833586163756) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 107758515421220) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 107214061027363) (lf 8560054953404329705510) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1116987273641295888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1116988373153349678) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1004410480989077554) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 774708756574732316) (lf 120958627840056) (lf 8043618171440365453450)) (node (lf 106115624272032) (lf 7084333434206809341976) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443580645) (lf 9298140903429819285568) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 1004423677276291154) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9395732492) (lf 9597689991)) (node (lf 819750800901554310) (lf 102265520767034) (lf 7969903275824812474438) (lf 819750800901554310)) (node (lf 1810573) (lf 9297978754052024352796) (lf 1810573) (lf 1810573)) (node (lf 16040943791) (lf 1099000913752653832) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 3162467) (lf 13288128548) (lf 18143082815497)) (node (lf 11142328850567594852390) (lf 119857706958938) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426781003847) (lf 864785693971841068) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 14966636582) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 105564055535632) (lf 7969822193439333613606) (lf 14429905047)) (node (lf 106115288719513) (lf 963875879145439248) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 9150566945342316298294) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 1044936275599810616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 107212853477404) (lf 127556503011396) (lf 88521223348365)) (node (lf 178125514752004) (lf 9297978751853001097240) (lf 178125514752004) (lf 178125514752004)) (node (lf 15638257863) (lf 119853210615886) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 7969885229540465754124) (lf 1677860873)) (node (lf 1333122668064718856) (lf 116561117970467) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 63227757748243) (lf 116558702166044) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332435) (lf 990868890211549196) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013707411) (lf 3482023) (lf 111055640952868) (lf 12013707411)) (node (lf 12550856883) (lf 1135043458626453624) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 981879284283686956) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 1062972119015325738) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094462613) (lf 136350381572112) (lf 9002920926362240368678) (lf 101715094462613)) (node (lf 102816351084699) (lf 117654187327504) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1117009268303659066) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 909834883244310596) (lf 1056891) (lf 1056891))) (node (node (lf 516111) (lf 981879287706239020) (lf 127558113624156) (lf 516111)) (node (lf 15503909063) (lf 963853888912998424) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 136353669906544) (lf 16712016101) (lf 16712016101)) (node (lf 3195157) (lf 1062924286098178056) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbe12f82650bca0bba9e2d0ed0ea6439a40fc81f04054f0e01f83e2a78304749dfd33507c54ef6078937e900b233c402811a9067245c41953bb82aa4e2c0cc48b191b622c2429c91710a54ee603f900ea76f06c40f353b580fe40429d9c6a307c64ec643f890aa75f03bc9bf53ad846e0f129d5c23907894ea699b890aa74f019c06b82628e5b018c39653a580de17ac201473984921cfc39c830881af036406b802a87c70f2c1f153a38b32008413153a1875e1b840a9833ca73f15943e38574a73b427c8e781c920cd127e1ec849ea73705549c65399844a0e3c9cbc1a503a94e1e11388dd03aa206e43a881aa04b08cc9c34ff38e7e0e122bcc5650af13fa61d7815306713f9646a8915922e24525e8c357069a0d4c5e84fdf9fca3fa40e681cf1fbd3fa67f981c91fd13fbe2f086009fcb3fbc7f281cb20494e560318045010d4e4e3cb879f0ee54dfe1e5803f02364cd41f1449f8d2a127a6a8cd5126fd4e461ec83d309954d9e9b389e499a3334463d8c6b071a31129c7c1af016a079a9c6c56f0dce0ffc279538b8ade4a1c9b786e709e5127e085849ea71326ec03f8980a70f15943e3857525d64a029b3ca9f071e29c2668d36719c20e3c6685385985201fc5c44387875a0e1a0cbc205041e065a9c1c063010d4e0630480890b120a44473883d90ce20f26a8c351069635429bfcbdd068a2fe29bed369046a083c0f5537b820212829bcc0190042021a9bbd36d26dd4dd6022813d26e7007404353718ade14729b7c06304c9126e2b6856f09354db62f485e50f614dae14a838485f7090c17d5369846a065a9b3c393073235c26bfcc911afe0e3c6d55365858640e29b1c3d90202127a9b0c73f070d0f0e3e583c2a6bf0f6424f535d848a1784130529981960e9c32987c325de19bc41fd299107d4d6e06582e287130eb41c45359875a1cfc1c45357836207b29aac62301420aaa178c3b105e14d4e1d58237077d4d46176934f8cc2197c2d3534d89a614129a5c24101120a4a9a4c40308514d1e58b80ab17754d163cf87950e554d0e3db875ea68305542785295879e184494a933c87c300ec1f0533f840a083c0cc533d8482023c149487f919e21fa99dc205041e067a95bc0f1007a4adc99cd2af02354cde4678804a66b2204403c867100d4a1e2f59286a66716f42f0873aa6631f2c3bc532f8ca60ea406582e0a65b1f2c1e243bb8f720e8c119839b07754cae3dd83b8a65315943e18576a64f0f2c1f0c5b307c14a762d8929ca64b20d44145323908e1ff2990c73b0f921ec298fc3d50ade100a98ec7110e3e1ec298dc16b02354c660478290908f24744235317a13605ac8ed5315a62a16e42da925ca62b444c2d89114834343741359148833b067410381a0a627042c2514329874e0ca2988c03507c202043f28878a5cf0e8c973530f806a0f82986c4fb18254c2e1d187c325d24bbc984c869260f24bc41f5305a10209ac84653038aca15dc0e9930191a620564928814a5ff05540cf52fd8f861594328847725f719bc97cd29911311cee39d87390b4d098e1228262a50f091494343c787560f1a97bc5bf0e32180297ac73d0aae1de2979c1a70a5d4bc6329866ea5df194c12982e2a5db159411992e70aee4bae43888d991b62362974c3a7068a4b9e11983bca5cb0e9c129865305c607f419552e3809203f401552e182a608e41af819ea5bf15b41d687490f6107c628a85fd0e4507be0f7820503e14b76077811ca5b7176402e83fc8fcb247c3f252d9857e093a396c06f08511ca639687970e514b5e477882aa5ab22ac4978808a5a71d4c31b52d18fa621da967c58911da247446f52bf847a00e495f52cd8c0e18ca965c23d0562093a964c23503354b1e06181d903be0872962c3e10c6e4b0e43d88ef921e23ba960c7550d491f763ee89090d494afe160824ea57b1bac0af833c911f223c48e8876a57706140be821c87cb16dc01f83e4a57303c408e52b78b72093a95ac6eb02be13c2959c227040615d440e892f11a14ac608e92af905a200e47b8802a55b080c45f8925103d4aae447891d0fcd4aa638487130f614a9e0a386cf02f21c14952c80f11b62462489c3a7028a1b44195870510a224bc48952a38e7a14e238ec09501851c3e387871d0f6118e62f0833100d6099231ac6390afa18d2950c6070c6d03f607e80fb0439434e1d882ee8efb0ae4869477b8ef61e543be488b919e222a94fc7930cde24b494cc92f11f1220e48e888e8fa71f4c4414007800e001494c4835923a20d294ec7550c6d4a6e0aa821c914b1f7445248e98ba20fea3ebc7d711d14a661b8867905f9212e3ee884a910b1f5c44252979126243c4515295886e4a4e3f0883a912f18dc447891d11d921263db866e85d70ec417547e18fc2225a41bc849121e20da948c0eb251f235c3fac8ff0fe94a360ac815d0055055e0ad815700554a2e0a8814f00550f161d583c4a513032c074528780de0992942c23707894a0e42c892f12414a061d183baa4ff414c1609198a4fb40e4875927b8576433a836c2c120d949e65bd8b7709f22dca93bc207041e07b293ac23502a6067a939c209042207b2819c79d0f2a06c41c343df87960f7a7f5d2731fd600bc01990329fd749cc7f580391fbd49ce0188037007a3f82938c2c30572414a937c2b9057e433a936c2330771) (ReplayFast.packedGroup 6 0x21aa090c12b024200aaa2ec10f02e1516e9fe866ca8b3189c23554578af24f1c0bc5455817a04dc0f453dd8f864f749e75453885611d2a28c2eb05e2197c155544f90622202a26d28f0af1512e98387f0a8934fec0bc544782ae0cfaa22c0d508ed23b62a388eca8171d2429e48ed844e02ac9e7940b11ae07ec3fa80e68dab1cd40d283a50a8e1ee4113856511a2234c42c881511ee0df41bd81d503ae1d843af92dd0112182433c80ef0c6623b441a8847104e0a4417d86d50cb22382a21c1530679500e3289402a883032ca1fd2812822039aa1ec29521a550ee0de853aa873206c495543787ce1312a1ac1ab0a5d50ce14182caa863082410a8198a85f054c19f542d80c6098aa15d3dd0aed50a62f08262a84f051c0bc5425836614eaa11c65108e950860d38545283f1ccc297541d819a194407482790cdd506e2da82c1257e4b5c31b540b844e502a3c1c235025e07a2338c1bd0e9214ea335c6710f0619aaa0cc2270aed505e11294158f8a4a02a09c0e928231fdc438540f8f8e4a02a06c6410d821dcaa05d3cf28134c040eb54078f8e4a04a02d2eb0aed500e0668474a80323f433753ffa7621a9a481c87312054ff69f98578a7f7203c43853f9a03a1d4c80d53f78ca219ba9fac57727e7236448053f191321fc29f7c65b05c54fb607493eba6b619ba9f4c8a510f94f9e399852ca7cb03343f153e3825e133a9f0c215033d4f7e2ba93dd8ec24f6e47b88d2a7b34f3c9ebd28f01d14f5613990e8a7a743b433b90e2a7a30f8c43f8822907b20f441253bb8fc623429d3c237078d4e2e02f806104394e063ef8822a6ef16f43005291a5224f3a9b5c20311c94d96073866d26b71fe448153518036021a999c5b727654cae2de8feea63702dc01553198e66243a988c0cd01d14c3e86e85b721d94c0e3dc92f38a8e15d2976c14725654ba680d85b320254b763af85b10ec14b1e02492c6a5a709049c052b38aca4aca962c3cb25890bbe12282eea59709149dd52b787624d42953c24526ed4a561139302a5130f2c988526d89fa4a9a6a8c245274d2f46122938a927300c498d4913869e244a49bc5b125a524d61d192ec9267023c94a4931857e4d92497c3a926b524b61d8936a924b2f446a84923848a4cca48fc3a32655247611e92b6922f0f2c98749118c224c62487c56725e523a61e688e8921316e496548ff8f8e4ba246dc03f25b907c636e81f0877b0e8c1de42e187520b82149c24105250a46120829088770f3c21d48cf845e4a222bbc5650aed0fde1e683f687fb0f341fe432b874e0caa171c3a905c50b761d482dc886f0f3c21b42df87520b7a127c23d049d0bf612182fc918b0e8c93643b987460ee21dbc3a3076d0ed61d183b490eb00fc1ef43dd87960f72241c3d109050fe61e683f887f70f341fd448187a21202243c3d1090d14be2b3852e88eb15ac23a481d90ea2072439c87510e5218643a886090af21d442b481190ea20423fcc8750ff1080e46d82029033236c40c489d91b62272433c8db11891fde46d87f6901f236c407400f90ce003a418c86710611fbe43387ee909f219c42747df919e1f7a45cc8cf11711fb646787ec914f233c45348fd91fe23f244dc8ff1135210e47f8842915f245c45740f9924a03e247bc925124522fe49288be90b7249442d48e1925e23823f1c92f0fc522f649788bc915724bc4554899925e226242cc92f10b1214649788508db323dc36c48f591ee2422466c8f7119922de47b88b690cb23dc43248cb921e232a449c90f11251fa648787e88cbb247c32e48b5923e22d2413c91d104d1f4648e87d0914324744504793926a1e4a475c9390f25239e498879291cb24dc3c948e392661e4a470c92d0f251b6648886d88cbb23d432e461391d6184a2c4c8e30b11237e4708588904f237c2c4482591ce1622411c8e50b11080e41282029043208c101481d904e080a3fdc82104051f8e40e820281f31fec07c400f8fc6003a3efc7df001d1f6e3ed800e8fb31f6400747d58faa003a3e8c7d1001d4b6611e85b125b10dee1d2837a86fb0e941be452d8ace14b2272c56909c9139e2b484e689d315a427444738ad611ca238c56b08e111de2b58476886b0f3c21a4439879e10e2219c3cf086512161e884848aeb15942ba45718aca15c22b9c5650ae54e7e119939e9fe70eb47f952a38ada4a8a1e1c3ab07854dbe122936ea68315bc9a05361875a4d829bdc3d926f54f3e1189328a5cf1f1c973533d8c224cf2989c69526250f961e583e4a57f16d495f52db879a4b6a176c3b105d90bce1d882f2854b091c15242a9848e0aa2153c247054d14d62b6853488830f5c220433b875e0cea19fc3af067d0d061d7834087170eb41c54385875a0e121c1c3ad07050996122826484c309141304267848a099a155c2470555128e1ec84a2893b0f6424e425f848a097a27ac56f09e913ce2b784f289e315bc2784339875e0ce219ec3af06794a161d692848613092418442ad848e0ab2201c3d5080512861ec84a089db15bc27644ef8ade13ba1e0c3ab07810efe1d583be8a7b15b429e45398ada14e229bc56d0a6d14ee2b6853aa74b0f549d253a186c64e829cdc5112735126e1ec849aa6ab091c9aa53cd846e4cb295ac56f25694af61d792bc8c73091431c53cb920a1a8a9e4c175278f2354405c9171015)) (q (ReplayFast.packedGroup 6 0x182431955f587c64fa424155f390fe0f92960c677258157c633986a2926f182449b55e58116148421c4eddabca3abc76e82792b2e38daaf7c16d023557b60458436ab6f0dc4adb55e5abca3ca2af5c0f1023557a63a992c4abcf1d6496b55e5875e3b741d8935cabc70b44163861b0559222e4458822aba30eb41d783b1054e574415247fb90a61feaaf0c1472a72577e9528174ab27564c41f892e9ab30d146ac55dd8d120404259935eabb7025415653a9a75224e2ae1c5ab2b85575e452888896ff13f427f8b7e97072e0c58b84fb17111e763ce83af0f520eacaeb55d98ad6035410147d5910a1f52aebc36d2bab1afc39155c38cf2570aae9c683104d57462ca801b04cd4b5e2da824f25ae4a82ae7c5bb2b9557362d795cb808252aaae4c5d107ed571e04786110871571604580b0ab871bd435154aba956093aae0c855101e05d2adfc82d0d3f23d434f55bd8d121b22489c7b5122556ee0858695061156e60529432ab6f000c0028293106e0bf2adac3ad0762569aad9c3ad07625192ad8c67901de56c417d884d108e4cdc482811b06aa1a8aad8c349068e56b2ad7d3a9023556b608d93a90d4556ae04480b0ab530dc4304934aab4f025415255a58ba201541fe55a38d0603dc24140cf819e0b8aad0c24f0d46567e47a882cab3b19e4351559b8d124deaaccc3690266066aacbc3af07625656031825eab27194c336556589fa5592ac8c3a50e6a2382ac7c7c5287f08bca1f558d848e09141764693893213d2347c6930d1d562e39a8760a9a300ac06b94d0a9c317bca708428a91f0354a475589914a1622ac3c155033107ce46c88670aee07cc29754ff84620334a7f8578ab0b08e41df5583828e1efcac0c22d2aff05d440588d50af155f60de87490a7155ee3e486b70e4d4f6e3dc93daaaf350441de5577834a55d639a837aaae71ba41a055718f7215042bb556f846252b2ab6c3e7099955ae36b814d06554a1617894510f324a12ab4c39f050a51a2ab3c54703ad55960a386cf09cd558e17a95618d2e0c6aaafc27521d155763e683c6aab743ac13b9204aab3403c8e0827921b119a646a88d7122a23f4382878d0cd1215e42b88dcaaaf13fc27d8e10aaab055c015830106794b8e04a824725c5554e2a28dfcaaa3089c0d38543281350242ba5537869e54daaa7c34f028a1b44195554da0d20b04874554b89fa37a2681d5491a06150c62355498a82151c61f53f78bf24fdaaa3d0e523f60b0483255458ca22382aa1d0e504ee47e2aa0c15f09e9515e1169456aa7f15045d5553d8e6650aaa9dc22d02f154e63678700aa6f0514a975535835a079a082c109020a0872a99c4f9174154c624484ecaa5f1efc11684ff28ad54b61d681b1043954ae0d88388aa5306cc21e853aaa4f08d40a78517025e0662a92c7c30c621ccc2a08760a76316dc1f193b10d39548e1598eaeaa4302f409a81eeaa3f436c82f82b32319547642d886aaa37186c154540f8466503aa1ac737286954660d89360aa2f08bc99787c5260e21a41de5515815640e2a4dc8e12935544e066822328e6544694780e6828706c40a154a98f8608c4a54550f81b20964178550d914a1212a4ed49d01cd542e118856501d21fc43fa87e311ae05942bc55098086030aa83c48909e154162b284fb028e4eec2bc55038922131aa80c2eb042a0d02a6ed4dd03a953fe23a94fd9136235aa7dc15f09e5210647b8840a9f3055427953db8aea4f6c3af4d25819a032c69254f789461332a15c7b9285553d606b82f0a9db53b4244879f0a7153ce1ec83d70a6d53c60d9855b024e12440f484490a6d4c6e0d881ea829f156c1078151029e1e0ca2a931aa9df07f407454ed891214dc278843f251953ae4688576a9d310fc0dd853aa9cf1edc111863129cb02ac9b254e3836e0872a70c07301d1537e9f880e8a9bb206442f54db90161feaa6cc27b0cdd535e024871ca9ab012406154d380fe4f5aa68c29721a5533e1d288590fc60dec09f82f50679533628b819c8fc311dc23a85d10fc210e2a65c4232021532624492b4a98f02b43f78880a98b22041f154c38fbe20eaa24d449077953069c58086a97f4f6c2ba54bd90ce069c399820309ae14b2a5dc153033552e61199406a8770aa41528623287552de45788d4a96b22fc46954b380fe03a2a58d28103ae52be40c8870a95b033407354aba89e0f8aa54c651019a4d92a35d46f052a0f14102820928d5529e3d0943ca6b308241e247db915623442bc4143852a4d620a0c14302820bec42587daa8cf0694a3354a58ca64bbca51c83f0cd952860d681af0055519e1cb9466a93f06cc0f6549d8fea2082a4dc8f90cd952660d89358a92f15e49e3817aa913194c06588d111ae4c1c3fa88fd265e522407354958f2e1e7c3bc5493850a4632a48c6e30f61523e32d84748d1f1a3c3d8548d8cb60b82a45c23726ad522615d866ca90f1e64178548590e223642bc47e18fc2208aa41c6210559520624485390f3e13c2a3fc28328fb189c166547b873a1eec9405479844651cc36ac3970da951de06580e6a8eb1e9417954738a8e51c63dc8576a8df0a543ca879907120844a1e546d91ae23f43fa88d1260e032c32992f1125e09cc074546ba87a1e841c45469834a519e39a837ca8cb186c153529b8ade4a6aa31c7bb28c34a043b0945f91ee) (q (ReplayFast.packedGroup 6 0x10a46e7c18b2729307e1f7856d25b6017427c84fd085a307c0c58428993b3cb455d8fa9081e09cc72f4c959fa615bc2b684c519173f142908df109f2379a5bac5ad0b02174c2e88abb00764eca55dc56f1dea4e947d44523807616b41e580a50ade084c2b685231f763f4c1f1887711061f8455d83d9262658fc7a68243104e2afc7038e1509f6308c3c18c9d039e3c3255fc56f085a378c6ee854309f63214097965e957715b42628fc50a4237d244ac56f0ada59023f0c56f0ada160c33995e52c823f12291c03b0b5a15b41f1887d11ea148c2628df51bf6150435345238b5a15bc2b681012be2128a26fc56f0ba6174477893a51f41037e64a8f2d1d1a137c06f85231f1e00ec2d6849b1f7e022c1f1887711421f847418aba8fc31f8424d8fbf079e225455f80f715752afe450849b1f7e120c3418abb861e3d2244ac47d0fa222547d084d300aa3f242118e56912b15bc9d28ef1081e014c72b47e1847a3b4a309c03b01621fbca62452381be126c29185211e3d149630d86488a4715b4052820d0426148c0f68c8a8a470294235849b039e5a64b478ebc81bf126c7d58f810b5a00ec1f1887711421e4c06f8e831e85037e7d9849b1f563ee401d85ad07c621dc1e8856f0a4a148c3f08de91ba22afc23d847d01a2037c7d7840b1f3217441f988270fa219540448475113a184a06fcdd10ade37a4713856309ae134c7cc8473081e227c5bb8e4f01be20723f0cfb3014a083410985410a861f840f68c928fc3029410682130c8e07b47b68ec9057a30ea3c9c0a528b1137e24d8f2d0f461e6c2b7856d08b2105420c840509be3eac7d78fb31f32134c6f48de70a821de4b2744df89363c9c26f8e5304f23b2a26fc08b0ade158c2b685211be2373c55d8de716ea37cc11880cd0ca21f0c26f8e251f4e3e7423b860709ae135444f889b2bca20743c9889501ea19fca8644df879e158c26984df1c523f442bc85a90c0e234444c88e10cfe1f82b4cc56d1be233ac2a386471bed5a5e2d78039049d325664a8e8cad2b148474156938fae17ea7a1c30f1e855a4601d83e310ee220caf28f1e992b12cc2618f2d192a3b047698ecb1d9216b401d83e30a4221dc4508e83061e3aca64acf2d098612cc25d968f014a15bc10682130ada07b4b488f8b1f0e3e047c78f670a42073c64a86bf19395a4601c85af07c616bc440883129555a3e01c85af057a3d9c7b88f6f1eda14841f1887711423a0c1878f3aac770f7cb1d8880ad1b1bf448a88e2accb2294b32568b8b0610e2b44d6870ade37b427d8dfaad0f15bcaa5c4ff2a95017602e85d907f558be2af81eaa8d313fc6ee48c7845a1efc2ba88c19fca1c1202bc679100e16dc1e588db01de1a943518221034e58bc17e82fb0a8a14b41cb81451182231c4298861103a553c02b9468ad0b129cb1f56838cf21a929e4c147045a13ec3dc93c90ae95a061ab926cacff223c993567d8c0e228c452889310fa10e40019326acf716cc1ee567981da4dfab3bc7531bed59d6257849aace71024b38c1990622067ab37c7dd10f93286052820d042615b408781cb03d214846454c9d8ada327427c8ca0acdb12c4b1f4937857624dab35c56d192637dc2a18dfcacd316cc96256678ada188e05086230881599643e83de89c3138426f966388de11b49b540d38036030a068c0d101a61f42b30c9150e09597e60084f918095976106821303d559662b69658acb715bc2b69638984b0834109856d1846150c5d48c11027207aa5d1cba32cb6307c2a38c24acb7150c2a28c2aacb3302c6068543173d586643a96191101523606a948cacaf58e42665655844e594e3f48576aca315bc2b685411bcd593e2b78deeac9b4cd408b564b8a06592645a8878a70303c433b9380ac8f1f14328822f280350041de56458f864f3c3f4d3f30cdd1f663f487d8a80350044375643a8be1d7ab20c101094558fe2b7856d2c79126e344849aac7b040424e563b900e0472b1cc3d9262539d618f82fa9cc739d49d28e628ec71ee43b15637992658d62a08c8aac671d240de8388ac630e741cb8be0a8c31eec3999460ac5f1a0439a82fcaa7f08e41b583c697472e8ca9f8ba4a64703bc33c811b26460bf25bfcb7f170558b62f0961ca563160c24248a7857a4ac23f5c8030fd52136453884cac570af412756298e7a14d2958c1c92562093ab13c6f50bf5589604580acac4706cc29e56218116587e3038436a697182415d934aac3b0cb4132561b8e7e1dd2b0cc8070235585e99c92beac2b1e7c3cb86c30ee9550637595409fcf00e40198fe685370a6c0dc838284af03dc17e8257049d584e01e837101de0a4c41c8835109620a417e857f049d4fa69f483e2ac231f1c2bb560fac061c0212bc8471051095611f825504ae4e02b06c7e310d152c611294b0ac0b16ec02096049d0703dc74156078b7652ae020824e9e130ad4ae74e838d061212732ce651e1139beaec88e49ccb3abcb038e6f008216eca5582af05620afc73295b31d05581e7578f0f008216ecb03882f10fe582e2dd960980820f8ab03c24f055e0ac4ada8ef6ac0b0abca55560390e6246a6c4cd891b1a150c63648f191ea23c2b00c57f07c557fe17e884f104957f63e083bc99a70e7466955fb8c4e0b2202bc23f011a015c00755f98b1a57de2ce86c8abe757cc47986368c67) (ReplayFast.packedGroup 6 0x307c2b780ef26fe0bec0b081630656147442a84a511623e6c2748482984b0c7c1968f4101de0bea291c7e1007e148a453c03f07c621dc42380ef05f6553c9bf45238af6160429147e18ba2174c26f8c1f1eaa15ec2c08e8d1c9e3e640208abb0a4717cc9d944df8ba2174c2918abb09be1f844538e4e89bf398c2e885d30a462aec37a84f70f4e17bc3cd87231eaa30947468e4f09be062c13c8fb289bf304425f84de984b398c2e885d30a462aec37a84f70f4e17bc3cd87231eaa172c0878ee51ed6137c2548c1089bf30a461284de9ed70864106819906b610249b78ee89dcb398c2e885d30a462aec37a857b0b021a8c48593371f36393c0788e749cc7174c2e887a709ee17bc3cd85230e465a2455d8e4f1fba229e37a857b0b023eaa291c5d10ba615ec2c085cb0ade15b44538f9b07b24c4c7c7849b095e1a2429187e1094600fc076801d07c64dfc98f887702d63ba47258f41108e398a73ac03d0235229e77284791eaa17442e9857b0b02172c10c821306220c347278523021a00f407888a702361ff442382791f6610247748f411cc739d49b748a7807a0f4c3d5821b02d63ecc20480471dd23dac1228063285a229c0158e63012a434a772c5d10ba615ec2c0856f0fc24a4496284c10a4603c401f937f07c621dc44088a1100e120c08e84fb09fa1afc3628e4f1c3e57341cf8f6b274a3b92962d29108f213dc7aa8311098d4a463f08f550af64b1426f92910af61604078803f26fe0f8cb448877110222844038483090a047427d86b92aa54b162b6929101e200fc9bf83e32d122204403811d03821ae42b0529186223a327eec3e70fc13e6e2b78eed274a3e6a7ecc30f1d193ee620a87e09f6715bc72593a51c693d562e985d11eaa09dc7274fab80824eca7aac56f1eaa4e947714e638ade398a7d4c26d04f238d2727c56f1c9d3e9e04a82a89f331c6c7cc4fa184f238ea7ccc18f09764dc27c7c4b32c7d3d462b6809708813bfe11892909df33f747ec87591ef13bce7dc85211f81386670c8caa9d57037c2308e6a8c6f03dc34195fe81bf037c22386369d4b0adc741c1cf016118de31b8e8c9cbb12ac24d493787ce131a31bce5d0c6e037cb338f2d1d561114769893708863b0249bc9371db600ec30482bb011216a42b692c507c621dc44088a10fde0c3c0588eb30a8a151c7418df109663b2a49bc3cb126e4b0c1f04e5d9db218de79686371df23a9477982791cb93bce13b826d1ec2373c7794ef99d1a3be430480df2cce18dc77f80391e5a16bc7a88f1f2cda58fc72b8f1309663c9caf48f369ea308f42d780390ade3d4478b93a504da3b7a7a8c3d10c12174422184451e263c9c96283e30ea621dc79b8827061e1a0c7814e199c32150c70e4ef981be599c77c4eff85820acc77f463781be599c31b82b31df118de01c8f2d0b5e3d4444083e30c6d3d4679688312d2d18de06f844d1e25037e06f8e8d1d62117401c8f2d0b5e08f478e8f3105824afc303808b1cae18dc25f84c11ea13d8eb4988789ea30f3c414882f10fe0f8c7c38f950fc219dc41346378ada20bc41587ed11de02c431b8f4983823d0e3a585609de30e9c36888e09dd7186c1554e57895a58fa727c5d30ba2322e75493a51d892afe11987c7077a4bac9cf40df81be3a32291c56f0ba6174474593a51d39037e06f8f270a462afc20a879b0f4e1c8c1f387a30f3615b46fa8dfb0a82380c22c8772957f3c9c06f8523157e59b420a83e70ade15b47278c8b1fa5393e79687a30f3615b437a8fbd0a4211643b996771fa1389e71386f70dea3d72713cfd30df63d8a55fcf2d1f76389c55f86f70dea3d5c7d7818f09724dc2713c79b0f4e10543914abf957e10547d74abfacda3eac2b784051f32134c1f38dec8a473c9c06f8f2d0a465a1478983cb0b5a00ec55f8e271f563eec33b83e310ee393c413823d1d91393e2b785d30ba23bac9d28f989c4f3cb42d696852d21327644783e2957f148c55f8c9c9abf20240bc4c9dad0a3c7a55fcf2d157e327472782791d9132762118522957f037c2918f2d157e3b6c13c84231cbd2afe2c18f270a463c4c01d8f2d0b5a0f8c43b88a10a42120443e88f5157e108c35186f7193a063c13c8e42993b1bdc27b856d193a17e47094c9d8ada560c2fc8c20984703341188b75a89a03a255fcf271e26160c01d8f2d0b5a0f8c43b88a127663cb437b96951d660c2c75c47e18ade174c2e885299dce4e947be45239e4e037c796879b0f4e1c8c2918f811f2a3e2c37a87e10a523b9c55f8ee71f1608642b787a70ada37d47038e1515ce131427d931318463cfc1a0818b1abe0c847a84abf8ba608fc37a85ab079e14847c3963f112a2afc3398b748a533e547c586f50b560f3c2b7856d274a3df42e885290a423e1c1ec93132c7e225479f8abf0ce6090c5bac827279514a610c856f0f4e15b46fa8e071c2a2b9c26284fb26262254611859703160cf49b745278a52149c9b547e19e5a15bc72382731dce4e9421445238f4e037c3cd87231e4e3cb43f085230dee1bd47ae8b75192b09b47674b758ade3bbc9d28e248a472dd42914c1f8ade3bbc9d28f9c8fc33cb43f085d30ba22aea3f0cf2d1fa600ec2d683e310ee220c7dd87e10fa60f2c3d3879b0e4615bc2b685230df63d8c64a8c9d07b24c4c1f78f4d0486209c60f8ef51c4b)))) (q (q (ReplayFast.packedGroup 6 0x4daab2cc06300c20d02b28c7bf045a13fc2bc40d38022034a5dacbb709f22ed267ac4ff09fa33d2b27cbbb1a0e13ec67c52c3a5864c9ab1bc0352cd1585e27e9426abe308ccaf855ff845613fcaf855f5a73e4bac46255f18f8e521446255ef8046030aaf4c5590ee523064608578abcb1b4438240b391aa1b44b3040af8166000c0574fe59fca15e2af0c1b1070d576601f86792665574e33c80ef05f9573608e800d016156a607785d2ab370f141028386ab33163c2c5832d2c3a0074184463787a218da12bc68304ad564e01c9616aa0b13f4af054d1ab1a5342a4bc22d292d4b4e116950485770aec96953718dc64dc2752c0891d4954f62a0953cab13194cac9554daa9a4812ab3c2272acd053e103814ea88308bca2052a7ab2e4a9a7e4c5db1f9126a611389a89f3308c47cc47db8a861f6a11ec4f904794f0e2d693c2ab0700ec1f15577aca2593aaafc5b32541554e28c9598aa7f0ea4aec5529857256a2a86c5432aa551562ad9454a81b1564a0648ed873e23b2a03c231280d4bbe1d492ee85230aec1484fe780823f9a349c6e30d2553ee1cb9576a9c71554a94547b844a51eaa39c22728e50f861e583e09223090448852e5869a1b4497248c58f8e2312a62c4b32b3552ae3e593aaa7bb4f74a558a73071e279aa55c391073a27229eeca5b15420e5c4e653d18b5a245a148c0890c120a429e5c5b707c54ecea2882a4a6e316942d1928d00561004279531f8dd653ea989c5db0bba1ec2962c54727b93f762a88fdca5631b441945291852a58ca934c0950122434a933c57729fa11da7eec4891fb9499693292690a42499a7eec1b30a7112563a084949fb3083c10381e8892b06cc24a85550a713f2630a85bd0b4d01a6034821c9f7f55647dcc27b2abd3ece1ae82609f570c2c0f54f9b9dba09ac71b4af3848a0f542f5873a9353150c2ba49a7934e26a42d3460389f2180a56ccad909f62bca5c4cd3f01962e227ccc0cb2a224f3a49ac7c712693dc631887b70cd93d86066865108ed3d6634586c89eaf02541554f518f321e843b94f398f921c8a772c56d29c53b663e6953e9d931454740c6bf0e5139e632896449cc30da40cd47db834e1f6a727c22703a9328611895708fb7089c0eb46038f7e54e22e9c67905f508f63df822d0fb6559202cc5d300b259d411e86031cfa3ef422b85ef07ce037c7e48ca108863eba301c0592cea180c72784571f7d393e301823d00b217bc727810f01be115c7404e4f983e016426984571d1a016411e86030ade08341098e8103d239840e48f708c07307c11e80590bde393c269853f0ade08341098ec91cc207a408784c301be180c29084431cf13b261f384d30ade180c2a18de89cc30f9c6444e4f8a7e08f402c96750ba6083410985ef1cf6037c08781e90832043c10c820d0332394c0b583e72cb1180e2b7856d09a6379a11ec45b00b3174c60f83cd082217bc78985ad00b2037c7468eab1f1e3b947278e7d1d9e3f447de8f47047a010434193d10c06181c7a88fae9c9f3b942f780591d1a3e3c06f8f130b5a307c7278e6d1cf6398434180f709a60104afa4e4f9dca17bc02c8e8d1f1e174c60f8eab1e2616b476f83cd07de104421484491c9e08f402083e310ee373c13b8f591eae3ce47b086072ba5393e1e68eb31d963b64764824309a61a0c07b86071c9d3dae45084829eab134cad14ee59fb2016677280591e2616b42e98f55275e3d1a7aac0591e26174c2d6965b277a3ef2798c0f101de3d123c5c52d0f161f8a772c0591e26307c2d6803f07c621dc3e984111dca0ff4786c00b26fd3b967728e5d1e613b9602c8f130b5a3b94b3c8b729dcb174c60f8ee5021e15bc2638f1f09a63d546444ee5821e59725b9c56f0ada059e34484a280b33b7c772856f0ada016434484a3002a05849c140598ba63c9460f8f0d1ed63b947898c1f0b5a00fc1f1887d116e15bc02c85010bf2382202cc5ad007e0f8c43c87d700e6059c43b87d308220ff402c8b7309fe17ec3e1857711ae1fd407481610ade1afc5c14b738b5a10442b796871bd217ec3e1857711ae1fd40748b729ed7058476f8ee500c63c4c2e985ad007e0f8c43e88b7021e15bc10682130ada14fc26396871e6214046f38543191207a405e80869e63307c786c4d31e3d3b962e98c1f19170fbc64545d38ba610547894e6bac6e32322e9c5ef0b5a3b942e98e6b04ee3af473080df006e072407893c09cd7174c7838f991d1a03c4772803f0b5a0f8c44088071cd63c340e4811c9dcb3b942e9c5d31e3d3b9677285ef1e623a347558f991db209dc7b04f319dca16b401f80f107c62204403811d1e6211a47aacf27039a3c32772cee51f323a340788f991d1a00fc2d683e3110220c4403871b0ade046c08e81610a3a12d476994ab057e3c32769ced3039a3af2772cf0704ee3ac2731c52125625792727d5890905322e2f78428984b15bc6454c1f8ade3c5c9d28ede8fc3116c21445298ade14a22e9c4a50935173e07895ee8a470f9c21444df87ce132a208c5d10ba6137c60f8fb90fc217442e984df183e3d541a185cf0af616042b7852315761c6c61293a508223ecc727830d1dc130963f0803f0af63d542e885d309be307c2918abb0e360f8c43b88470686173c2c085cb1dd230949b78fb31c9e0c347a04e4f807e0f8c43b88a1108e) (ReplayFast.packedGroup 6 0x5f7eae79012afbb0c74bd58314afb723d441c57d9863a5f5e196831aafab16e490457d384de42f2be8c01d04c95f3e2d985ad22655f362d785b50b7649622f2c5e504c55f2e01a9332af93129cb48530fa61e16e42dd91e2a04f464c15a91faa0334f5480c90271fe94f56be493d521795f2613c826b22a55f1e80c82771fe95f160b5909ea04f09e41369000a00719dc3524ff9af8a409c7fc826d20055f16be2910504e64302be2c26b04f245ba21bc88f086d5f0e80d8ff5056a4022be0d015229e09ac87257bfa3be573c8745653a02a439413c91f8a27f1f0cb2950d58d723ce285dd0d504e609e485d50d5a1aa09ac89f57bda516067abddc03f26655dde34a97769fe300f47f857b98b664c52af4c6c52bd149be93797b8ae9f43a48cb82b52409463e8c782b521b949be9379199056243aa653cca72e9d5ee68c691d3056a436abadc7c30fd15cc66d5973117dd5d3ebad974eaf6f041424e573dae7a310c1c68c68ae4f08cc11589ac9b275c9c6c957b5834e150c72757b38d8a1312bd8c7c507795d9e6d884fd17e95c9ebb383552e4d5ebe3e2866ca7e74fcc33557ada37a47e437b91fcaf5703fc09e57a98f86516abd3c2330f8e15e4975940e8e4b1ae43924ded9bda13ec60857a58d721c9ab9ec399071e333aaa5d54b2e7a3032b8dcff32e364d82272c6cf09c95e8e1ea83d30851329ebad822b044a2e92633cca707220e746334ca79b1a0e3c65357a18e66069c2a2852caecb0a541644d93aeca26ea635cd9307220e746354d93995a0e3c6c9579f8bc6198ab7ec7070a1a5bf27f2c7bf09f23f94301579d963e2da2bcdd46710be2364a3957998daa51cabcbc247058d5e560d392d2aa73058c3f154cfa99e2342952c147254a54e2bc9c7a10f32157cbbf5791827207babc7c1392e194bce3da84ff25e55e362b486cf26d52c7e58f8b21072e2d52bc5d38d0b4d5e2606680cb1a412c7e1c8839d163d5e1eb019538af0b150463a5783846615e2321c6430b4d5e0647b875aaeff191c3bc577d8c8e4cc2bbdc6470ab24cc2bbcc509256923063df86cf09f22302bbbc10b09415dd60969368aee704b418e573985fe5ce41c356758da20d24b3a57718f72499abb7c6150cc55db62a684a3099534e627d8d389a6b13fc27e8d3496ff05845bf576b82021312bb4c207067d5d9eb93834913295d9654f834714a952fe2a394beaec70a0c16356a1845a5a82bb0c7c1077135b663b8d6d072e37126bac38f1ae95a46080813c9c135a447049761184d382627f84fd1c115d8627c8c18aebf1efc3e08dc0aebb150c6de56758f8259d2badc233044e08b45cd5759ac721322babc61f05595d5625584a0aea7372463c83971add5d4663e85431b7d1e06b7a8780ae9f2fd41108c76ae9b091c165574b8c8e1dd2ba4c09301220872ba3c04b01855d1630f82a8ae87027410e56aba7e65aaaba0c51129f15cfe27c814d2e555cf627c8c08ae770bfc9b09739841e0cf2b9bc3d907a61312b9ac15f2de60d02b99c02302795cc627f8da6aad3153429a5283aad24a0cac5572f827e0d02b96c7331b0d5cae2a181a725655b161ec957d15d5559e2a396c52acd5ca627c8bd6abc30c1caf05727933e0d3c5205501848e09141249500ae4b04cc0cc57238a224d02b75c35b2dd55c861188578ae3f051436895dea5ab4b54ab2571d867a0cec0ad8262ae3706e41545719840a0f12b52d6a519d95c5e35f8726a99b04cca6652a3841e4a8a31bc2430c6d4f1e9e38574ae2b0f9c26757138c2a1922b88c1b12e1f0bfc1c3570d8ab607bab85c24504920ceab84c61f1f4d5c1eac88735072e24843af57058bb61802a6ed4fb072e0694a6e57038b2e167433147078a1a1c1ab80c307070d5bfe621839d1a195bf6b7a85a6adf7012409e56f98eea5bde22e8776adeb0f641ea84ecade709241ec86950b4d5bc628a872aad4b5a945d956ef931626342d356ed941a283c2d34a05940628142d356eb8606510ab74c7990f4a1ab41ae8726adcf1cdc0d5852cadc71424b714781a51a13ca383c48b26811c0e38387810e055b96284848b09d95b8e24592b4adc31b143bb56df836607a2b6ec22716415b6e2a9853aad7713ccb5d84eca8731ccc0d3875f28720752b6cc85b103d5b5e215948eadab0e6c1aa891ea97f52fcac555ff86aa57fab69c07328ad5b461ce8c408fb31f6405855dfabbe1c02b67c7bf0af15b360af8340ad9708843da854709fe1d8ea5f8762ad93053427356c780fe54da9c3d3870aed5b169808574ad874c7c1b656c185fe0c6ab5fd2d502f15af62a3839d2be95aee0ac84a0ad730bfc9b056b785fe4d84b5ac20f06815ace0a292b0a80b1f1ca0288c4ad631b3c27456af8f8615e2b56c14502e95aae3e18570ad5313ec6f547ab8f5a1eac3d2834106fe0872b53c6d1069e1c12b52c4ff19e1536ea6d817487db1b1c1f652a5a54a05e2b51c74d11c15a8627f87bf02f24a94380569f82be0cfab4ec12d29a933d667a964ead370894b4cc39d123d5a5e45f886a83eb156c3c1417b9db231120bbc17b03ea05dab49c0ef12715a4670d8c2d09f6383ab47c35717ed5a1e035826487db0fb42e4566dacda37fab42c1bd071559de0378262aceb0ee4b018704acdb303c27f8df8aadb11e4ab656618a9a1224262565f89fe3412b2ec6d1028a)) (q (ReplayFast.packedGroup 6 0x2ff41f7853f0ca25dc2c63d0d305e20a5c943878109e602ec09a820f03cd631611b8c0f17860efcc1c98c386b22f52c60c55f0ef55d0e15280992e8562fe1a992e6ad3f0d64b4f514584d209ac8075001a0024512c5ec6b90e5162ee1b086e10e5562e632998b78f861fa4c1f54898f865224c1f427f8bf209fa2f2c7a50bca0cfac5ad889062962cebbb94c5062949ae2d985ad0b6e49aabf2c5ad2fc95a3e1a9968eb16330b41a88dc68b1b16542c68600b15f16642c88600b15b166c2c98600b053091cc1458aba56a4a1ac54d31f2cee5a7ac53c6e106796296a5081e6b14708ac1178b12b14318f43ba58838d72620ac4fc345313b094c8a2580db01a40d40e6905e8fd71fac08d4437886e582a3b1c7b90ec5626e35b8f38b13319dc24258978a8e089c9ed5895b07e4bacbd85409840e0f1a456c6df09d91aee45f88ac8d571aec35585a68377089ca0441b7837606dac49c155312308d40cc588f861e0e1aa2fc75f28be5d82c46c1bd0e920e1ab01d6030dfd622e1a183c6b113164c2d286c8b10f16fc36441b7836e00aac42c3690339620e3e4988186d21c9aab4c43d2ad1502e0de940ab0ff154c29a47418e821d142d3587d802e00a409e573380265ccac3dc5dd0dc6169ac37c56b0ace61ba64ec03b193a6192c3cc8b5120d61de2b58567011e184421d58758ad6159c2b28dde9193619c4649868b0e7007409e58718ad615a42b28ddab0df221c3e9889310ee10d400183e2b0cb15ac2b39864b0db0794a6a586b895a4deac34c5670aca1d4c2a458678ad6159c3038432ab9315ac2b495c8b0cb022c21a48c991062322c31c10100555e2e1e983e92f15618602a83f8b0bf157cc0e585d8f960f02298c5310942127437194f8b0b7181c21c58598a2660c2a5bd6af296e13a241ec547073a501a120c241107950161199404b0af0ebc37087b0ad0308a403f9680b0ab4c9412758538dce13caad0c3d9091a035a936c5b92b411a46114807f24d91a36348868d0f61614637187b10d2213d2343c5e104c91a1634386850f615e1e11787c12f0e0ef2426c223073e02ac0eb45d38cf203dc2e9884d0905539611194e4b09f049409a80d6a50308bc1c69280b09b1464abd53ef81aa4fba7aec39d2f693d6e7ae8f5b043952163e38233290a0ef2c25c87111b25c829fdc6dd0db6169a321c35127f518f631e8642b0931f341b393a6b08f19443365579845e55e2c22c22f019a1f1432893ecb0871b3c27e8704b08308bc03f9579aaf203a29fdc07f2a764fec97356b1828e13f4b58583d8bfa60f2c1fc7c32e4160f62ff873ab0771f243b958398bf21ef406592f1107e4bbac1bc78d0cdd60d61aa92e6b067094c19558318dbe13cac17c3e51196152a56ccad92443488413b82712179179e2f387b0b05b4cfc0f4582bab1a00ac06b806305e160a612282f2b04f0f5c1e9846aa8eb51d41a04167899e059c2635825845e4a02c11c12d03dd6086abc80e6822b4abc08a55f78b8657dc324581f8b161654324581d8c8e1deac0dc6170c9160661b383c0b02f03040f7581586d250bac09c10f27316046a46948f113a2112c07c38d2925047e02c8f2c8233047c0028118acab1f0cb2a580d8396073c84c527f87aa49fac05c351068a2f62c04cc6f1ace0e5c6d04d6d872232aa633cc671ad9601e17385e4b00b1f0c3dc8dc8b00731dc6e285451b71384e7098e1d0a8a328abf1c03107c54b062d892c0af9f16ecbe757b98c4e5ee2bafc7bd2ebd5ace1a796b2adcb1b8cb7254458cb65112badc03527955bae37296eaabc31d0caf047078dc61c1ab4fc6eb2d3d59de2f596768d27056434954e38e8a538a293c5670a4d13862b584e0a97b159ca5e54eda9e653b2a52c3a9294905060a28140a6935e8c9a4564faeb65aba910d15304d243a28c0c5590d8a457e09984cea1eb488487a826d22bd431e8c0827704e2431a8c0d12904d24602a27c35106a6304267ac277208d2ed6b278cf5176949fe2f185a6a07b470c8da905d21b216cc81e944f257d40f61f1960b007640f28b2c7bf0ae943261388277219145868b2826d21f537b68b0922304da43da56cd1c121b209b48a24ad1af5a1be437d9206937337b46fd49ad935a2b644dc49ada4fe26b427e8ad0a4ff13fc27c89a6a4fb49f4bf1927f056641aa938c26d22a941565d98ced09f633a281fd27124f640fc15a9054a4f70b0493d5735ae6a4ad2c00c6f527fd06fe04e837f020e06fabffc18304395aa6b548df8affb43948fc826d229d5fee6d38c710a863692acfd59f0d4d179603185e4aff3083c29c48cb919621ea9ffc5b7007e4ffa826d06904da4132bfbd1d12fd3436c136914698530d4c6145005a00a5fa413c826b23055fd614a8388ad535aa4607516b9a9a0d2c5fa5023a2d6408c1359100907b184441e8910aecf5d9c6e153f58f864fd4336490392065ec2bf9c2ff1fe55f8e93e82b524fd564e9029031a03609e4875500781de564a7ffcfff230e44cc13590309fff5f8c7ff826d200d5f8e13c97e2afe35054481c9032f5d5fbe01d9332afdb5cf466f57eb99ae30ec1c78ccaa33b41d488082b3233940168028ffd04da40ba9ffd3ff07c55fa6896827321915f9e12382c8afaf5f5c1b657e58b6e44d2bf1d0cb04e644ca65cc353069a32e2800c27520015f8647a887d2c15) (q (ReplayFast.packedGroup 6 0x2a4cc8884290bde62bc73c853f2e6e2a0ac88c5171505643e54d8a7d0ca20334c87590d9536258c53e8651019a01ccc868aa3321f2a4c11887c301d21fd43fb88d7120260fc9e7866f09ee14fc2fc8a83153e5cde35b9736b0ff0f5c1ec873d30fd64360398a9b14fa5276a4e8a92b2172974399940b151d5276066823101d21fd446b93cf194251cc29f8a8f2682273a9ddc20f040e07aa8d0c96300fe267a3bed1a10efa44ba8d0c2b1057e46829a0c1b329e5484e4ea921195824d040f7921103662af42b381b114c60e940d1896b0462640c9098a83279a2b342a0812d134a2b24c8493bb279d4a063288aa4a42748444b599032682609c0f781b3157a06c453181a324264a043238acca5031f1c118856714c60e944fd928110e2080cc84812d1349484e119839124254d0690881b114c62b049a08a8312d61f1c0529903018227ec1c6943ea68348444b59903158206c453183a503662af40d18ac90f8608c4052856707b21184a4e80e732121fd405988d71db255c42bc8acb159a13dc27c949526822ae2c81c0cd154948469088ac0aa4b4d8439f830f0eed4846c7f89a5045a5494afa921114c64d84c818a8306a22b24c4ad89512d5640e3e5823732054846c7f89a52bea08b4c84921115066124c7c8acb3097043c1ab87bf2afd4846c7f89a52bea48443e380c113f625acc259280abeb13fc27d95f515961b7c55c590987aa0f640a2814731f957d627b84fb2dea2ae2a92d4f3157a2b342a095f514c65494565984915060e44c82d40712d55496a798abd159a1504c7f89a5045a13fc8b288d311ee484406095f514c653cc55e8acd13f60e54a928ac8abeb53cc55e8acd0a8263fc4d2822d2bea2a0cc248acb09fe459446a8853320a641e81993acb20b0bd417f96b31489640e7d593a6abeb2b34c7f95f5134963fe11a812d03d557d6a798abd0a8248441a880c113f60e6ca025211a9e62af493b81ef03da043c096821f046e2694541896b1582484453195f5159a1504c7f834306aa0d1c5658a4532030bfcc5358ff87aa0f649e48ab909de13dc55f55f5958226941ea83d92d724d8439f8a45061e0d1c3bb87970f9213d45648acb2a966252909c3d307ae484a908c1ed1582087ca798abd07a60f5cc7f9211159a484e23586272a794846c7f81ed158208dc54187c712d607bc09689a524ee53cc55e83d507b24844c2f89fb250221c446c95ff15961f243bb879f09ea2ae427d9720a4230f5c1ec86b906222b2c27f83552bea484c2909210b1ff07b4560823715061f1c0f7812d134a087c08783d507b20e341c889fb159a617c34b86b9159613fc1aa971f2a0a63f65229541157163ee0d6812503d563e611b81ea90af08b497988572d6563de11a952cadbf08d4b6f476f8ab213323b4c76f0ed21ec26b6c5c31ad963d635e8728b1e71a3425058f18a1a4d02a15c547044e50aac77c09f088153b62a694ec8c2f185430b87b0b1db13fc0a2834f2a7563ae344831aaf9f63841e25753840e0854a4383c4ae6b0ffc37597349b23191431f85a69adb4d3c2d3861b21a5172635e85c898d35d4c6b68c69073a36426b6c38f1ad95f361ad8086a2271e943cc872a8d6b5f34be791130b524442354c6a90d6a169ac5dc7cd3175597eb2f8bb8ac371f2cb0d54c787c200eca6358e98dbe13c2c73c3652b090a9e30d82a6b1cb16dc9d756e387aa0ffcb7185a6b1c70f541ff87070b4d638610482f089333d64189415987aa0ffc0ac84f10932169abb6d76d099d637e2e18f58b1bb0b4404a82c8b1b700fc077816d2c312fbe0598bee854f3bac153809905e14f0601f93c0b1b30d64ac256bf89fa051cb5f96b08a27055436f851309e1635e0d394b4b1ab089c2a18576b1a7186c1628f56ad9f08c4b6756cd82a65a1a9dfd3bf023124c649890eb057a41aa23fc6eb2d990f4602a83d10fa61f4423f95a4b15762ac9d258d184ca4d7403390d281f303e440f58cf8cee49b2c0ac6e130295046a0880e48ff705143fd96b2a82f0e3ca0b58cd834a0e5c0eb54b5844e150c99494b50a593a0e0458e82b1970af4ae754918ade5242c64c45f05a1631e1ac8264b0c70304168468f8d1e0c22ad6c67701e256b2b15c5b92c55560e8c591a306e246ca0fbc5bb2b0503ae022986281cb03940fb80eab06f1ef4436886f122a23f4c1b8704b1870e9c0a2881cb033082c10b8198aeff1a6c316875aab1f1eec0d385452961537e066958ea7e70334a6f8f6098231b941818340816702cc6088bb38f9a6062059cb0d181e30342fc98c3181e2c34bbf8bb301662e7c60688ed18261f2c055853f0a86302c9f9873d0c4e1de2b9fc7bf2e7d631613782730e095dfe60798c518261f2c0598b9f161a17e460698c30a7e150c605873d2efd63166068c0f01662e7c2a38b0d0bf2630e73c8bfcae031d0cb8053318e7e4cc2bb8d81f26ed52a61ac83be816702ccc248c10a7e752a45fe40b3a79a304c0598bb327e62f8c1ca86ed181e18c48e985f9303e4ddc8e853f3846e0efc0d880b317664f346098237181e18c42fc93ad206630347d5853f161a268e9f993ce908318c439a82850eba210499740b3961a303411b8c0f279a304c9d683bf0f2e1e64c6298c3068608c42fc88c118121ed418f89a309ee02ccb9049a393462694c6380c504220854c2784f303d6) (ReplayFast.packedGroup 6 0x14fc4c64a438f7a4fb24c6c7cb29a60f123d9c2cd0576205c932853f1f961ecc3e5898d06b2534c1e347b387aa0f64521954106b2631c4f18ad730924e9c03f814715f61ecc27e835728ae2bbac63d8c731c2274c5539849324e2acac70d8c72acf0334114807f01d2559c3fa88d70aed631e3d987b7274e27a2ab3d3ed13be612457a54d3845208dc4e989df318e278a521c229138e290c52c984914aa1ed403f8a5327db033432885f927d93f2e15d82cd1f96271c4ca94cf86ca4d4aa65c5f92c893f2e15d82cd1f964b4ec7389889f973f2c15d4a61866609924fcc23127e926369e689c6859b0aec40b9265324a26344fc82cd28d60f541ec8a61156e29d452c8af9019a0e940d2954115ba2bf43e192d294c30584530839726f24ed2530d46b0446298453580cd29a651ca166c9f9131a51ac93282230a7e00842cc83d707b20c7c1d38145299e0b345308a6b0ad60334a3988d10fc6068c0d38a670a7a1e543d083c504ca6382166c145074e088c29f81a5072e0b3455687b932664accab380dd29964732c99c4ff09f62acc5528fff154d0b361cb81a5028a0e9c111856b019a630c3f182031256204c42f98cd28ce029414182cd0c4e562c3db87b915dd533e1118ab714ea2be42b580cd034a630c46e93cf15f927e693289f9019a639c4d049f994162634a359265044614fc4fc98e7137a26544cc8735072e06941ac83c1135e26dc3cb94cf279d27e6505946b13f20694c738998941715942b58aac93f327e446e98e7137a51cc4d749f9874e0c7ca3582230b4600842c8859f0b320f541ec8861103a04fc0a6826513f2639c4cc89a728ce13d414187a505d927e64de949d15b926369329933142614fc2d185910b3e166450289f9019a088c1e983d528e6235c3fa80e900fe26345058e790bf2538428d8a0eb273051cc9bc4fb28ad64ce93280ab0382009c00c80c3044614fc2c8859f0c9264cc8358631156e033407387f511ae4f3c57c593381562ac457e951315dd649615d94ab30ba00842cc937906ce0d64c5782652031631e06694d3279d5e8e1ea83d9028a051c527968daa822b4a932c97512fa49945d98980ac47239436886cf29532564aa0896ca4cb14fc932894d12ce19442fc9654a8f308141e3526592ce15ac29f83d707b23f2c4ac83a7309226043df86d112fa194493288d111c21cbcb1189710e66157c4c252658f7e59442b8894909f252744b64fcb846e52a240bc8171f9664dc4b54fcbb15e26044be85f9130225ac4be87bd12ce19442b583d307aa0f644ba98c7098a5e8c34b80731f9625b4aa0949d12b254dc4a44fcb87ae0f6427c86cf24ca3f2cb46947912e1631e28b8509129225b411683571181251e4a6934112e1205e15d8947102d5df6bbe8af50f862beabbec7bd0f7e2bba348caf515de26bc56985f90d215576947956e9fff142cc8b4ff99ffe40143ac8ff8a95b0f4c1ec94518272131a942c2372ab940ce11b83c285e749cc1794947846e00842cc8947295209924a3c237077e251c0139285042208dc2cf93ad1f561e6481982ab05d9251e06093ad0f3208dc1df80210b3249ccc6348178576009c00c8947014a030ca359451326652b440b8acd004216643e5977d30ba0f143d08209318f631c17854ad8576251c0138019018664cca288223014a52b4c9c9925019a64f407387f511ae64fc362992db25a2be2c9fc3d307b2131427b983f303a2be2c9ecaef0a862b92c9cc2bb128e0294013801901865144c9994ad326e1184c9c993b8d8a1deac9cd8af15fa2bfc2fc91feb26f1454c9ac3d307b21afc26254ada8d6205ec8f8223102e6334535951314c1205e1118817102a1fd44699473295a2ab2a28d451128d64be4e3954113ad514605289d313c619441e983d513be1f0cab787f50fee235c480983f0cde13dc2f785f90852279476c9378928f16442cf982728a2251c4f4864913a615ac31383d528d6272c4f186510f6e19b448088f911b22274ac88f610d96277c1188ca12f5215dc4ed84f709b26474a9889d6a8f31cbc29a4947a8a2609c31385910b3e1924a3582af044664cc4a3947915f229acc8f8397239d51e6c978a61156e2aa41cb953c928f0f2457e894714de51e4577593387ae0f64a798535040a64c63ca83c4b25f19449fa8547325b150c575592b89f62622c94c7bd324f17e4b405925955a150c5545451b04e191c3e583c504126494a288776b24b009c2cf87a10e7e0aac8695451b0ba51441869718a8a31f2c1e2820930ba00840138599318e5142b14c3d707b258a2c91c6512f515c663e5971926c164865708a6b072e50e2c8fd91f0a8a151c570591f93be15044ed591d93aa151c560591b82aa13bac8cc50f322f1b7cb7a4a4187aa0f6436886cf14825504543591582721332c89d341151d644617f8314b21f0b0cab7590d852a0b1aa4ec3d507b251660aa851109dd0aee53e8a9b12c6643455182bb293946861cb958a857746844b1990d15462a6c53e80cd05a60f4c1ea8a9304620aec54795710a82644446b8e790fea538215dc2310ca20f4c1eb82bb2682273ca898547014a51649fa42bb87b20f5ca058a5d0e6a08c43db86510ad60f2429f85550aee4fd473c89cf11a2234c31685f12a260e5cbcd959111ee0aec33a9342b21b643454d896314fa0f4c1ea990f2342))))) (q (q (q (ReplayFast.packedGroup 6 0x492c01c874f2c5649b441485831106598c21d40f987a60f6407c910d249600e42dc959f2c5503e6045856907920f6401d83df10ee21f444188f5087210d42be85830b0a0fcc237869d0fa23f0c07c460f83920f4c1ec90b131964212305c3d507b248cc04581f700760f7c43b887d1106228447a843930b615f42c1860b0c1e1b6422e923c8db3089c2b4853f09a613542428f6901e203d40ea90a51026130447092350f721a720fbc3d307aa0f640fb45d78a9a2b820fbd22b09a648a202dc05b155a016ca1e8aa7287a016c0fb853f09ee13ec55985d7280e259a2ebc3d307b2208435b84cb0266268226bc3d507b241c4269907283ef137455384fb15663b644d0405b834e159ca1e853f0b4616442cf85990ab207dc11388bf0576137426b8adb15ba289c76c87330f7255c41d4865b01aa269c46888dd24ce22f43f188e1318614b402d85d70cf61b6444483fc89af13ec11381a721fa033426b8ed9137a26443dc865b0f16499a26bc227034e28dc57d977d15fe0ea432d87330f66135ca5a50fd93023b644a448bf89ee22fc56e8945873a1f1c11381a7270e15dc08788d3272223dc34b94b0917f13ec41094b891371f8ca75478b8f1653aa410c39d15fe26f440fc6bf02660da418e41f7834e0f241e983d515ea2b4c4a28af90e6620841d18225073a48cc40f881910ce52f40ea81d70a5a11bc01b80f121fa48a4068887703ed207e438947a8f67159c101881f11ca22fc3d948218e66069c2b382bb09ba28bc76c83a901aa26bc0a38221103e208445f889b0a5a134ca22523387aa0f5c1ec923309a648daa1ec4f707aa0f5c1ec95412dea13bcc8b91230d961e5c3cf813f041e081c29e8a9f132a0ca442a885110d250f44dd8ae715665a544f28221034e54fc51b82bb2d362bfc868c55921a15a5627b9917224626ec57a95b18ab657d2a1ec3d507b2550427b991722465bd43cb84ef040e2a7ca1e84ff134a56c42ad8988ab6313dc89184ff134a0f541ec84ef042a0f5cb7a87a51342083c3cf853d13561b2c09f8995065221444348855044e069ca9f855914262642a1ec4f72dea1b2c1ea83d92a82645c891879709de081c54f813f132a0ca4428886910aa08541eb87a5041e1e7c29e89af15c22ab4560855b13be156411081a7142654fc5174a1385765a6cbb08399071e284ca1e8a74932b13dc1ea83d92246645caa0899514aa13fc5274a9f86862a7a868c4f722464342ab3c26b201955762ac8adcaa3b0f5c1ec93992a222994a058aceaa2308940d381d4a9631ccc3dd875ea7d313fc569478b917a15a426984db0f15448e1ea83d932354486a8e94faa1a3409c4d2505b815652c2813d5f515812a8e0b6937e91532a4c45482bd0562416a454ca93208e0adc868484f909e4392451d02721c9213e8c982b320c90bf65478a93055e009c2cf83d707b22a8c8909123224e03dc3418521090a22a4451884f11260bf4ae3836f05564342551d1f715460f648f790b9808216ec9f450b787a600fc01e910ea16b0f4c1eb83d9098e42d485b90b90a422a6a9f4d3e92d29534e8728269229d532e54190e504ee10948fc54998dc20ceaa2bc2bb14494bb601b95b0906f03dc1b882fd106e4cf2956d66f07b9499609984ca9fff06c41c14fcbaaba60fa551c3d723d1121e2b48567090d2a7e1e38d9295372af4b149341323a2b32549ca8f2b9e4392547c3d323b52a1e15d82a895070f4c1ea8429202a43941e991db006a00842cc827504d646f48a78a832c3a46aa541c3d923de1a0c1e991db0b3262bc97b86ed266647f253ec27521c929763288ab294834b441f14a1f8f3e1e5439349f98f925e924fac9d328f62ada3f4c7c3307e19443f449cf8a42571a4cfc79f0ee9258eaa08ada928f2964aa08adc8d2314fc2a38541128d138e1d383a9142d137654984dd15461a44b148a8f09c6029415d8a9b143e258c06580270b3e08c47cc80e70a861fc44e7930701824cbc15489f5050a267a271ca930d22138a4cfd49914b9138e4b182310576287c54d865309ba2a8c1e983d9304e189cbd484f709c62a0c26286b7153d1a4626e8aa30ab22a0a26ec691152613744e7853f0a82644a4c6c0a501cd1a4654184dd139e156c348862715261ee415d8a1f304e02944b180cb102f08c4a8885768f671354296469195362a4c3d9853f0d211ece54984dd139e4d0454785410d230aec50f865313f2258a26eca930d22137454f87b514820aec50f83a907ae0f642b282270a8e138c2ba88d111b22394ac8990a8d230aec40b8a1e89c713e427f8a87293a267a26ec7b30576287c1d48a930aca1ee4113854715063ffc5438691151e069c39984e3297a29f432d88e509aa1374956852c89c7069c7ff8a87044e159415d8a1f075215d4b9588d1117a14b427188e1102f194c54d47b38576287c06589628d232a0c7ff8a871526151c3dc82bb143e0ea41e983d707b2502c2a68a5d29e60694102820f14fa035435f9553098a267c27b92ec859b647cc9689e885770aec40b82cd0f662634932853f1f961a444e989e913c61edcab34691a4ca14fcc24822902c20c7c010859907aa0f649a993ad2efa0d0c3cb879904ca5d4c17884f5018a1a442bb88d70fea4b4e11494b29f97499429f92d33092533c4d089b713761944a6589ae931b52ac9e6898924ca) (ReplayFast.packedGroup 6 0xf6427b805b07a6071407c912328a21eca0e2c4f707b203e402d912307a626bc81384c5038a1b1457c41c580b60f641e984f701f2448c1ea84ef2dea26bcc8b8af5204e1314263830f021e1a5c1eb879f0a6a083c3a587b5295a0b344ef8221070e648207cc4f70c1610ec07c81c5158110ee305878b00b613dc1e983d91041071645f860b00b613dc1e983d909f207144108aca838b1d3c30584f7038a03e44ea41c58c16016c0e2843b1db213741c789290f92248453186b9128b1cfc3bb49298c1613dc07c8acc838b071402d83d907a613dc4a284c50d2e131c08789590a86069c727881511a624a4113932915f925662a182270f7250e24a2c1c50a8624a41138acd0f722b24c8298d512d60aeca368a24925322fc305805b09ee0f541ec892106d227e4a5586e109ba29141a2921f09a64872490c05b09ee5cda0e2c8bf0c16016c27b80f91536071245fc60b00b613dc1e983d91572208609984c68e9f182c02d874f24211e2e55c878b1581204e32897f08e9f016c27b83d307b204bc263460b8e9e2b4c02d84f7104264d4305474f80b613dc3a788bf326a204a45fc05b09ee1d3c2d185910b3e16644d384ff326a2b6a410c9af09fa2bd2409c4f909f626ea02dc45f00b51eceafa89a48f1713e4565474f8c162ae236cc4250e51183eb2483de8a571d6c26cc7350e66299a21dc39d1db2137202dc52b09b2016c27b83d307aa10a422e807312ea2ab421d8af90ab22b0221dc43b13be156c560443b819a088c21d82bb282651ea21dc223019a1a742d185910b3e166451794e701d228143f8930728660b820fbc3a307520aec517405b83ee016c17a853f09ee0f4c1ea842900e610ec11893cf11ae23743fa887301d203340659903144215642ad89f5057514ae0fb856900b60bd457784f909f62b2457d89b70ab2156c2a693a115fa278c5728a53034e0e9c0a6822728e625f455893e511a1136630784d908ba168c2c880270b3e16641688a05055249f226dc7c50cdd136630781f712ea0aec3e283a3155a1a742f7856909ee0f5c1ec822f2c8e033433798450686109448088f902de22744d78f6128464cec26c84db253e1f8c397852b0a7a2b8234ec6511559183e2f781f700b60bd429f843b1cf2183c4e9855b1549183e29f96550c1e2a942a68aa88c1f194c29f84f72502156455b8a21128a0aea21dc4fb09f215a44a4898112d64e842ac855b0a9a25644c2894d12e20e9c36b873312ce1f0c328843a8b0b16bc12b41f789ee07dcc8b91230b0a183c34e89890ab6269234ec4ff204e156c4ef460f95ea26ecad889e48b0b0f5427b96f50f4a0f5c1ec84ef042a083c3cf853d132a0e9c3659123322e43442c2977d0c1e2bd45738aff15f629742b28733087710ec472460f84420e9c27f834f15c22ab45778af90ace069c32887332cba238406a8869142628ba2c2c9af137626ac4d08a0b137a1efc39998d5136e551446841f79572161426e81f715b6016c17a85a30b22167c2cc8ad309fe269c2ebc13306ca0c4a2c2c1f715b6156c4eb853f09ee168c2c8859f0b32156456e839d27d2269c2a68ad30b0a2b3a0fbc55b13ae016c29f84f703ee1374aae82f5073a0f4c1ec86bf09960c5408783432a3a52bcb4d41f78f9a156456e85d703ee08141b383c68baf1ee456941f78ab6275c1d9855915ba0aec513805b05ea14fc013859f03ee27f4154839f070640fc9418a6483ef156c2ac8add2ec62b4c4b683b30576289c4eb947311a24c1c9978ad680b750f402d81f713ae156c55c44d78ab615644f441f780b607dc26b84f70bae277c07c84f913c9175e02d855b03ed135e2ad992b13bd07de29f85d7159a07dc0e2c4d70389175e2af89d483ef182c0fb874b13aa175c565460b958213ec4d241f782c2275411a81f68baf13dc27e84f9135e2b0457c812f046a079c10781b1033629ac1b2839109b9135e27c8ac083ef269476c84dd0722298c09693b681f30f4c1ec86bf24c9016e02d860f09f22b042eb81a709fa26bc29f855915f21ed430584d703ee00ec1ef8881100e04cc39984f7272203e434b875f1252046c43380f10a59182e27c84fd0c1626ba307c05b287a14fc27b85a30b22167c2cc8ad309fe269c55c85590a9a2b7456785850c170e74c7384dc8b0b1efc1e983d924ca2b7439986970ebe24a421dc8d931a90fce15d8a2681f30f541ec90a509a642a202dc53f00b603e40e2cacb158257d44d28ed9320a137207ccacb158257d44d28ed909ba0e3c1ce839914c62b344fd873f0f921ae4ba5405ba87a14fc27b83d707b2016c07c8ad3159e089ca05854f14ca2b7439a94fb0f720e5ca6e8859021e24849c886970ebd03e602d85d701f2135c013859f07a60f640e284d3208a41e4ae782af07320ac415d82a920b10716013859f07a60f5483b90432b9e0ac41578399150e415a07cc3d307aa0f5c1ec860b01f20714c65924709a648fa0e2c3d507ae0f6488b84d3223d03e60e483d307aa03e426981c50982420cc6590ae838b134c1e983d5038a442c92282bd0072633a0e2c08b07aa00ec1ef8877110610e42be85832666447415e95ca81f30f4c1ea83d90c1e130407c91193196490207cc08b03920714113856907b2136426d80f90f720e7c1f9803b2b9e0f7c89288772666220cb4543f381160f4c1ec910d1f06)) (q (ReplayFast.packedGroup 6 0xe7415d89911f3226da133c0e107a60f6413384851311099e07083d307b2099c24289e484cf099c40588d52ca1099e07180e107a60f541ec82672a820d5c24282cc835306a49f342cd845a1ee402d83c907a60f6449e869113ae051ca9d8175021e00c4266853f0aea235446888af122a2264b589565059a1c0438285d100aa03c434d92b90ffa1f4c45088270fa223a4c4c843101a2195423a426784ce0d0c1a78d9326a6271a133c22d0f72016c1e983d90c06133429f857511aa245413398ed0ab6271a301c05b021e04e40ba8145138d099e3dc805b10a6180c13396a68c070f4c1ec89c7090b04e42ad84cc859b19ec34c870084cf09ccaa740e3859a135c1eb83d901c6069c0d28aeb281629d2071c05b137a08b457f87bf059a14fc2ba88dd10e623444de80e315fe08b42b28267147660d415d42678752099a166c9bd01c62bfc11680e100b60f4c1ec984b09990ae61ab817481c70f541ec8147028a251a070c69701c226f457f80e32ca2235448a80f902c70d0c1aa935309b9038e0708aff0f7e26f4116869700b61644013859f13d2038c29f84b50aea2a4c46a82af122a03e41aa82bb0552192429540e38f7e08b42b2805b07aa0f6407182bb14760ea40b1891901f20d3c52c954115ba051cb2888d105725cac065898485730ea457594f30346099e4c280cb0fc5058e46c965081f31efc02d83d507b203e2071c7bf045a016c1ea83d906aa038c07cc7010c061b444a340e380b6246448d88d910e626a41dc96c5071e29d2070c69700b61ee407182b901c20aec07c816313121a441aa870112322364bc1416380b60f5c1ec839d2d7a151c30583550e5e1ccc29a89aa81f30f5c1ec89e5073a151c305872f0e6614d457340e181f2038c15c83d707b2038429a82cd02c507162848a4683870f541ec8a172a82289a0b1c697090a0f641eb85350f72016c133822d0aea235448a816313ca1a441ab870082c707141ec83d70a6a1a5c24282670f72070c9bc816300b608b42ba88d510161cc451b895506ae01fc0bc47318752016c9bc81632566032c381c0d512cd058e1e981632056573c7fe42678f72016c38140e18f721a5c02d872f04ce53cc166860b01c21c0e4d58989132226a411381c911ae1fd4a3b894881c31a5c397860b0f72159402d822d0aea234446b87f50e6207243818a372712260406580e08e071ee434b805b045a15d446988f70eb6189c46a89150d2e016c1ab87030bde4e8c9bc8ff88e631cbc4f289c307521a44470865313c51a461ea83d90d9e1b44c9742678e5e1e7c3dc856507aa0f640d1820f09ea099c2a3898913ca270c4eb89d3045a0ea40a386cf0d21099e1ea879f07b2083c27a82050f2a1cbc34b805b0c16099c26e939f073a23544c489e513ae24541aa860284cf00842cc83c706b2099c9bc92f72009071634b81c50f72159402d83d507ae0f642a3991f13122794a0594f30a6a08b44e581a3041e1e7c39783a509ea274c4eb81470d9e1a444e182bb2daa0d54b0746918cb639ba0e2c2af0f72016c013859f07ae0f6434882bb055212141cf877d038a2624313940b045a276c2ba87330e9d12161e983d707b2182c39787330e6214d457389db13565b2c088922f247248ecb3e84848d23016c1eb83d904660e6c9cf93db11a62374397873311ee21cc29a87b313550ae602d853f096a2a4c15c805b15260abc013859f05760aa4295846911524672295c05b11462a4a071c0f90d2e156c07142b987364092071c10f2682038c2a0878b15ce26ac15c839b2bfd0ae63c593410a821ee415d84dd145663e40d88a670d220e544208ae481c7043c3dc805b050a038c15c8575046208b44a442b9a6821ee446988dd11ee21cc15c822d0f661374c7c81b10a5618c426c875f072a29ba3d9c39b2daa52c457342b9a68226ac399875f072a0e6c4cc84dd036263e2142c10f302d038e08787b900b6168c2c8859f0b325bbc507822d0aea234446b88dd0fea21cc0f780a5045a15944a89835021e0aec26e89ed31f20ea406581a32a72038a07cc2fd01f204e415c8285215a1e2e9a08541302e2802142d3410f721a5c013859f055e42b42a08ae7135608b43c583550576137451598f90362299c14282a921211e2e02d83d507b25414b8f843b959e550452542b9a6821ee434b805b004e167c21d82af072a0e6c15d84dd055263e40d88a6713321ccc2a0822d212a15d415c874faf02234a21dd341302e0f4c5008541087642ca17ec05b004e167c25a84c11526421c15790ab07360ac415d82a9212503e607c84bb05f9182e02d989727b608b44c442fd8f720f541eb83d905fa429c8528e93215242b42a3991f131253cc29a822d0346083c3cf872f09ea275c27089d285fb1a5c17e82cd213d10eeae7908885fb1ee402d83d507ae0f64a0594f30a6a0814107879f0f2a13d417e8397072226244f289d709ba051c11686cf078e0d0caef42fd8f72016c5388999139629943678147045a0e74aef988b09b907161cf8395139503e602d83d707b22a4c17e90b5061e483c9068547323e0e54a0589ca80b70f4c1ea83d707b213dc02d80f92a825bd4277991722461e5c3cf82070a6a07143d984c5098e10ec3628311059a182c54f921524320f1c87b85bb09ba0e6cae5460b838a13dc07c9123322e26f427f8afe8877) (q (ReplayFast.packedGroup 6 0xe8c14781d505fa5bb457a87c715660334b9081c5146e050c0fb89e4838b058c4c08af50f8e099c4dd822903890a3e0b18ab302c626040668af507460ecc0b182671376006418b8ae700b60f541ec87c72be2364caa0828f15b65e544f242fd8766058c00c828f26cd07de0d38543086107560b1801907320a3c4f2416380b607540fb82fd02c6145c541896d00e608c4b6788d711ba1fd443980e9317e032c1f943c99142568a17ec2fd003214242ac83d900320f4cbd942fd83ee075400c85a30b22167c2cc89a715ae08b43df965111ae1fd447e83d307ae15644b68aa7019a039c3c9984683ef075400c8ad302c626bc1ea83d92a82293c1a78145062e2b8402d8975045207dc404817900e6142454141f792ea03842b381f710a21f8c26b92b103560bd4a8c8a6a83ab0754133c51700320f4c1ec85591041075600c82fd03aa26bc02d83171356262415c88d3102a089c2a181a70d8a0f4c1ec894904ce10ec0e942678b4616442cf83d30b320f5c05280ab2dde156413342b98f7e26a20eac2fd00320c5c02d83d307b2051c36281d513b608841e4880911a21214266810f0571121618b805b0a7e459457043c980320c5c17e81d513b622acab2831715c21d2c02d83570f7e08840a3957f1fca230408898990b562284482900283ab00640a382fd0ad2016c1e4848503aa13641aa817909ae202226cc1d5028e016c26e84d9101205e41a1985c89b307540a3856909af277c0fb8975034e03843f14485879201fc4ba443b821e1dba1e4c2fd003208b43df86c5028e15a402d843b021e594411e957f11aa23441e4834306aa202c45788bd034e150c94a82bb09ba05ccb5887cb078601cc1028a83096e1ddca92872f121e1214b9584e101ba259a242c3a50752286a21dc6c507a60f643b743c991aa214c468894d079210ec3f180cd13a510ee0d181ab13964d84b5c82f52d66271a1e4c3a307520aec4e143178a9e58a217ec019051f15741e983d90d8a6452133c64708d507561108229129903e6118948881c7462c86c82b320b901d611893d6804f0bfc189401981c601d40b1813300b6009c1e9801907b2075457f8add0f7e1b3c28b8a93098e132c157853f0d2e2614118857511aa135c48a81c1015603e437e80c319e9075603a813302c2016c1e983d903aa145c26384cb05fa42dc08c880310fa0f7c54741d580ea016c0ea839f0a2e2a4a0eac0e300ea04cc28b8547044e016c013859f07a60f5c1ec8a9309960abc34b93db0ec61ccc313852b05560aa4a0582bb15ce0d4cb5e40e380b62be407189df03aa2a4c1cf805b15260abc4ef8027003225d406180ab20e9075628b807482c7143489140e380ea156c28b94ac80eb01d407189df0ab601d407189df02722bbc34e8af915ea1ed40fb89af00b60f4c1ec94ad268213342848ae10d2e2b4c0e187330d9e238c48a81630e01070e2b48567159d038e03a8af900ea26bc57a897501c2038c34e8aee82970d54b4d40e38f6a0884bd181f707aa0f5c1ec80e315c21534a7985350346083c3cf872f09ea5e3456940e38f6a0884bd181f707aa0f642b38733034e080cb2e88e5149e1b3cb4640e1819a2ab203ac14b01c6099c070807503860aec26e805b0a8e1ee4113857511a221640e0856507920754573894314560ea421d810f02260c5c26c8a67072e53eca3381a50c1619e414781410fc6032c4b8431780b6151c3dc82270aea235448a885310160c5c525847daa9e63b413996a6862f0d6417f83168877016c2a387b9044e15d4469881511aa202c1ea83d908f6299c23e81752792051421d447d86860d3cc888a4a88f70e5c9cb41d580b6151c3dc82270aea234c40a83d307aa0f5c1ec940b0a9a1334a798535021e068c102820f0f3e1e540ea84f5072e29941e383432791070e02d85470f72089c2ba88d3102a0f4c1eb83d92d7a0d54573940b0a9a29c4c0984cc80eb016c2a387b9044e15d446e887300ea51ec26e407587660aec03a810f2722069c23d847d0386032c0668a2088fb0d6418e41c3844e016c2a387b90aea23742b298c309c6070a23dc3b30576255402d85470f72089c2ba88dd0aca0ea438192b33186051c1ea83d9295110c602d82270aea23742b283d507b24accc61814712c6295203ac05b0a8e1ee4113857511a620547ae82bb00ea28dc4c081c5a8da2bea03ac05b0a8e1ee4113857511a62054bda839f1eba0aec0d3873311aa202c2188075038a05141a78174838b138c02d8a93142e032c0e1d2b3028e071203ac7b90a8e069c02d82270aea234c40a8f5d05761ccc21881d30152234445e9319011614b447b88d5115e202c1e483d507b20c7caa081c3028e5ac423d847d02e601d406e92b307521e4449f8a332c8a4fd43ef977f0ba2181c41141c395ae51b40e1443192fa016c3dc857511b215941ea83d912aa0ea432996228297016c07182670a8e1ee4113857511a6205407089bb086226ac0a5894888630f4c1eb83d9281615344cc84cd059b0e5c0d2810f03a9052e02d85470f72089c2ba88d3102a234445e8733034e4c64426852d059a02a4053814b1eba0aec4c8946d136d052e49d805b0a8e1ee4113857511a623dc0e083c901e2072408d860b0ec24b743fe88010d32181c45088270fa223bc24186cd02960fd4a5b92cc859b151c02d87b92aa2) (ReplayFast.packedGroup 6 0x92c50e8249048a0d0c189812d0272263cc44834705ef526450a428d84aa28e434b824b143a0be451482f705190be61258a1d1462095451c86970f8a016c50c87350c161d7c17bc92b10e651ea146c5452961093612482471ffd092e12589eb049a28e412ac2470c8e0b22126c69d049627ac12689c114621edc2cc860314321cd4145875d124e639c4c789530452095419d8a15309228d426e84ff14590a2e123862701820b3a12ac33b142a639c1a5898e849b180c50c8735049627ac34e82470592254c3138a2d258a28c2125d8e7131e0cec50a869d0c0628644a0834b0d9a0d9c34e86550d3a091c8c6824b049a25043018a190d3a0cec50a828d05161b4c38082f905ee0952380c24923491b4e34e8245228d1b361248245048e43c4905919b0d9a456a19dc3590492091419cc33b06721e5ca0446cd851a0a2c17c82f7049a092c12a469d8d3a0d944c78367146a180c50c8249003e091c00b8953010e28c4c56807f0bf2402c1b8901e8d3b180c50c8249062a0c4c34d8a39072e2704c24813931111a6e3629033295661f22ccc2490d2e0c541a185990d2e092418d836706ca0d640878a15131e051451a86031432007c123801712a6021c03f817110122144b598371201105c6114807f02e116662cc89c10d2e1a46124831b0272288a2ccc599131e007c00b8953010e4ed232aca35146262b42fc91048b331664a558a388b331a5c124859906ce0c52321c1330631166634b8249144616644c7813306ca0c62305c5471459166651a835704920c5418d85991459180e12482470b470e0c10299310709167e113854711ba51c202dc1bd00b516662a38227021e091c2cc88dd0b3e2874b4c8871103211ec7ae8a192c6628a22cfc22706ce0d9451a92f3131d1666113887310225a6c50e835906ce0d9450a8a35131e051427f81748b2309241238ff28abb28f4a0b89c48a5717e421844f58f8e55e2271c79f0f2e51e41c344e18f7e579226ec6d1028a202c429891502ea5acc38084d9821e558a26bc5e126dd121600c85150d6e1e7cc1e8f3888770e1c1c186211f4d10c6119865100410fce285983087b31c2c38a87b087af16ec2d690e8857700fc15d43d58f4a1e64391435f8dba17b215dd64d07c50a3e3dd9643076d03e6c06939c81c3089c112822316c5016e12482470e920e2a010c7c5280100661eb805b01c2137411980211526006428a828e81c30ecc02d80211526006428a851b17de64244b5807f01c100861af80190a2a25ac1af80190a2a0f5415d802100b60f5c07c8a2487af0d7c00c851515810f561af80190a360f541ec89ae87ab00641af851504562b04147c021051e016cc4a435f8032016c541828f237a0da49bc40e180420a3c02d822902f2203440587f511aa03a4b5780e0804325f401083d50b3209941af93790032146c212805b2ff90d7e1f9801900b62a0c28d835f07ae0a3c56b8aef136e1b5c0a686432a760aec4048a3310a260ca1f9c3d514a50f5e00c805b00e62a0c28d83d687b30a3c02d948487af26dc03f897c87ab00641ae8aef07ae0f544db822b051e016c3e3897d2e424bac1de43d7803213743e682bb2746502406a43d580320d8c147805b0a3646f21e9c45f03cd0a3e147805b0032146ca65428f851e016c4d78949136e60fc11887c311ae23f44d081f70ca253621afd91900310bf63e48724851f0d0c147835109b90a3e00c87cd078107de0668b7483ab451480041c3919e512c49741438f421dda06ac6e1067d006606a801913aa03540fb80190abe484a06ac1c30032298c1ec83d7281603540a181d507460a3c3df801900b62af4c84972b320625aa06ac3d907ae502c0a1828f0f7e075400c805b05760bf455e9909144a5cac06a8aa4862f11743ba428f80322b020eac1f7051e157c0e081d4851f07dcc3f828f0286006402d8abd13aa0ae4560428f83ee61fc0a1801911ba21cc14782fd157a25ac4ea89a51582640cb9f8a45062e62fc26e431784720d7c1e1428f80320a3c00c89a4851f527455c41f780322a9400c8ac100b6050c56683d907ae070c531940b157a150414785670f6a234439981f705fa23843288ac885fb0e8c1d49456851f1efc2b842678f3e1dda0e1c1c304ce00644ea41c38386099c0eac0192425070e29f814303aa1ed439a83a50032016c2aa81c303ee2b045228565154a0bf443888e50cb6289415d8391051d070e0a181d50f6a1cd41d2801900b60f541ec9541038607dc5608aa505fa21c4472865b144a0aec1c8835311890bf646c857083ab075400c8acc851f0d2446242678032075456681c10032647400c8267044e2b02133ca0b00322a940fb81430f6a099c51282bb051e194400c8ac8851f0e5c3da8735034a0e944759707103621cc430869b03ae11ecb4d92ed29f5099e39a83a500b6196c47288d90aea2b020ead87f03a907de0a1801907aa0f6413341d580322b2400c8abd00322b04bbe81d503ed099e36786d131f907de00c896a83ab1cdc2b383a50286006402d983f11a207dc36781d483ef016cc1f88d10ace050c00c83d507b22ae4aa08a450da2075694088e082c71b4cad24143959600660b18af502c6050c15d8a371302016c00c8a0f01f22bea00cc019038b1564323993a8287058c4c082671376006418b8ae700b6168c2c8859f0b32)))) (q (q (ReplayFast.packedGroup 6 0x914123838507061e7cb5a424d849a09140e398ad20310cee0608237293d0c8e31380a5059d093600f8017049a021a179c9c90156256a126ced9064507de00f8245002e4eac86d9147010e07461359010829b05340e881f70de22a420fbc1f703a205345558247049a56344b9864b15da08bca6f927b2fe109360fb814d1556280c4b9822f15da1944a6f97f1014a09320fbc14d03a20ee4534876f15220e341c8838f14062bdc17989dc829b05342c9833b06d607dc2f797a7029a257c53c87e9152d07de1229019029a164c19d836b048a01cc21190c72be2257c53c823103ee1f0c54b436b803e091400b859f010e108c212836b218e43d22cfc82108424054872824504d6453a19dc1d10de20cea0e3d849038d0cee0e883b90b2605342cf87c72f0623744398249048a4b9c47f834306a252645288993062604b419d459f83a20ee40a6856512be29e452d8231019a0e9454b87c3307e194446888d728b622643fa88fd321e19f22ccc5f90cdd164e0a68245315a208421197fc86eb08c403f81f6864709241b294ab0bae62d20e3c24906ce3b6418983150d7e61f20a6c76f06460dd40a6859303a20ee42cc8a6d038e0e3c4f04593829a26cc1ba87c7029a25e45578527819a0bda291c5a50492164c2d082450b3611fc291835b06ba26b2291c249048a11fc2d285930b42166c7f4949913590dd654b814d864605341ba895f102229e21bac01f002e021c0e883b9048a08cc1ba859f0ca2563480c87a50bde54040108351068a264a1bac1d104660ee41248245048e148c1ba80c105e60b3c313845d0e6249dc9398351068a51d44c9452387721d3c4ad82f30722260a0a6c1d106460ee40a6895f0e9e256c1c681c7129d05360e8832309ee0914123814d0a461d6c29385ef084a1954b23823505d60d0c9f0452383a20ee4291877c8eb71f0c122922127aa1d72293c1d10772148e0e38375a7ba1d6c32380a52e99071e12380c1059e1174c11414d8f8607441dc8a7914b6071c0a683ef080a103c7b0889f11321fe447c956f308e0294313881a829b194411887c309ee053454e93ed00e6148c540414d874a033411884f70aca007c122859b302a210451f8a85029a1b5c54083e7269201cc98887f10fc60dd447043238aca0914191879304621dbc53c80cd152e1f0c3288811038e2084039840f27da4c4454e87f10fea6054420889911ae28fc5429423279e0e9c0a686d7085614fc3f188e10a4e068c397853b1515071e54b86510f8603341188565048a17bcc56840d0f6639e43379815014a14fc47c8a3f074e2104542814d15021f8c0d181c70f062732420c15530b120861229018903729e432887c3019a08c427b801f004a16842cd9349085205541f792fd24ce17e429f8a9d08d61b7c22095071501204632887c3019a13dc00f8017010e267496987f10fee2a0444c890107ce3d84645866e9003091c93747b38f8619449f5956e8f270c8c4af876f83a21bc612282472b1a0bac3cc93588d0317bc337467d81d2092412282470ca23d84c239423283a19bc1e685ef0b5217c413990bb217e090433e868111c10c8e3e3823303a20914123958d05d61e9432587a1018a084410a9501281e21c443787f711fa0c8c07480730de22abc52883450edd1bc6122866f0bde4062191c1d12b1a1e94a808247048a0bac10880c50f42192c27b896512f20c8c4ab438b85921184bcb43238492091c1c5895b04661bc44c1832312961e4c3d9894f0c625fc23d9c0c12e991e4e313845d088e54f429d896e8de30924123838b12b60e8c3e1940f10e221a4437889d11fa11d4337842b0de25b6c4b7478b91960f72378c5ef0aca1cdc47089690d961bc4c4d897e8efb0ee42cf43238e6a08cc1d38565034a51cc2a388d1280a21643f1832306f50bce12282470abe5e4c06082f28edf1f1c1d188c5280a57c4438853f09ee227423b847507de10ac279853b15aa2b8c36b814d0a4d0c9e1bc8325064e4daa3b1c6cb06811d7606695788eb71f0c12482450eba0e3c4e880cd2ade0bdc3fa875b130d1d763e18249048a297c066956f05ee1fd44cb875b90de4b9c19d83431fd11d3e4af895b071e252a398c7310e9e29e432893f50a7e5e44540474f92060e443288ab48e63297c52d87258ca2240a381c54729711b4e8b1922504da43e2366c23327e91a761c889f08d2308ac1a880208cab0ee430589f3139a0e4c52d460b8c1626fc1c789f08c170e341cc89c88c0727cc550839514b5167e4fb838d14bd16665048a97071a29b22aec3530bf200821dcc249048e0e0c1c282110f4260a219dc3450ab90c66117881285f30e44c1242f786a26102146c12d2dbd092e2ad81392e29074612581d113d60a2e123825508c249ba12ac2472a3d092e0e889eb049628741c6839b1432164451c424d8c4e5d320e8c24d04aa0744c2f89c083a309542c88a19049a092c50e8a310f8a092411281a5071e0c6c18a810f06860ee4438881903a20294bcb4255947209544e0828d04962874112969910e60a2a146c24d04962874124824506860c64146898f06aa0d1c17b8a34851b04cc511428b8b3e28b212ac691049b092c50e825514720a2c1ce83911382093450c428b9462095451c8697049628743e2828d1382093450c828b0e6a1d74495887305f2247c117895285f3) (q (ReplayFast.packedGroup 6 0x60aa3a7c01929411cee00c983c8e6300649fd47018032613a378c019288d1a7600c97bc8d3700647e4467d8032534232ac0192aa9184600c952682430064090460b80324b8a301c019269d053e00c814e8baf00646a845a780324ada2d0c0191245167e00c93208b27006439d41578032055a297c019251514ae00c928c8057006401544f58032169a26dc1470f8e64da264d19704da44e2234c67924d9115641f92f088a3142c39344378bf260da1dbc51509910956113825485f31eec17c43b586a614aa1c5c65309b50de601d83de86ef01cc7df437386ba64021b5c7c72f050c9e7cd8eae864b1cf4b6d4323807258aa179c5bb2fc90b6611998a285af08bcbd842d58f8e601206bc01905a6053406b40578ace015a144c3a72cb90a1e113938684ab1ee4a5f414184860502126c34315a1071e11092f2804b1e7c1a0401783aa42f486c826f1fe9001e0128007279a091c1c580170e0209340e3814d075209241228247129e28244f980cb0ca608bc3e29415231a451c785886906ee0de43f1832711c204fc3b189ee849b071c00b814d048e524a0e3c0170492091c0038ff3029a256c1db89f114da093452d90db24de09548c6822f0c4e119c22a8289050e204c8e384372391016e82982b12071005e0128007279a005a00fc12f302d005e02d81c7003e091400b8ad920320654043428b89fe594409ec34f09ba235202dc13d00b6001c0e38249048e3fcc0a6801f048a005c1458a5b08a2094c56c90192f9a28fa145c0070492091c7f9824505aa0a2c29197fc85ab092412380071fe6053416a8a6912b6032c98542d5829a094c228428b829a09145268a3d12ae1144065827127aa13d209ec007038e09241238ff3029a0914536845104a65ff42918a5080b7001c0e38249048e3fcc09e805b14da092412391af06e2465a09ec1c7004a092412380071fe604b4189835b235e465c1b8813c80b7071c02d41f78dbe435202dc00708d209241238ff3235e465c8fc83710a46296c51e8997068e016a0e3c0250492001c0a685ef315a1ae418d8315027204b41a1835d08d22b1402d8a9112be4a6451f405b80b6053209ec14d14d2256c53692991479016e32980208053503c98482e2804b009400386472fce00960148249048e001c7f9814d048a00944f889bf14060694113813d0e02451c1bc82d705aa071c4f7805b13e61f2c0fb41c784a6053209ec565137e089c1248247000e3fcc4f881a5029a0ea4305837106e627cca5581c7131628343df84ff027a0d0c1ac89ef0da213743fd82d911c504f60038249062a1a6c189405b8aca05341d48249048a1f1ca07887110d2080c19188e0804b00a4012801705160ac415b80c3207100a60038025002e016c17987cb27560edc06189bf000e00a41238017231a414c0e781c9232a423c2ac813c85e7016c1248247000e3fcc1db89f30c16463202dc05b055e092412380071fe6009400b80c305e6414a02dc2af048e05340128017018640fc02d89dd1296278432987c329464cba02dc39304a9001e02d84611002001a02dc05b04aa001a02dc05b000e0abc1268249048e0e6c1cf86031ffe273202dc983000e05341268aa1048e016cc078a7280b70934550822f029a032c00382af075209240128245048e005c02d838306d606c457481a314ae030c4f38567073202ac827906f06420c94b0683b4876f091c1c54007849a0534124801f048e005c00383b714b614bc2288253147e167c1b890cf04d609a42c990088b3f092400f8247002e435c13495670b275f34ac1445184920914123913906e2450a1dbc007049a164c50889f1129e11443dd822f304a3c2c1db4593849a5e5c29780c127b914be122914721b65fdc1358425202111a6b938a91045a2672228c69d13e50ee60d985510f050ede4388869029a0ea41248245048e451c8c691a504a60b5c16a837713de564410183238d965cba003c14d0492091c02d838507060dac39781a303620c8c52b8ae913ce094c00383b70a5e150c57b43b7829a230c42193ef1569001e191836b14ae0dbc0a68253049a2a841248245048e627c003914686470924123838303620dac1b7824d029a091419183b704a60ee44e6845108d2627c003d0bd2272450c99e8611011e584c41c8835211a212c4148311000e455a234c14d04a60914234844900b60dbc2d2824900520914123917d218a44f48ac87590eaa16d4304917b22fe095cbaa917888d311548a544518492091c1c181b107720b1c4df4007800e24221dcc14d049a0924123838303620c8c1b583b704a6016c1ce89f3151615141dc82c7048a1144234915088a30dbc1228247219645048c2845322fa4cf441a882908ca581c8bb43b9849a0e744f982472bf5095e34195b704ad0ede51f839d13890c8e126814d0646094c1db43238492091c1c181b1070a1cbc1b5805b147e27bc52489c5044a1514ac7832328c50ede126836f00b6092412383830362091489d81a3029a0ee44e689d90f760d141db887110d2219c98393ef08a224cca0f44518a8227721dcc2452182091c89d836f077245c42c9916d08a2118c8b49167267a4c94b03459380b6151c2a28ade87730914126836f00b6092412383850e5e0e0c0d8913b218257ec4f989ff137e0d142a282252b1e0a3ca3080390b7261549a5436b8492) (ReplayFast.packedGroup 6 0x25b44d089a492db09a47674005835614fc26284c70fa621dc0028f8b2c163b3a002c7d310ee2224452830f07de26b44b68f3f1e8a0f741ef857f000a120a4d6c889114a3d544d2c2691d95267624d8f0692ff58e418784c492eb177c201496b89a62684aeb95a28437126c0d5879b0f4e5c5a0b4c21b04320834109816892bf16fc0d5853f0b1e17044af449b92d625fc4ad849b04a206ac29f83e712ea133c08f86c71fdd25d60d583e712b6126c29f810f0622257c4ba858f1fde3aaa4bfc96b0e9626944ad81ab0a7e1e6c3d386ed0d7e1c8c1f385ff12be19cc2ce897508c21924157899c92d7126c12881ab12d6043c4d6496b9d1a26cc29f81ab12d626944ad87a3042615b4188813302720c2c5d183871b1225fc41f89b71fa63e2c7a397e1132520fe3cd883e936f15bc63384fb19360e3c6db49b3934a26cc188830b1ef23cec2dc8993121621fcb04897f1ecd26ce24d8251035626b64d6811f0d8e1afc7f749ad92b606ac29f856f0ada5d6418d49a5835626941f38ec092eb14fc4ba8ef8934b26944ad81ab0a7e0f6c4af86731db616dc1ee887d11ea1a943ab8ebc934b06ac29f83e7135a3b047c78b731d1203b44d249af8822589a4d6c95b093609440d5853f098a047c4d5c5bf0e323fba12bc37104ad256e211842112b63cb24d4c03f277d269e01f963a934b00fc43a8881100e3b4c08e49a189a64b6a4ced5cf1f2a39cc4cbc03924d9126e24d8425132d266621084ce932f3b7c758826b1c752656c2d800d3131264e2dc9682932304a401549818cee19e44c08eca931f103476249858ade15b47a596391f81260e352858325392606b2d8eb28937126c76f496992d23c0a4bfc3e70355218628a851706d91ebe0778f4c835726040d5811f09373cb41368eb082d33d6c72a81691d4106ae4c08219041a109443081ab0e320c34188849b0842066224dc9851302126c2b7851d11c6111c4b241ab930225fc35c856d03561e6c10683c72ff61ebc12887a704320cfc21289731c8609ac75c497386a63562430c97f0a7e1e8c3cd87788f5f10943d78e35130216fc4c18fee8f5f26044bf86b90f5e26042df8fef1dc609d475447af93021c644bf87a30f3614fc3bc83110f5e4ddc4308e8b1d5200f44c7968912e5263e018898f12e726042df8719061a25cc4c2811b100621f41ef8fef1dcd263e4c087190ade058428e8f24931732344c4cc8909f232424c3c2511f5209cc719498592fe14fc3d1879b08b21de24c1c9810d7225fa41bc683106d25fe0d5897f2cd526060d5853f0f461e6c4bf87772cd525fe0d5856d12fe58d4646497f8ada151c2a28df092fb0334328863126c925e6041802a92e715bc2b680ed093a3cc24b8c72711c525be27c8e0292db3d142698f40835714fc10682130ada07b4060896f12da06ac3c3ccf30a8233aa0d5c2130a7e08340f681eb018225bc4b6957712e225cc2a08b7d1bae03341188213041a07b4052879b31fe4c340d593a71b5a0dac46b87f5124106ae10998ff1826051c986820d03d6043c3d1856306863eac4b183870f0e36040d594da92e71e8c3cd82130ada37dc1cd83951b4a25e46bc4971ac7e15b47b7844908c23db47bb85211bee33ac3188df292db084c29f820d03da03042b6897119da25cc224896d1ed925ce4b789711bfa14fc106821303d61e8c1cd839512fa14844b98d7b2cce54aa4bec7a30f36084c2b68db91b0e25e69d3830b070d25c64b7853f041a084c0f5963f03da03047b789710892118477987591bf925c63cd856d19fa385c1cd87571b7225c47e249758ea61d5c7bb4973842614fc10681ed018233b40f5879b1eda1d5c1cd8fbb1b4e25c618893a692df14fc106821303da1e8c3cd84610ef125b62908df0906f0ac441b496b8f461e6cb704969ac723c7a4b3c13931f125967678f8b1e8e3ef485c8fae92c7051cac0495f899e2254262495b9f423ac24acc6770cf2255e7c3965b1e7d25562ac86b72725254e76e8f7304da3aea4a8d63117320e445cd494f8dae5b22271c35909c65ce419e87952811253631d86410e61252e009801b013a021c0c897fe9293010ca604947826662124a1c6bd0d5a13d24a0cbc309fe34c249fd677263d24f649d8c0509f22ffa49dc4fb28d124ce2ac88e2925716dc3a9966f264d24a6096819c924f1b7c39349238f8a55e20fac0c103e9248611880e6923f1f0c3374919891213ba3b9c6b70ee5243e215890987ce11aa47fc52f033123ae2de86488923124409384c691c7552c4dc406980da01a2462c5ff0bfa13d2461c7c3283122fe0de87492e1d22ae0de87492afa127c1c348a9815650fa451c7cb2dc1222e3a781e8804b5c4417f81570049065e11a819703cd2186128936d0bc2047a426c30f0679212e1ad94ba8aaf06cc2ab98fe907f08341e2463d8c7a0a74b0a84f4904302ec05a852a90371224a83854f25452046408957a9027069c9f396972d352046c4d86b7263a1a6c7a8480184624f62005c0010016046a3fdc88b07f5166e2cd85e10bbe01c401547f98e7a1dd23f4c50d25fd179e2569362895f1a24257935e8bc7178c2f34019803235b2354c0190d511e4e00c8d908c7b006431e4783803253d2075c01901d51aae00c86aa8efb0064c50474180321d023b7c01930f506de00c81b68ec70064c52475b8032))) (q (ReplayFast.packedGroup 6 0x15bc5c1808100e6001419044a981ea3e542d586f508222564351890b266e24143e9849b09ee02040028f27043208342b681610266132c74c819b08f2002c1a18365081e255c4d08f7d088a090c49a882711d23e042168dbc893703d427b8f9512b2020403980050f3615bc3d383171e5a1c8c2d586f50d4637ec6ea89070fae49e44d78321819a200207ac081084a03d218bc425010103d644d8f2d023e09b476040819c7603d413a80f50686001479387a3043215bc10682130f4e38cc18b819f1d9e05bc0408e89064213044718ebd13f20c3c1c383c997de304c1c88be28643020474483171c663b3c07a8343043208340cf80051e4e1e6c2b787a70e4e3b6c47189810df212fcbe58ec081030c5c7198ecf000a3c9c087808106423974b2d89b91db50c8671980f5062e3b3c0b780811d8200c40878ecb064203c49de826f0ffa15fc4b68f6a810338cc01883171d9e03d40b78343043208340cf80051e4e15bc4b88ecb0b9e1ff43ff87d311421f9445a826f010225b476d84bd18110c7e4c097ba862f26dc719827b01eb3ac407a8e3b084225a2150c005088a3c9a07acf251c763c1c150831701ea001479387a304321e6c2b7820d0ada238c0cc812d0622158476d827904d61dd43208f2d1fde3bd207acf07062e0f2407a83111e6d03d61508529000a3c9c3d1856f042603d460d816b1d123a9c362830d097a384474a83871d3220fc6c240f5854214a40028f2701ea126c18f8edb1d123b0472e830d02d6263a18fc7a304260c7c0b584fb1d4e3a64362830d2b9e387c74a8387072a362a18fc0051e4e1e8c10987af1cba1b141868c31133a0e1c18f8be881eb001407a8f2687933c1c18b80051e4e0f242e980f5895212f47e28edb09a603d22e9cf07062e0f2427e85d30a5213e40028f2709361bcc76d8e891d823974186898f9e623b2c4b6832126fe1ff42d687d3131e3cb2379c0051e4e1e8c10987af1cba1b141868c2b133a0e1c5f3831f872a09acae7831e8ba700147938e5706223f1476d84d30de50f2629480051e4e1e8c2b782130792305c0b589a506160c4425f81391ef20e1c76d8f95192e174c6c149a5800a3c9c3d1856f04263a2475386c5061a12f47068e95070e3a646c1883f872a573a1e4c4ff07ce14a40028f27107e126c4d28edb1cba0c3476583211d660f243fe49a5800a3c9c3d1879b0ade083410987af1cba1b141868c1d070e2f944ce8391078a2fc24cecf671ede3a542dd93bc8f5f3e5475384cb0b764dfcb2d87ae907f1e8c2b7821306160c4409c8f79070e3b6c7ca8ba117ca174e1c995ce8a5308641069724863f3e1c2698528862f1a5c78380051e4e1e8c3cd856d133a0c7c0968133062e158218fcf07133a0a8418589a5107e0db42b787a704320d049d2831f1e063c5c2e98f1e933b269434b82a1043215bc10681991339174e26985d293733acc7448ec102d663924d2c2a1134a00147938e570ade0864106819911c612a44dc816b1d1926e674698e51e252696b2d8f02930f163c300496984f23cb2150c7a30f36084c3d3835d12d21a5c4d287230ce6260433c86770bfa09ac4c38f451dda0924b0e8fb3118a00741508308930f15bc2b6965b09465f4477049698dda261c38c8edb082e25a24c3c79b0f4e3cb4391898700b12696376879b0f4e1a5c39184170d2e5f2c7608969806615bc2b68f37134a19e433b896892e30014793879b0ade1e9c72e84a912e126de2108f2c93670d4c63549ad9fde0d024d2cf1326663cda4d0c3cb079a3df24cec4df11c5226e00284571e4d1bce72f80f584d62aea079c3e711c502067118677000a158c612896d00aa4d3424183f90a06020437980f301ea0334118889a931f26844c7497f80460aaa4bacb13161e13e458b42a185420e224b6cecb09a630924afc72d04c900160028f2d1d6209dc4ce489591062284731449b893600fc01a8e2c89373a640188e46800b108400243219d9657ac744421b839a269a002c40d000906ae09c94d4800b086c0d583e70a7e15bc2b6897f000a267424d82190f4e0cf4762826904ea3ba426b8e4a843700144ce81ab07ce14fc2b7856d02ce03b400e81691efa3a744b68f9c82d315bc4ba4005933a06ac1f3849b0a7e08642b7820d0f4e15b4002965b067a22540cd8167003a05a44af8e991e7e05b410d83210d0e3b9a4afc1690ade06ac1f3853f0ada22540b380ed133a257c4b68e88843715bc5ec821b2e522f724b6c16d12cb00fcb0c495f82d215bc0d583e70a7e15b444a816701da086424d87a7000a596c19e899d0b7609a413a8aa31d16135c71641698ade06ac1f3853f0ada22540b380ed093608643d380052cb60cf44ce8f8b1d4200fc1ef8881100e046c0b484d729a5225600288950b2e1e9c24d879b1f1e1c9c4af8600909b1be49994005933a06ac1f3895f093614fc10c87a70ada1314002884d1d9e3bbc7c582450bc225944b684f508821a2c00d833d04c925b6b338efd0c323c247e84965835614fc26284c7061e2592426c1ab0a7e0f9c26384c5093608643d3884d035614fc1f384c7098a2674002896d061e135c4d28ecb1d823acc7198f55006a59924d2c9a504ea394a4d2c9a504ea391a4d2d60b10ee22847aa82751c7d25b60d583e71dda3aa4773830f2c163b8443b88a11ea900160d583e7000a) (q (ReplayFast.packedGroup 6 0x29820b4c1690c91265635c87758f921dd200ec01d0eb5264e108820903d5263e0f181dd01bd261628494f6930326041cd8399192526066d6839f18e125c604a94d5012a08740ef806b062d25b611a929a82d31cc40b449698322060c237495b8322060c06f4959aa36182e04c860a92af1d3c06f495581fe00aa4a5c7530eb247524a4c211042a043249dc3ad060a11bc01549338a5e4b22489d0ed20da4822483c8bb105d14e60db853891bf028c01548db8e8214d245dc037266e1fb4ae648b981de46a215ad0e7232a0ad490045d98a5613ba04fc8b70a01026e04f809b07e116268f2914f0bb2162245ac03d2bcd22964aa8168912b1d0429d47fd8c0e0f3c2d88677259e4b3208ec0f1039600dc44a87fd023916268fd91ef23d2453c8fb91fd047e16c430383cf0a4219dc46f8589112622944ca47eb806e1facb12489b820a00aa0dcc1b9036a00aa41fc3af02a6037a409d65125d660d2408c1230262035a3ffc35b2ee9138e17f84e28fcb1224ab447b180d6019c06f42fb807a4f2c43e88f510ee211c07786790f4e264c48982fa8f5f018402f821c8f4f16ec9d747a391b64cd49e5479b83b2037a3b4c52b026e3f6200cc6b300311c3e04e80de8def1cd41cb98968de708dc9db46efa1da1a3e9038279203916862de85a130351a36207842309e501a606682310fea23f4a70891e800b00140344685800a530230bc0051291178e00285e28c1700144a545d3800a20421ecc00507b1173e00286168b3f0014c79456f800a63da2b6c0050ed1158e002870e8a530014ba144bf800a1a3a254c0052f6d126e002985088df0014ba4446d800a1a32208c0050d090ff6002985687e3001495d433d800a4c4a18fc0052a590c5e002860a820b001408242a1800a4e2a10ec005258d0866002936c84270014953420d800a4c720b4c0050b3d047e00292a881fb001407e40f5800a1ec206fc005043902067dc97c680bb08d47ec819a80af001412287650ed618ec9b684f480174d843644005801602044ad84251e5a015c7de800500ba325408f405d80ba3f4a002c0051e4e037c22f8e7c80bb01742d693c3110221f440388f502d1015e040800b12b610947968e2900ba01cc0028f270ade15b423c8e5d1cae596c7e98ea11e8e00fc9e180f50cf221dc440887d2f76211c40388f50dee015cad488db2a6e05141108e0525aa05e20b4c05d007e043c1ed80051e4e15b423c92b92006132c7a440f580ba00147938e5d2cb63f4cc728f468017020421280051e4e117c07a800b09a6001479381691d1a037c72b8e7a82d3017407a800b09a6083479693c310fa23d40b482131db61bd418f421380ba4f0c4408831257e3cdc02e80f5278621f447a800b09a6001479395c308ba2612106cf2d000a3c9c72e811f04da3b2a0b4c0051e4e39ec72e965b1d0e570c73640f5862e02042078f2d183e09b4762400b81ea002c1508f1c82cb018ca1440f589ee00143cd856f0f4e376c07a8dcd0d7e1c9c1a18367126a365a07ac56f1bb613dc0028219041a377407a87bf1b9a2dac0998231033615dc1b288dd1b2e052e43998be80170014793856f0ac615b4237846d02d2002c47189330ab6052c19087b907460594a3988d111ba21641f88c1b182a1ccc10982190ade1e9c19e82f505fe53ec5f243f1844e08642b785630f4e15b427f8e07034e630c6ae833d05ea0bfca7d8d848747326427f8ba08643384427f8c1c82cb0d0c2b785630ada1ee4a3988d111ba21ccb4d8165183630545f8873306b2084e7788bd682cb089c2b785630ada13fc7038db5034e0d64c618d5c8297001410c856f0ac61e9c2b68e0b182e38147068c970e661ed40d382210512356c0b2833d06860d646d883a302960e74a2f88690dde23820b2c2210ade15b470281a7000a158c17a82ff1b060e94a6e94fb02ca5b6202cc39d2809002e0b0805d07de13dc1ed8081084a3cb420885ad07ba21dc440887d0fa6201c45b92db07fa141402c8edf0016389c37a8e251d4d05a627b83f102d213dc040879b0ade1e9c1908c091bd208b425f856f1bd2001479387a3041a084c2b686970d7215846f798492ae21ee43998da311a623dc3af839b072233a46bb80c1311e4eda190c0810f361e9c19043f189ee02043cd856f0f4e15b46f383218d7e12fa0b4c0051e4e086410687a70ada554cc4183690ac204b40cd40f58ade12a46ed405d913601744ad8f8a80bb03d47ca895901020c8402e816101060fc47be81691e5a16ac37a86a330f2141a1f8c05d02c20c8407a84f71f2a25643cd87a707e2141c45d88b5100e241c350988102c2126c27b8005043215bc106856d1c16385409984d31d32066c1a183650232204c6e143f181ea3e5404086f5084a3cb202ec32101ea13dc7ca8959010201cc3cd856f0f4e0fc46ed8c0109fa378c393872306ba0d9c1a185ef0826378426b8d9b1efa3b9c3e2822b077a01744368889106623d414085b90d450fc619080f509ee3e544ac8081000a3c9c3cd87a70ada10942078f2d0e463df42d586f515e20fc470a842d088a3e021f8c3cd0d462414485882711720fc4280432181ea13dc040879b0f4e0c8425fc4250e450c860408425064112a62b7893c864303d47ca89590ade3cb42d586f50d46241c3eb89af09520c8449d8c04864303d47ca8f2d0dea) (ReplayFast.packedGroup 6 0xc6c29883030a46238a5b9c00713a65964548c087008e2aa24fad33321d903ae1b683af01d627d454886b100ae5ff2548c5c306da0ebc3e786490b9e0cccbfe49f581d627d2543d0e520ca0af48e64a2fa1ca41948e682bd155127d65b990e520ca47f48e6919300b600e41918aa9105e118c3f68ea523ed148e18d83012ed903ae1b68523075e03ac31d89f50c822bd4517876b0eca1b1435880f511c649fc98f4a2f86da2dccbec805b0a622ed2075c36d075e1f3c07585c30c9214942e7805b0dd62ed2075c36d148a2b942918b7300b629cc5da96a500ca4ad4375815f049603ac5568a8f2fb228bc5438a9096e72b941b683af12b23bac17f831b008a2bd404387a52a1d2bfeb2f8d0a948b10245224afd8f761d7257ad39515e9161686e91a70b0a476257dd1292b9e493a57cc5ad15f1244648892932b8d2be67b183e295ef0acc8ef826d22910ace15995ce95eb2b9402280870de20c2cb2c4af1840e079a4b8d5d112e11ebe00d87ae80af190402b496389f6258a454c39911511d8e00387628f4700fc3d144918aa212423c1d58d0f05169e00385a695972b2c7824a098f7a28223f2c22726051d163a287e48fff054c3ff49458f962512334c0070055086612882188b0f1ef433443d18b0e0f42366c6510d992bbe3de93f695db0e6482d4531ae6a4c7a120c3cf04810426084853095d708d4c164655ae161952574d1b52b9e4362483c4c921ba4184483824e8993573c4d380ef21ad0ace82682b30991213e4278aa883bb078c0ee861695cf0c0c1894ae580264d42571c13314cd2b6e5338aa8945328a48e64a85950a3362151cadb2dd60a8a06dc0db01bd2b8686e91e10582418256fd08121460b0481a4add976a5b94b524adb86b6195256bd5bb09952b568a4826921b925ce4b98d49069a36aa569c35b285d2b4626584cf0aa2128a567d76d11c52b361a98351179528f651e835106ae370a2f3c53d0bce2252378d70b0de11c9e1a38d548d531aa43934107820e037a565cedd04d23aba564c351068a2f52562cc7b069a315a24dc15529f21ea424d4ac19bfa35ec1c88da6957b0e0418d44f18a5613c255dd01722a209ac8734ab9898e04140b34ab7820a167a1d1c3a301e92a465488bae84ab0e5c12a4ab583aa43620e8d0db03a2451a547ca8f19b92acebe98ff493ff1cc44ff876501e92ac6840826d21192abe88095cf24592ab686d95cf238d29e653c8bae95534394ae791da954f1cfc7754aa5844a0ef2550c39719912a7e1c78cd2953b1cf407a4a9b86a2521254bd4851a0d2a4e3d0877895232ef41c88bac951f5b446844a8b87223332543c4ff19a12a1661e839d19f52a0e092813500552a060a3944894f32ef41ce8b9294eb4c1c9f74a6394c643c486082712209298e531827704d245ba539c36d263e2ed2533ccf114ce33b2538c131024600aa536cedd14da09bc1348e2e94df32e46708345198929b676e8e4104d63ad2535ca6b19c20d445dd4a6b86a60d5c5d74a6984a2098410ccedd0431299e27c8ce894cb11fcb3b9540927f24fc23f4a63a2b609b490b4a61800e07b40f780450e9d297e10780a302ad297618d93b70611296e810922304f243da52cc7b927bd295e6058c0d0a82304a52ac25317b1294e12993ee93cf0bfc4f34a5181025562208c4110d91126e24d985309e9293e8ae90f304da486a526c27104ee430a525c2692311292617992ac8807413481c41a18342404a036c06d02aa100a523c1570a5e0db2522d31f01e528b62c585970d91286650c91f6918f1004015439589fe231a07ec52f005603f40cd4393872628b4630839518f928fe31080f4947b30a45fa4a3ba366436415f91c29473399c79782c11d5d28de2869586946b463c8f04a33a1b64744518c279202128be17f8340945b0e341cd8c6c945725445d5439387320e7c1c98d72945347ec15f90e4856f3bdc1588eae80b7547c02d82bd056e433a511c2af2b66288a513d1b320ba0af486c4a259262436c82f82c123a5288e77b95231ccd28862d685a923c1287601f9080943716d4bea4a19af8a405a50bc9d3288528560a295c12a9d284e10a863905e12846206931e941f10342794693884206720acd37102b21a4a3a1c7470e862312506c33d25ed282e5e38d351a7d1c163de870494131efc3da8e1c940b16dc2dd97b9226d280e70c85470a82327a500c7a50f321c9a4ffc7310e4527f62a3978493f7173c32449f78e925a124fac6410c76274a4f9c509099d27c63d8825e93cb274c07a42ed87620bb4869806713c9007600d801c93df0254a8449ed8a22624a4f5c94307a927a63e483fc93cf0d6ca2149e5843209924f1c23b06da0cc406f49e193c2371200ec01100390e8ea4886e709e90c8627d83a306425e6c6c249e197f613ec6db49df97de368c27d8da693bb02f402749db845a2c2a151c2a309e927662ac846a93af08d40f449d59bf6380c2a38c9093a71ba437284f492eb2dfc4ba49d1836e14ea4e6c2ab0b3a0c224e5c2d3029a198432f86ab07a91c5e386871701e927263208168938f186c27a49c588465c52173c2d3029a0ec430d82e702d1270e04e8eea9383197c30195e1055526f604c80da937731e41c98d6e937308d40f349b78302062406f49af877e0f041049486934b26543cf82fc9343024c061499d8bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277c82a8ad904ee438c1a88ae1272a4ef484042ada63e0ab24d7c40f084a01cc492931f12ea382451e8ad904ee24f49ca903921ba4204066816d1352072c400499d92862802479c621157a0aaa36ec01d05a21b723adc73913291c364cb92048dbb1064212840f08461b7400e8a250db22ab43ad83670e1a1ab435f830d06224154c1896bb041e081cc4681e72fd51d6e00e8a25109e2ab436c86b50dba0d9c3768723132a1d6c022808700c260c482a8139150a2a3c27d8a788eb72f5c3ad858b105e23cc2c1824f253a43b2391c79f0f2a1c8a4cbd27121d5261e1f39054920f1b440a296a08dbb106436e48db95ca021c02f93b2917717e467846dd803a0b4436e475b90fe0f74830909b039222ea36ec4230dba0d6400e8a2515522bfc3ad9595084a17ac19085f92b9e32d45cc8cc48eb7007451296a52f1e2bfc003807315ca0c0c212840f0bd60fb456e85f90c062cfc6738d07188a1d6c0668045301a200236ec4230db9213e87595cf23c11b7600e8a251552103c53946d9aa8e2aa22f5d54d2f7d10262cb898686bf123c46d42ad959235241a58bee803b108c00e86d90d5a001c20486dd0bd6007415691130db21ab457280070812213c3c9835f272a565401395e2909f1024156801d22261ab41d884af06be096c52245eb803a1b643568007055a10243c985eb15b11b6600e82ad0db11bce3e489fe855b10241578459084a0ab418683110de512be0038792855b1094211801d07aa103c22c830315ca102415786ed2f7e0b1c30d884f008a0c2c043875b00c20ab4c18836f311a12bc25185858ce6162a257c58b095e1612427c409003a1bb41ae8423081e109416382af08b20f5418180070636162c3398309052a56541af87928de72f5c48346dd8bfa1e4a2c5c58b207243b4bf790dc8b17573c830899723c512beae793d288c73194649839118e110262128408889b45448ff826d21cd102622c801d0846103c2048ec90e5263d435c8525303e213c56c936f263e016c82a4409803a108c22c800708c61ae43e490d507aa10243d486dd089a186c4e4444d88ba1132231c30315ca001c00e836706ba103c2118459303e11749b7844d0c3656cc4ac8eeb128627ac3c182f1008a082410a811d276e60c4bfe97f713024152226caf72072433c86e90e700760f5c1f1888116ea5fda20ec58f0c9110261ae8063133a084c9b790d50b16606a190caf523bd098e92695cf224d03ae12697ad23821bd48e2401d81d600749a9985d04c64dd418e98df0625098e075801d077e081c10283c10f2a1e5c181842508461164346826308ba111c548426384c603ac00e83bf040a0f043cc879706062b940038045272a021c3c180652bc617b4b80879284c703ac00e840930ba098cc0f9771084611642078321109e238c910931f26dd102657283ab2a363bac4d784e31489098e075801d30ba607cbb88ad9081e111c211845d07ce0c0c003939500c64dbc131811d098e4c7c2e186b30032128c10888948643038c574411d88ba271200ec425003a2a9c37982af15ca0c0c00397bf08ba108c223840f155204740228311010e018402f83210ce64dc47048af50bf2573c5d689f4864319143c98bdd30a6578c47186710567128c262411d855e2f5cc0b80f9008e0c345bf4047ae2a0c8200ec6f301d62b94159861b0606001c2048047083a118c1f3808700c204741859375275a641c3cc801c823b0f9c2268be50f262f8c9b8831b01e612bc08e4be58b2e614c079935f02392f8e22686450f265bcc9b880f3023b41948f4909d23ee04748f74bdd8c060bc25ebcbad17ab418401b909a975b573c5b94aa78de60abc075835906064e5403184d72b2a4dbc043946b0b2e00b40238309120f5efc22e89068de703ac57282b306b20c0c003951b1dd62eb437986410f962a9cb8c97cf060e180a379cae51dd61bcc03985250b861174211971501f202cc62c8c8d2a6e32425d6c04506161d6c3cc87a12b352eae83490e9057a47425b9c03b20710ace07582c7000e0acc320863b0f96016c1e28207084611642078aa915ba2ed49c684f4856703ac16383592ee2607c9b7845d0846116402d8aa92f7e2ed4b528aff15ea2dccbc785f905660c446838d0f21ce5984aa44aa78f962b941098aa70f960c0c1d593952b2a601c109946b097e1d9418d4b9984a642f25c1d50f0cf9161683090dd007216125bfc9072f7d2dd63f78ea4920f2dd4ae785af20c2426c8ee81cb120d2dd681c908121ba439c0e584c896e707bc07c8c430bf2311257ad14904da437200ec01d2bc52b9e23f851c81d7108c21280ea952314ec0b3452394d62ba2075c45901d6148c4928a2715d1291618193952b2a4dbc189831d0b1616542cb830900ae6434324452395b20ebc5728007272a5f6457383130b86015c17f83370f9e173c27a864904b6578a075c42501d50c86bdf8c910bf2323a181c01526e503ae1b680eb000e0c8418185c3061a0b1c30d89d32cb20abc5484303800e03ac31f836d0c8a274c19082af15ca2bd45b997d905fe0c0caf184f50cc2103c2f6432181d60db4291830d058e191c00385c30c36274cb2c8283062229141578087002a2dd4471978f155a117422380f902ce19c46338a2b09fe0c825bad31f256a5b8cade452381d618fc322800706da274c57a8a452fb2) (ReplayFast.packedGroup 6 0x16fc206831d02724c7c27784890881229635f8a01143e1f34c2483fd156a2e4c5db88a51566151c5de4ab58696330427d8cbc95672edc5dc8bb11cf22c0a159c59d088a10f4159443b8e122804123861b08752a9e2e08fee81ff03fc3d5c7ab23792a3e2ad8139099d1a862f098d08997132c267854d2c71075612580d282d34a1c21440ff94a21a840b480ff0b7e3fbc0ea4a85869a2f6a0b4c6a103aa03fc35685bf02d2001c53685e109ea264493740ff8d4207545428315063a03fc02481690bc2175c4b8926e950b05a4512460f8c1e14124a2cc0f0c62304a389c16f02da3fb236dc991128507560ea8ab287871c4c35683c3023e0cf430f89428787091c31088c4854f406c7fa82c11fc505a623085bd0d4229b400381690b1a1024bb893771fde5c1436d85dd0ada0c7418a80ff00b60a9c4a283c32ed20c22153c92505fe0a9a0b4c5bd14da1c242fe800714da28040b4861b00b529f6169935c94e718ec27a4a5781de2592384c5bf0e121c4c35c89fa93f316fc30049bb918a264630f8621023d1d6e29e877c8d432944350875b14751a8651d85bd0d421494230805a8d43001c350496b82060c224a9c07f0452290a256c87d0dea027a220c4ef0d0e12b400d80d308822422491ce1f09fa383236dc6c50eca1dac1d188e28d4f088c58946a193f21b6c31d88c48aff1a9c2bf86a091b7611c97c8f60916b04ec4c8484f8a8255c440088d103f622f49f3475b8eb64dda3d7c20727191eae53e90148f3b1a2c301477da50e5a1cc1844efa56a4a1c27684ef0bd25a1a3adc5e115691c36c54825f2cee09840ae98528db332346d3838f1af51b1ebd883bd2ebe386a0d1c1a31ae20e5c6e5468d8d721c8c4ca441d8b3a10722e4d2552b9e44b2231c5c908c636b41cb8d688d0b1acc36386028b93118c1ce838f1b0116260a28d528a7b143c98f44db89f63362264c50f3061127666b893519d910ee2de85fd02d10c0e1ce8d74856f37f49868dee83c717e46bf41a398d631ea083c76b0eca248a06acbf109f22fe2032c20f15e100960db853c803b109421187ab01aa0abc00e81070832117c23081a3003a117c06a8419004a041c00e8043010e01940309831055e0c0c0ee86ed15520c84bfb81e3061a1ab49af95cf21be42f44b590d683c7573c84090ed21ce1d5c9ff41dd8d7e133a06ac02503ba108c06a41dd95ca0074c24950881ab041c56c802515ca0074a84804301aa08741a181dd03c60814043805f020e019403098310606001c039845b08c211242e4870d093a236cb80867126be2f7421d830d0eb6162436c8a8f13be5aa43188a57150a136c6f7421d8d7e092a0eec10715b20074021808700c2017c5729509063e041c9d98065004a60c40ee8f210f3a415415b895283bb0074021808700c2017c5729509063e041c9d98065004a60c418180df043a07740d9845b08c2059c24ed26f20aa2aa206ac01d0086021c083802500c20d7406a4107803a010c9c1402588320092081c103020d011eb9e89bb2fd9009600e8043010e00941d580470f5e0abc031845f08c2068c56c421b869635920d1c30b06225efc4278af52b9e435c87390ed0cf2252c5244047804a0074021808700c20c0c02383bf078208143cb87950846117c224868d0a76059c24e88e323de42748ed91cd23ee03c410d4047804a00740d182af08461a1422f846108922ab4427877d2b9e132484090e7061a0734023477da1ba426c8eb88b523b91326ae7908121ce0734264468588460eac00e8043010e017c03093ad046e07743cb80df15521a340d98ab911c5068e01283ab003a010c043805f00c601841818ae52a124eb411b81dd0f2e037c18f81b311b6108c230868d02ce49bc56d4025803a010c04381a3004a0074021808700c60184003830b06220db423f96592ae60ebc60887970f3e1ebc157877d0d0a4dd43c983ed2f7e2ab416489d3053a31a419085f92b9e31ac6b88c7b084643941cb89e08d0b010c0ec81df0d09009601287ab803a010c04381a380c62b62012c02503462a9c11d41a3804a0abc211801d0086021c032836d263e01840318c11075e017c181800700e6037c0d18a7308c2117c55497bf109e238c56789751c12199c3d586c502ce17e419097f7117e31ac69295cf18ce2fe4756950b210129ce00e80c1004b108c00e8043010e01941b6806315ca001ca84802508c2236c9378a7315512a9e060801c8f570bc41758bdd0f56634c1f64a9d8b86173c3b2864895234d6cc234a8f93be24d4542d6a916ee374453cc7c50eb929163e58a9c947b1534a8149ffa5ee1f2c3b2833c93eb2f5401f803b206905de0bb822d278d179630185e493d709b48ab446988d2450a4f2cbed09f6365a4b5c96b21c5272640581708e2f188430f8716938b0ebc37085ce935f1f243bb4923875e279246fc74f11bd1b76b5d88e28db332c466b8b3519de032c49145ebac72132a156c62107b1084e0208b72803b108c20c801c805b5a3cc58401d884a1b74156801d005a1f34c5d93450426488481e402d805a007436c402d803a1b7481e85eb05a21ad456c86fb00c64e54043802d138a0f8c440880704ee40e4840816d268e0462156c40f084a1b7400e86b5207a17ac36c89af1d921ca435682ad003a0b424e2c27721b90ab636c85eb207a1ad418182ad26be)) (q (ReplayFast.packedGroup 6 0x117422398e72f82238c36e938d041e081cc98853a85373094210829a856f1d0c1c3429b85361bb461287190c7e001c157858511890a6e3238c250b7a0abc2c687cf315a4cac9bb97050812177c2ee845d088e0adc51683112f1e3fac263829b09365f0407c8a5f25be128c07681a12b9e269c8404a5f98d62ab463381a3034213e41efd5cf07bd0a6e15b8c250c8e0c440279377145a5e3c18685dd265662b4157836d05365f04152c2a515590ade612864726ee177c2c685bd08ba5c1499598ad0f9e0adc24d82af3046457c5548aad157625be4b78bea8a630bc44089430856f191c61293770b1a16f422e85dd08125c1499585ef055e0db42988c8b056e5e3c3e782b715522ab457884c514be0a92645ca1306820c2c180804f0f0532263b28a0c95e35dac267490385b2240a2b6d8190ada457c07c8af0990b14542144c7f80fe290a63ecba5164a328c4a98c808b4f08c464299231951124e2d3849305d7035c1754c6d8a1253220e7c1cf155931ae85e95cf22912f1627c84ff17893196ae791de98c30abc188981718ad30962238c25058a0abc22e8b9918be084c1eb83e311021fbc1098aad2b9e4384741903898bf43748ef827920253176b3b901898b343b40edd5cf23c504860ed8bac816b02d405d812098af118c5564121846a048447f4c2588c20b1a60fd3632c7a165c44a40db8f620cc406d4bff80fe2f1a14dc29b17fd122e9c6848b0f25306e108820903cd05a680c835d02d1305e1ad8c1582d24062605c0d721a52e6687391ff04f2405a4f4d6770681073e0e7875713d12bde88291010dea442256ec25f26ba1cb200fc55b003d26b64d688fb9c1225d4605866b2f1223ec48088f910a61fdc98392d315b926b65cc8af72046098cae789ad208d302e605893d1c1225d473c80cd0cd624043fb92d309b6151c5cb94a51729302e50487b90f8638820a1c79902852d5eb2b831a84cf1e5c13341e1aae60db20edc1e103b6037a591cb5d16460e3c5ab45b98b7256fc1274c0997f230c41ce8ba898030cf49bb4bff82ae0d025f8c2f30b7216bc92d49ad8eae073c6558c55165632b4c1c8c5e9313274c4d6496f92de151c4c44b898f2e2e225f5cda7191a0e746fe4be786da4ad44714be5a206573c9174be38bf219aa5ebc5f925e12f560d9853695cf2b9c1b645878bf2161a5d6c01130e52b765e38add25ca2f625ccd02922e609ac88742b791c60adc5578af70eae098a5c4c79f0f4a0e8a5bfc72d04bd2dd6118946c94f331c46478b2314f231fa5b9c36900392bde89595cf24a527563cf87a50f520e8a366c9d51b5637ec6ff86cd1ba92bd61ad801c87bf0f7c43b88810fa61fbc96d9043222e3a0c88d4af19922323c62c8c4d30722c8a4b7cdef12de37f2571d77731d6128256ecd611a7e2e2497742b79a660adc5be8dfd3172380256dc2ff13ce1e7c1c2497f84ea09ec896470f8e1e065a25fcc8d01562dda1c0c621070225fc25f4acf8a3600a2564c01b1dd52b165628353068a317255ecb690a8e2c8255ad4e3092a13d2559cab3025a1c3a559c12d032d18d696186348e1f02ec05a852f26d1026604c870e954f0054af74a6d8c0e506a52fd2df094528ae05e80b70a5d06060c08a1f88de53524f4d04b2b9e41f21e9c3d303d5273e67194851a110e366848dc5071a36324a8d1d523a61d4c8e748a5845a0a2a3cec87d11ea4b023add5b5147e3d5a384cb31290a2cea36dc883139d1b5610a8a5e8d8308c41138b008b4300d40208ff689b7307461584f9186110ee35786c109e90b9ea278bef06ae36aa14ec29d07110ace05f804e854b319c15184ff03450a8e4a88a2b17f60e3c5f541a398d6068a12cc133033907560aa931f30a6099207fc2470db501be10493e0805329443d580ff03aa005c2f096cd033e08d4151801b01a601bc2ff82a505660964a8d805b00510ace2f0824526ba136c17386a0854b075407f80170bc201bc15196cd033e08d4069801b056609645128029a742067c11a8251033a4cec152830f143e0e240998cef19ae32c459a8ced2fd6032c3298028854b0dcc15242b383aa03fc15984170875136e50086ad0c0510ee0ce8ae9026632ec1a28cd68567005c07f85e105465b340cf823501a62892037c0ff002e1784b66819f046a0a8c069806f003606742c6932b0566096498f82a924fa2b8a159c01705462a9c2f081d501fe4cacb66819f046a034c5128a6f15d10a8e07f80170bc25b340cf8209048a0674343942905664e842ff82a30f3a2802151c6e10bc20914869813105450ace00b942901fe1784b66819f046a082499d819d03aa4cac55382b321a61e84937838902665fac55642b3802e178407f932b0d0e5b340cf8209033a25c4512840d263e2b8a0eaca5101fe08e40cf815125c21a1c00b40ff81fe2942094c6d50fc903fe09480ff082e2aa2094c2b30bfa04a42f780ff082e103400b82510b421d6c76e90550e1210ec5008ae90d4227a412581d502de1106bef8ff4856704a4995801683ab2edc5de8b930a8e2aca094c417025203fc5544129882e110455a80ff20aa005c35f8a01048a29b42ff85fd0dda17bc10e8ae9114a0c74094813b03aa162c33988c50566242429f8ab306a2136c66e41d583aa030c9349428956b11042fe840d0eb6005a220c58d01fe5a945da80171fde) (q (ReplayFast.packedGroup 6 0x2aa41c08c588b17108c2d384af85e6222c39484170dda0abc257867308c2162a257c5fd095d222e210851b13791fee151807f071d1dde10482151022066a24cc49906391d1ec05916a8e4b25fc81782771ff91be611a812b24ee1c94041819e80e301c40f79273024a237a152c24705490ac63db897c84af0ac412b46d593925bf210ec5150439097e033825e8c7b1b9c445429d8e8e0a722f3c3ab148916465118a38849309244aa458f848e271a034c65100d1161e34b8a4889bb0d3c26e43858e82179a0acc58f02b10de61e687fa86eb56cc4ac42a593825d12145c249127500660038018846f13f495241978b2218f20a1c1e72a6a065c0d789d48277118422c828b02760eac09b845d046e17b400382a50c821f2c1338143148a0f1407a82070b264e344718a8719d633b461d854323ed0a2e09d83ab026e117400384c515e20a9431d86410f96099c0a18a45078a11b414584a2854b04dc00e85ed005204ecc0f977106b2257c80c413b826e00742f680290686189c1ba81370bda007422e80292e2a0c2c1bc813b15e20db41d78237000e161c64a8447054a099c1c28a792a1e035c17889e311690e1602d86d518162ed44f484f2854b5dc4c0d8525144e0e1415245878b7a2f7211bc5ed003a04dc31386f9046e4eb49e687992ee210a422e92730b0e434c62e46f9803a00a41a1824b06eb0dd451745ed88b200742d3c645018a26b22c3d48b03da06bc77545239a1233f42a28c4086f3476c83291cd23fa47dc8d583790b6e1d5c33c966e87031be45744375acda5cc447d865117fa37444098dd485171ebc27a41cf81825bea0bbc1e1124a3f7c110807f167a2cecc918b32826f007409b83ab18d613dc313800708ba1054205842108c20dd4528834306b2073c32087cb0286099c52287770b2617b41288177144e0e0402d41779656148c07c810f02ed073e1ac8343039e289c0f0830b01f1073e5cc828b1656073c2d343758842105400e8c2483c3078463e86c10f7e15e41ba8ba732462e721bac7bf06ae161c59383751905148e6208b1b1726310c61c86c118fd05de5958523124a088450a81771982150c65f492596062ec45dc8b1f176d05de1108a15165e330403f87bf02ed0a2e0f08a0918fa1b042bc8587174e0a2c62d45a79a122ef45a096c7198d148e6208b1b17265b1c61a4137881604da0f0cca50b4e2ca209bc46118d6326c00e81370a3a2eacb99852306da0c2c0af954103c25f241f5845d17b9148e18a97dd07d6148c02d8eeb05fe24925d5c13718d60c741a1886189ee117464941379936007463586270a120f9c430810f096e2f141a1830b194e13dc2108a2716565d7c09b4a27944e322c5d54861863a0c6c430832d003a108480c4c9b85e6325a64cc2af15d1325e2118b58992b050cb894c9381f23234a428c7098d711845e2801d18d5322e13c8fe3057a4042635c45d082a10840f78c6186162f765138bf117562f7413c8fe3319640425f8d5cf18bd2f768e382bd20c1289e86d90dd21da439c86b87570cf22922492c925144d2f1600e8b5988422942597cb03165e285459f47258e9e07b209bc13719ca33743928d04826f52145d7896319b1049e09b812700552cae6228ce71a0e2cfc6858b1f8446648a4f1c09d13c529e630d971b28c9297e5d79485176d2976a9a8a5c94170e0407a49f59b5652146fd46c1845a1b02499c5970dca5c72387c0d70c06434a05dc2350e1e4e3c05d89328e1f08d4387938f2a6a2756042897893931e5c4ea49bd803a29424d6ca511fde005a481c2312db9226ebcf84ec91170ffc276438faf3a2c7c5ac838f1655198e6178ba7073a2fda30ac7c5077a0bdc43681fd139117661c78c8e8823101420a931e85e7116406241e1a6ee4cac0f0425f85ca097a082c1010bb10316062842502090aee4fa832108060f5c1f188810fde56ac058908f001a0aea086cbf105e644542d59110820b041406298e70039041608286150f5a0314323810d082200740c58191032a020c042845d08c2198c44584c7058e001c30589bd1135222e5b98a2c85d711840dac88b147904360628a0b0316191408280070c06104434580850d12020c3308647032a11742638af504ca060c3d682eb021a06d46304411818a001c50581910106065422e80850316133c230888b00e60d0c51e42eb800e00ac30582ea820b031421189ad1206118422e8645018a001c32382af302e2dcc52f82c7141605840c88083010a639c1ad87cf08221acc2638793020a17b43d4860b005603b43b7896506410416acb825f05ca041433e441188220eb462b4a5f818a11744d6981708c201cc1a1811d1416639c51ec0f914f1282e00e80c4935b03144d3c18b0039240e20780c491f759b448197308edf4204ae7909a8b0b131457884a2895712acade449ba62e404a1efd0ed22ae09ac80e43878ede53e214dc7990789031623080c48427282c1098bc51795084e5058d351a710316612829b17660e1c32398e7055e10849bb85df2f1e10242de970526560d642f7862708ba111cbe08abb04260c447f5804f098e031447d84d1155a31ac1ef81a0818b001c5ee87832b42031451e89751c122e8c969935b0cd5084e2678af102761e0c4d684d103a231ac0d0821307bd0e1e612842105360d9c612829b26564ddc20485df0bba) (ReplayFast.packedGroup 6 0xf9c00c45d3988225546218c451876192c4df8515163619b461e83e70ba6198432f89cb0d5617bc50096612c8a00643b945d39886311461d8515163619b461e87ad0f421e944df970312964f3c29f85d31a061d14244889a929708b44a549559882310c27f8b1b307e235c61c87f50c3a55ba340c7c327fa2bba336c4fb12a9187611880a5019a19b427f861d172519b611889592622033432596cf11a2226423b83ef0cda01fc5c9466d80e630ecb6788d711fa1efc28b864b07ce10a43408c428c3b1efc3d087990c961e944df84f9187a30ecc7897410e0e12241f7847724ce226468188f907ce5034336861d24fd2566066864b0f4a1fc43fa889911ae11dcb67965107de13e45c99741187919b632589d90c4e19b46214955845a60fc4a5c8d70fea252603f931118711dce3d087990a7e340c3b98c3a927711e4bbc47758e761dd2499d12128f51aa63e4894d0c761aa23b0c7bb0ec124963cc8a9291f710aca0142e585ca25c22b7c2470a5e0aac15480d70add23c62af81ee91d7105c00c48dfa35e403413c90d68667420485082791fd909861998260914b1efc452488ba0723f8c13c906890c3116400c47938ea615fc47892a08a771efc29d47318c420aa229dc7c31a1514a6303853a863f01942948065063d1cae54b8ce08e4b1d4c80146f9adfe337a36ac75712964822353d2010eaa480a311c623070519165508ce28c87299c66b8abf19d918fe51289c300b517b629f849c80a7014c94445e38116616a2d3ca052629163e3928a5a8b17001c2c989ae82070274081837f139915b6935856d24b616c492c456d8b5216ac92e453b8b6257ca291d09921b6471c3d391a4891714340aa819a87af53e4c8d84b327250ebe1349174875b556c8e143ab8b6e59ba1c3c79f0f2a2a72179c2f31bd90c2650d90eb0b5243a212bc60904ad0bce896826923050bae681852285775d7463d42b38cca5a8a0a1c2d9028508fe16c823f04522d8a12dc2210d4d036e003815701b60d0211fc2d902862fd210bc7b90af1082e5b08b630a822da20f0c9fd2ea106d618c8dd4831f0f5c86e85af23bd05de011848d09e1050e11889da811f0e6ca31401980322dcc00c81430e321c4438f808f000e1cecb7b408f8b7a1bb405d88eb083a27ec2928619138a0eb476e8f0f047e0f2c7998e371dee3c642db80532eb600d4047887710fa1f4447a80ed06125674780414380322dcc00c81430e3605a20a1c01906d200640a1835d003a30520a1c0190a2a11742308367003a0d0c630845d08c2096a08ecb39167615045a04019803204740bb818f0ed6050c0da8c890416085cb38414382ee04740c781430106062c0c880730ee20d0c362846114c228f20c7c0bb0032047422e8177000e0d6c8af81e10b7a16349bb932b081a10941c3970508c2177429882b306165f0453c818e85672bac2b641e1803205dc22e915f02860d0c00381b500e606440c58083010a0baa0dac17706b6006460a4177823a050c00c8007003a0db41d7813b0b861d943b586b1180210a42f18a72823b050c05d8019303e1184bb8845d02ee058408e85c3062214941ad80f900b6257c15d411d8286118422e81770686001c0f080730322062c0418085023a06d20f0c0bb2ee200640a1845d08c2305c0bbc7cf0176189c00e836d075e04ec2e195f7062214944fd978f00b61bac5da8176831f016c533414386ca02ec0a1818f003200741ac8c14831f0eac4ff977082870d9409d401988c2006209bd0e104f247aa00cc0190286117409b818f0a2e0d0c12d4137826e0db41d786c5061a1ac402b8ae6828700643e593ab026e1dc49e684f70c4e050a00cc0190176117420e981f0686078428b818f04b707bc43041e18176108c27b8627026e170c188858f03de016c0bb401983c202ec20e981f0846001c1b281370b861b2418683110b1e1294027801883c3108c21080bb303e0d64130901882870c440f040198b8600644a4870e81474cec03780a2818b020c47f40bb8c8e116405d8007018a096c31f82b305e6170c157848b0e621ab45d986030a76146c395877728de434c162814318ad14ee00380c505e6096c31f82b31379122e00380c504b618fc15982f30b861b2451685ed2dd62b649b789ac8177001c062825b0c7e0acc22c80ba85670acc1dfc6ad11890ace516937681770bcc06282b301760c3c1df949927424e5452843bf937a146c5bf8ad881770bcc15782b31766001c12d83bf004e122c28d80bb18ad122e17989bc877f26f428d98852b2a2b62159c25b05e603142e182af0d923d644998313056625cc57442b3a6a656141df9733040a5c0423095e284b7031435f82f30b861184223845d04b604cc00e89ac84b70b1cbc88007018a1acc3c983e70c7e162c35f82f30b860abc3138313098e042c245853b0c060a54add89d304b62e0c569801d056514ee00380f915d22ab44d68ac5003a274c4f38ad313660e3c0d18c6904a23124504958889170f041df8795040a081c29d848b2c71162e23080c5096a5e4428b86bf097613dc31381e181f20782265c25d0ca912be39a972c818b191c0624143846a04b40a14381974a54cc5d440c5895e001c2f6863f0c8a0e041f38517018a190c09984cb27361b521c0c4590b1612bc2f680c50c4e1174230831d2b0a0abc00386f90d9a)))) (q (q (ReplayFast.packedGroup 6 0x14404687d081a31b441d3814501de090c01f83cb10ba217c42d8853122a080c47388a72d4e03442e686650c0a0b6c32e497f88b607ba1c8cc870722318a3c9c5b10f2516260a385888a6314c41b6491bb186246cb53497da02205ac8e6494b981e2ff45f784311819240e11295fc90a31d542d889828f3719e41d5c3ab27950cc619889f0863f306c18f45cfa60e214497242e38ca60b8a2ccc7bd0b31164e27a85930b9e1de212bc5b504ad1cc607893a9258105662ce81588303252c0c0464b8456192a18bc94b062d08fe398943a8287050c11f425b844e096a061c0490186077c4a5879a8dbb08cc48146c7a5ce1b1a2d2c4f70db905662d281588e1f001c38742b7800e0ada4bcc94b143d041e2e1810692e316cc786928892a3155419d46bb8a5a1aecab246db8d6e60ea175c2eb1575184e32085930745158e0348cf30a8e33b21d7d1b323a209dc86d42ef81d24d6c48f40e7846251340734117875e4442006c03707c622044038613001a045a15ac563041a00a20ccc1ef033107a6399854114b106ae108820903d104de0f78068821b0bbc25d84b9084204344a581ab012602444db80950892145421184b7094e13dc230813714d6297c384807f088104de15a97c3146a5d3c1ee8279026e21dc86786db21c50bbe0d5894b0122108400d809508462d641ac82ef20311b565018e128d4f254436a86a692d30b54ac04959816e00aa4aac1e50ef5086e4aa821b186125561ab834d17bd253e22f877a92970c9c4d38aca9293119c00c492da1ce419c1609200923303bc465c1cd278102d600380b4918f0da446344af846a001c4dc953513aa4cfa0d6c235000e07ac0f7933f012606b40218978851f12bc14748c78a36227a458c27723bd227e11a819b041e0f4a44dc2350a3604b41b4819b10724eda0a7c51b000e053a027c3eb009d2156c488839800e28aa414ca4d149d20862db86a4901f05acad642bd857a0b0415f904e857b45c415e905084c30784c0142198f3e1e5c10c82608fd3529c49646a38cee1a8a3d6c0bb07ad1a3605282d087af1ae41fe89a481630f5c3464039a57e20bc3f68829110600e4303808b0872506c058851f1e9113b65c484ec842b082410a819a829f04bc0a798908f53072403447a1839a04620c0c18903011dd61ae98a68ee705ac4d4476792d22b923aed2af02311c1e3d886868d9b1084014466d8e6a0e5ca1545c5aa520dc441c886507410b5ea0882d680cb001c410806481cf039c490823e82ef1e040bb88c68ae70b641de44b18f2e267a1fec0070ee90fce05d82d0867b1db43b386b9067a18021ebc0070e7626521dbc64730c50ec610881ad0b350d7e39f8778842f232c1f141b5807200cc7f1417b8b8a00640bd419980b603e4034417b8c8205ec22e81990c4e170c2e285bd0e52085c0da42f39bda432417942178052561400e41b5805200748af86cc8333170c2de80ea82f7171400c80290b8616f4394845d02f6171400e80eb27c633c20bdd3530c8217142e185bd0c4e1ca40758a8f16f6380c6d58dff073606d20bad0d72ace450a0abc0b702ad01a661d817502f630dc62187c5163601a43ae8c3882eb05ec61b81751726207c1a98c4482f705d45c9819902f507ce09981dc833301a458d8c43188208c45218c3880d331040ba8b93187607cc03983b100d230f40cc9885188907ce0ba85171725066627c821680d3310c1af8c45163630e403483ef1ec2226447c8aee80d330ec1af8c4503321ea43758c3500d205d45c9850d00e6561c38387e9187219442b58155143e0e9c36587bd1232646c61f986b0962006462083d708d6311c681842b0e6607cc472406982ea2e4c2868b1b047230dc620834905ae21c4437889d18722c6c7b083ef07ce01a20cccc3b02ea2e4c286815500e62c6ca7c8c3907de3d8444f8873076206640ce823906860b5c61b43b1987605d40998b9286bf30ec0ba8b930a1a055458d83f306be1b7c1f78c472a0e30e461f8c431ec222644688ca118810d7e0ba8b930dbe620a10bcc43042e311458d82310d0230e210bc1751726207c61d4175988208b40ba8c470f72085c61b864b10e21fdc4a48b1a842f085c6228b1b00fe30e46208c4302ea311c3dc822d019a19446119311100213dc27d87f11a0630f461d889909121b7c23b83ef09d9085e6208217186a5b1c58d421782c200740ba8c47188617e462084ff06ae30ec3dc821711aa2454c218c3d0a120d64014421782ea311c620822d042d05d60ba8c4506ae31043df83b1045a15e446a8915188617e4382878d2c9d05d61d88c3b18820d7c4df87c90d6e121428a83fd1e4230d407a814506961b2c36f8c3d02ea21541958251076e083462180290f865b4a1dbc3b12ff905d60a2822d11b222c4407894f02ea11e408783b70a7e15ca1d8cc3b18820d7c4df84ff09f6311461e87c9090a1b7c1fe80f5186a0ec476e82531865192e1a883bc8c3b007480a45d3803a00a223ac36131510d7e620835f18722c6c066823112b21874073435f988a30ec61c85d317262c6c0668c4118861f0c32589bf0ee614fc33687a10bde176c2ff866f0f662404052889d08ea10ac1af869b12111e863cc87a506d25bc23b9c5d31726146c62087c3163608c432593292c8a51b42f789cb186519b62e98b9318821e943b98d03309a) (q (ReplayFast.packedGroup 6 0xc9c4c8460b864e27ea1c3c327070d180e19387168b9b0c9c55b45af864e2ae21d1c3270745167e19386f281fb0c9c07e456f864e27c22a2c32712d912a619387b089330c9c30b43d9864e0f62237c3270b3d11b619384a887e30c9c23743c3864e3b9219bc32725350c5e19383f0841b0c9c106411f864e047a07ac32701e9037e19380de855b541c24497f8800b0c9c0ec8a8303be0012123c6ad066d04260848247054b1024c434247848e02541528a7101062942084c327048e0f0c152830f27420424528825f00c6061418b42a5854a11a41898043012a0a94123868b010600ac19b830505590cde193824713750ab604a8043048e020c015810b054a146c15680732b0a02949a2846d0a72132c19b8c67071e3bfc6344337866e11b62b0845300490cde29c84cb239d0a961528a2d093216fc04a80bf14a20c4c084936f00c60cdc32a42ad81820a9604a969d012a0a94156950908da1b242048a50899739aca868df70a8e37c2236c095055a54242df8a50855b0a94afc8f57012a02f42b7830506250a961938095048e1af423682351456226c09682a503360ab4155446d82a60254a6b9509310a1c54385832708da187c51f446d864e1af43568095048e0aa43018a0b0625119e087831a875f151c113947326026332174c3272e0611b20b2c6b90a363ce202bc32700ad054e76c851b2dd64e84180981509960ebc2f0816508ce018c0a98363000e1ddc18e8a01026206141748c0a88cf0c9c00386bd128602144c8870e875f1b844f3815327420d8c17e851b0e520c3c2e683af07270e4c23344cb86c62b3a234c51b0339119e0348a9f0c89113632f899c880717a426543a1937a27545284375a1d20afc90242b5864e0ad2190c16b12e10c7e11096ac826f234c40a88d110b204dcc6642f18d621b0c27a42e9864e026407e42c5864e08d44ab40598a8e0162145d7db2b3909b628586df2a0d04deadc946681f3289407c813682371dac80d9011023609b480992e905160afc7fa428b9fda00fc1f188811062581c7fa426d84da1db480b901102363fb40e6876b203625fc03482c308b63f8a136c76d202e404408d8fed039a1f243cb83b70d8a09b420a901484db262c6488c8d09fe2e7c202974082370c443e486c3135902b608d800d063e43a4ba783a12b9e0c82006c3a12032007456c807302c20654bfe866502360a2c2018321031e006401b83e310f623bc43e88b711021fbc43b883504da022493e8997001a0a4431980ad019617e4400850685170c9c80c801d15b20a2c1908665031e1d9c02185448517119c1939019003a2b643b3811b032a269c164950908ca06b2136d13904da433a08dc28b2fd20424174828b0b56406400e8ad9032a5ff437a811b008619940b082f106424ffc4d487550382265c162871c85e304241749019003a2b640ca97fd05161bd408d866502c2119c4cb87550afe242c99b87a108ca1132145c1092032046c00e8ad9030606444d3828b240a5fdc33290e9007a042417482bf05434b64416882b11ea23bc428428b864e010cc69831b06fe0a84145411ba0320074332810905d20584201811b21d25fdc0e4875d0645046e3328403006e406400e8ad9032a5ff408482e902c21bd42d5831f0236265c1ba82f121ae567407795ae86eb2b6480c8af50806199400e8191134e0b4434a97f7144a29743d4431f90c22b62178c26d058211a2174d0ed13d6481a08dc665080600dc0849019003a2b640ca97fd02c20c24174811b240e47ccaa6891c823709b48ab811b22990ba687490ed21c6046e37a95ac82131994084803d0235042619381092fee406400e8ad90c1619940c889a721d20ba41ba951b05e2100c18f81c9126201a21bac32720322b6408490e905d2182c05d82d105e340640218665003a001c0b08083005603b41d0937f06410ba62d4837521d5046e193811b02125fdc80c8ad90c1609b417882e90c0a0dd605d837485e30abc15f951b24090ba680c824f105e21fc20c960b0641046e19381092fee406456c860b0cca42f48a9803d0b5e0ba4127882f266e046c077830d22850ba615782bf2a36455208dc665217a00f480c801d02c2046a084d019003a2b641b4901902120bc480c801d15b20654bfe844d06ca5fdc4d380070f4a1a14430840f124a53e40d6896e82130c9c56c830d20320074003875105d2256c1d086852032007456c81950cca0c840c78161081e04243a64751a0320bc617897f70832406400e86650642063c0b0937f135203b40e480d70086100a3a6d3bd11724dfa332d01915b2269c55890a08c1341840e491c68a8b001c0b080832cf200aa1d0c41920310a4e11a8762801b072c006400386e216d43ac86090742218c4328835105a0a4c001824e83af151439981a7044a21c4435881910ce23dca8881d7283e14b43b080f10c621faa32ec50b11590e0e14a838304221fa2302c5b50b5e48122e6c2351cc10f2e0658920864f3b74757826d1e520f2c20f83268b23147c7a143cb9cca02947878eaf0b22573a16dc7c515490a2607791b0848701fc38440518b6219e401883ab07ca5eec3a8874d10ee220443c880700a1080e27c916481a316cc465408d8eaa6002028c7a331ca088442395d3034a56a433c80ef048600fc1e5893901a20df4304882700a2246c2e6828880a3) (ReplayFast.packedGroup 6 0x10cc2078fa2886710941fcc009000239642068e4887ef0fdc2b485652c96582a100c5690aca080428143f78012000476a840d1d8508062b38569116622dc450887d2c021202004c00903cf00042078f148013027c0048e511c62582c43b88a101ee0c3c71e40098b5a15a42b2803507c621f445b850302de09e404f83111d6d00060008f2b2b921b5c00085351f221c14ae440018a6a00042018891110a12ea000c3ed0892080400087d310ee002444388930ad6159cc37857d08650026b3d8fb680030fb4224856b0ace15a40f383f907ee0024000857b07c621dc4418435084a3932382c8871126100e1f684610892100c7c946d7910e1f4c44988772c16080476b98672c163b1c22483ec8a6b116c1f6450188be0fb225dd5c90a023e42243c45b1d2d0fb62b385650ad6377c2b5856507da15346e843edb0e20fb424383db0ad6159417e8dd10a12131a1f6c3ed0aca15ac6e843edb0ea0fb404f84c1096612ec29a85370f3e083ca83987089db4a5c07b43ed8aca15ac6e88447013e12cc25d98710ad6159c2b28ddf15561d141f686d709d90fb604f85bf07d91b5e2b2856b30e2159c6ef843f1556100445a4683a5565712243ce69095a121c2dbcf7b082e10647d18e490a9309e4761450183ce109472244879e22110c20b8419090e221c44998651e35121eae481e71cb103de34180f7090d085e2d683e2813f085c04f82010a023a1479a8457088639fc4648e768a03116c10b4403b0ce3dfa10bc5010e16100c01a87050402112410b8fd70dae3ec210bcf350b6e0f8c43e88cd0402159c2b282170a921d5c7ba470b8a02027c100870b1e69100e280809f04023cd4201870b9ce23e4c7c688c908923dfa201c7170a0208042018fd71da2010436b870a8807100c38a8ecd084638c238ac2011e6a010410b8e5b08463f3a201c2011e6a1c5472d8ed70082100c2128fda8e2b3cd42db87148e2f3cd42db8501013e08047428e7f0e2b1e2cc34470b88923ec210bc5b7042d1c1679a85b7013e08047428e7f042f085cc3444af812e025425746e1806a00fc71546d7acfe619a280c09f08be39a217ec56b0aca1b5cc38409f85fa027c20a8f10813f0bf4100809f1f26105c20c8fdb1cb609e476b409f85fa15ac2b4809f0a023c4420b84191f46396402a83f9110e224cb1084431f691406202840d1f21027e17e809f095b1014788409f9e6a0bf479186f50ad615a42b2809f1ef6140445988832c42110c7cb409f9e461bd42b485652b92027c44442fd85fa1b8479a803b04021c142568fa48e0b16dc64e803b264e21dc43e87d3119a57247cb844530d23e7a17ec6e10076080417e842108463e8c7ed8e59264e4b440f342fd87b615ac2b385651bbe0bf4c3846e19e6a16dc64e803b0402103420593cb0dc221f47ed8fb5119a61a42228fd48dc33cd42db8c9d007608049e5840310fa3f3c7d688cd30d211147e342018176189c3c7856b0ace08043c28565088e11746ef8de130e22db467294e519022f5436bc4891ba112be77d98771efd100e2b48565080512b69e592d12b91100e25693ca85fb59846e841e78ad615a4c3040c5929a0bf2008c0110036031208ac03d022a093a0a8c22f304105364dc81af095d04ae003812b02fa0b1205ac12d3122054499f8235016a079a09bcd2d026e100c68b86d7189a347c69786e1168e0334696814d178601fc40046e18a8e191469946d78806345cc2481368c8b0d9cc2e459988f25e82201cd2d1a3e1f1c5a3814d0a4e2f0a0a6c13706d205320b2c40d0159053669781371db2345c3e2814d0176146c32280ad04a259dc3868165068a16646888085285a637420141659a522d1c09b8ed91a2e08bc1de91b7237a21b42698853237655ac24f81648c8b2d1c09b8ed91a2e08bc0a680bb1a5e146c2f78425081a105c2cc96470042403c8e191b7236a193c03b807b07f616cc5204599826e0d1468886e1274249d44f3988305ea313468989331a6505969d08d10829b34b409b85991a661f240a98d2f0a362d1c0a68d1f0c8a05943cf8a69015919163e485ef084a17f439d8e79056a00a4322853f2ede3d422cccd2f0f862d1c2b2813702a634441d38cb111da18c4626889b1a261cd468f865111b6526c1f786cb0dae5d0469441379a5e04dc68b8b470b3234c42fc96471a3d166609b8d1706a634c219dd6eb15b6065c4f341379a5e34c45a3833b178608a46968941307e1c2c05d859906860d3c38a8d11189a138cc2e8d131a66151c09b45999a5a2d1c4a0983f11ae23f446a89151a6217e42cc878d0e091c561a193528e1732c4697833b1a5a2d1c4a0983f11ae1fd43858c4d015655bc68f470b996234bc19d8d2d168e2504c1f88d711fa34c49e68d330c622f8a19dcd2d06ca34bca558d330e161c5429f85470a82313419d8d2a8e2b34c42fc8b471cf2347a385cd2f168e32c49a988ed189900362f7800c8a7300ac24b85388e0f1c9c60646f38c624fd215ec2bd206d1af60d2837a822f293c41481168c27184c1348277230d184e899827121950c9e19386128d5b0c9c3b34331864e0cc22c9c3270b251a16193896a81370c9c04d4099864e026219ec327067913b619384ec8ccb0c9c3834103864e040a06dc32701b5197e1938c0082430c9c0904645864e2832319c327131d03fe19380fe8c2f))) (q (ReplayFast.packedGroup 6 0x1884106450380920fca242c4850ab21b6a280c50b124d13b65b98e80807700ec7f38ffb005e410204dc09b14e113ae22b842889771f043de8cde86eb0dd48e844b388ae03e2167c0bb0b3e192204cc099059d12be20b8728895b04cc245440580824c9a19ac4d1093d0c4e13a90108373020c04281b8852f1b740708c7681f70e648d9402b80d61a1c19a802b0c720c4a015c63900d612b407d802b272a108464c802880574e54a1482450b82106c026802900560a5c20244ad8bc25b32097c235025e28da243c1550a1a5202240c7c10f76388207cc2d101f111be3c38cec886b307c29b4433b1f20db2205cc2b1c1a64a470f44058d0e50a45c1870f2dd25c12201d1e12136469c86e900720c10bbe11882ee87ef5db49af4293873a1c0a095c12b05250fb61768d5e874704b4c48438584a624bc3c6832a807700ec01a80411fc1023e318808e86e30944056435fa2c2489a1a0c27121990cfe05d82ce866f0f9cafb432fad56247a12ec82d0b061f7212bc7530eb248c2121c45f15bd04d60198ff0824b041c3b7411b80920304bd54115821a035655396fa81870e14b20407184621efc03f84ff06ae593ca9794970f2207f40fc950a80874a3cc1f400380061184038401b8eca1dac32f40038006007400d86c30d72010c18889ac8087000c00e804300361b0c35c89ac8087157c4c993bb292a2494001801d00e2006c36286c30d721ac41db8007279a0d0c186836d0682010c97a877901aa164c579926f21a6178419987e10a3a299423780ed08b6063c0618aad2026232c80b404380360c342af93bb292a1ae400193cd06da0d04a8c8343124a007403886c50d861ac41db87950236010c22d8fef000e07040c780c324de025405e802b01da041c08a837504f2439c46590dc822b4f048e34107a102428c15f909881875a94031c24314bd010e003950f04ba569c27a84490c49000e038801b0d6204b400183130186157c0968235292a4eec4c9931b26fa0fc434280430caa018c19f40c3825a000c189823500361b0c35880070ee24eec4c9931b26fa1a142f2863b020d000e038894900360c34a8c835b0aae04b411a816100e21b1435c83b70e960704061876d2776264cc7d83f115c6000c9aa8f57276616542c6936f0236049408a90e721c243a42908df50bf237ca08ac115026a0afc8188374826b09e48e841158c0a04541994125a1c6472c8fa91e700660afc96b40c380360c34a8c8557025a08d40b080710d8a0edc0e0855f124a52544c985cd0eb6000e93780c3024a438c8e591f52352000c8c84125a4de095c09290db219e04d486b4257a3a646c48cc813586e2332a092c5b5022a425c84c8003211d045607881148187439c8f89201232a473c12b91ac80e3049400d86c50d861ae435883b7000e007419787710ed61d940f78311061e00a4a8c851d257a01c434d89bc80e307bc09a927324ee03d41d180c309d6186c30c8070865f007400d86b9076e4f343a581c1144a29ac4788311061e5464512905d21b2470c8d991a3201e00bc2e292bf231620bc9aa87ed2b8a46e2196c219015903561af875a80a35d9c06a84fb09fe36d2000c00100a10ace00082b28603000494f42fd80025642176c0010fc5099e000881c841300044724201800223820f3c42b014a24220adc15b143a43720adc041007a426a0abc0c111e1036e0ec81b10c7d031618b801c818729a42f4826515920bb200dc0c32ee6030c00d80073182031409d401bb182006c06d8125825a23c206dc5bd027617f42af858a81872184c60401b8abe006c4a4877a8037006c18e81e5024a255409683150e7226bc09d401b800e006c1088209017a030cb17809103ca2a0c13380670de1030e05e801b01220824108800701860794185870104ce036a061c01b04120844b17409f97ce5f0200dc09f0036012418e401b800e006c04f874f02ae037c0ef831c813f006c003809f016e2a0a04fc01b06360cbc18086332a42025e00389588037006c0ad86330ef6252418e80c1018500261968a688003025c00080091f46152404f4009813e00242058fcd04f23b3207bc1cd1351027e0048f230002108c2058e48812f103404f4009813e103479581e70012025c0b58e38812f002404b803f0ad21594b258216813f000478a409780020fb4256820080130fb4004848700120fb417e809703be027c21a8185030e101475f8e4504ea3d3a04fc3ed040a01240038501013e00ac0808337089e0fda04fc2fd080a0bf404f83370d1212cc2009362812f0024219800707da012404b852f05fa027c20180f7066d100e27b9673013d0cde201809e812f0fb404f8091012e024c19b830f2bba120423284af1f0a13b479e44818ad6159c2b485371bb110ce1f68433016e10d61f68095012e012404f9733086a130c1878f851efe3bec79e8ebf106e3d92219c2fd0866101404f83ed009210d4201cf85061e100c79e443589665a42201c4ed080510ce17e83ed07f3001c00243f78a6e61d217ec0010b6d080622d8f7a81ef0bf4a624009b0ea0bf400080091d36103c00480011d3603dc2068ea281ef002471586e11d3e080407b816f1d2103de04f93d110ee228407b830d1d1d002600483f707f205bc0008433081a3d4a219c311013d00261fb83f902de002404f83111ebd0fe6004800107f2) (q (ReplayFast.packedGroup 6 0x1ff2110c4fb069e63b41fc954e8407077466f81b91a1a04f467b819b0d9e34140238bb9028e088413683591986080c03481c70a8e23541ca880b10a60cacc76420384da077466f8359198606e46868d0503361efc09e8cf7008e2ee427d822d12ce06cc26e8cff11aa1504101426d8442077466f826d26a601a2136c1b91a1a34142a391be8443066c0238357177106e60cd804717720d5c67781b90336011c5dc8d05027a33dc3df84fb045a051cac08fe5047a043c34b956c83bb34140cd804710262ee20dcc55919dd066e6858bb3027a33dc0238bb91a0a13ec54d8cde808f33bcc738d05008e337c0cd853f2971066e6828047033604cc09e8cf70372342c28c988503ba107c74041b989f2145c1f38aa88337337ca07886d10a62cf4118813d19ee0d0c1ad83691986342cab584f904a20034b3a40478266341459e813d19ee639c66f881f008e342c1a184f9126a5e1c29f86970a2e5c52023d8e70266341440f8d0b0a2e04f467b84f919be46f40238349046a212c661413d9a0a33bc0cd85590336088409e86410ef504f609e8bb90a1a05540dc84f30336001cc71863b0ef50886362819a8373066c00387970f3e1e9437382c72bd1066e09e8bb91a1a066c29f85470a8201a4677859d19fd066e0cd8cef0372337c37c94b8837304f45dc8239095a04f41b28bb8833704f45dc819b068624d41b28cde833704f45dc8235025a0554288819a827b2cf409e8d0b1a0a08b4b2888d70fea0d5c03f94ef2a5d04f60dc813d1a0a1b7c5d98161044217fc66f8351126a337c1a88161167a01fc00e8003201e3434305871927f108863ca8799003a0ad20dcccef0dbe143caea86df0a1e626c6868d05027a1e543e68fdd19be33fc2a0893506863b2209ec069027a34340dc8cdf0442330c1a380591a09088609e8d0d00d206e466f947b10e2219c0af82b91a1633bc285826d04410ae609e8d0d00d206e466f947b10e223640e38d0484434ad42cc8cfe837304f4686806902c234143dc8cef0442342c57f81c711aa202c429891503720d6415c41b9827a3434682806919de088468581c711a2216446a891510a6202c0b08aff0f7206e415cc47d198506e60dc92bc84431b7c35f87cd06ce114209ec069027a08843228cde84431ae43e48d0519de0c1c2808cff0686150c49a413d9a0a342c1b980690a7633bc09e8cc30442234446e88bd10e660d466f84e30a9e333c67f81a50e6e150c49d852c844313fc15c8c6d19fd04f628484ff0442206c67f813d05710fe613984e086e71e7c3cb8cef0d8a5be217fd357000a4c6a0dcc2f505fe53ec667404799be011c37c81b92d720d1466141b98686001c1078373177206e499d851719dd0dce1aa83471a160dcc661432b84f609cc19543c98b26162c4608dff1b5610c46ea43c586a617e42ae83bd0f1a580a183c50b0a6d0ba624485128253151c09480ab319907664a6939282ff061c0bf8978824f07642b58dc3024e000c17484211b8a33746e084610bf218c490242e9800637140ec8cdd0ad6370c093812d046a001c6e084610bf218c405b80bd240a109447f42b786b619520ecc0c1024f04b4b868da68187194c42188fd265e51fcbd7409f8b1a2622002c00503be07640968499078a1f8405b83f8800b02dc1e2800700920014388809f081a1e0204fc139013e00142b783c50e3204b4185845b03b2043c1a188eb07fa0adc1b3835d155e0f24557858912d22b0204fc0050e220f142b780b7000e04b4024840d0f02027c0609054813f03040ef81d9000e02dc09384a9000a1c640f2845b078a13140248711081a1e042fe85ff0e3e112418380c309260ba2002c56f000a04b409c80c12d4900160ef81d9025a12641e280050cca5f02002c359016e077c0ec812d09320f14003804906da291c09c8a83000a12a46089363013d15be05b82af08c249bc183858d055202dc0248461078a001c0ec81df145215bc38080de860f001c0ec820d1eae231418382b68adf04b4295813911c5001600381df263e057c1f88004878b16dc2b7812d0a3a04b44a4871b12aa1c842db81e503be043c1e286a716fa38046d6822b182516de060810c8adf143c0ec85b703be17041ac856f084202b22e0c30b03be07640038049016e14ac06f812d1506019c23f836c8b6f012400381d903be1c0406f80b70a5504160118104809f0214027808510a916b62f5831a8023001c008459f825a06b22cec1b3090d10d60038435273622522cbc23304622d9a2c9cdf91ba2591c6d3458b9b463734b238dea85870b0c3d44041806a01047fa457db1de188a115c35104550cee19d89e68af70d3c48340718bf201c22b5c12d118d15a63de8bd68663083c19841af841e06ba0acc6e302b112063e28480826b010409a45678a32251a108c7c50c95040e1088102864f05ac98242fb85f65762163c63b064d00c6018880e83330b1c0cc42b38cce0aca115c22b0c2915961d986c6876308c4427435f8c261b4a0d7c1af0761040e102810286830d7c2b2827706810916122859704ca16743458a168acb292c89a4197ae765fcc37486e5032d157e9f8956e8aaf06e499d433b8dd20cea2a7c73d0a9e228a2a4c0c107e50e7e18e85032fb9089e1cf82270a8e18c43798789285514de36f881a8a6b1a5c36586fe8a430254ba3420d8c3e) (ReplayFast.packedGroup 6 0x5914983840b11f221220b8cb8b09fe2e42079c7190b7e3fbc38c858d02e203cc38c817d07ce065c4ba807f10c200740e88ff520360afc2204197800e16fc35984f50bbe17743628311013e1c644308421271a18f4a9884ab003a056407c95db24de0b24175417d800e16fc47189c9054a0bc4358819682e303cc188809f084200740b8817502fa118c4be909882eb0c3404f871906861a5c2f786c506da11fc653805112ea38242409647078a24f46f140f381e605c638c858c81e70c44186871910c205c400e81af01e606840ba8a57024906be00e8421000e027c38c85bf139206bc15286b309ea177c31e953109562e8c55d41af800e0bc43d7932c832f177c2ed85e70b4905c6188830d013e1c640b882a502fb001c38c842105e2177cb6188e282e30f9c36282a30a450566103829b1425027e0038311061a1c642df8417084a27740ac845f2776180404f81af0865056618887192e1a23c4152414b819a04a632892fb2845039e06680e6818716f4c64877a811f023c0018128811f030c6bd8bb31b4e2ddc6fe82f910e21fdc0a58c0d011e07ec969408f9766030c560808f16ee369c02380a502b1023e0618d7b1bfa2ecc5608da716ee0be443488592aea0bd40a5886d101604a4023817d021e023c60692770eea3554383814502e1023e6bd873505f221a442c837d050621ac47b87c5045e14fc047958b28fa33b20becda716ee0be443488592aea0bd443588f70e6a011c0f7853f2ac24d0a0a5c56b02532ecc6d3804701862ddc36c815901862ecc6d3804716ee1b6409484bf19da029464680c31af62ecc6d38047282e21a442c814b1bfa51fca33414b9766369c02380c31af62ddc646941710d2216443888190db2052c67684bf02b3537c6e8414b8d720694323981d132a14fc397939906760dea094c3191ba1030e5bb8dd1019a2ecc5bb8da7008e030c3e282f68187303444d8c8d0a36011c5d98da70f8a2ddc00380c3026e0da42ab81292fea33b445480cd1ba104a63a19344818730346d387c5113632345bb80cb115233b41b487ad1bfa2faca3d944110de029406140fb884a00a206bca91262102fe99186fe808f035c60798e70296323c0238e011bf2151c0ec8dff017e0d3449a8da881af03ec6d48b7900fe058405f80471c0207646ff814b191e37e409486970af502fe0238e0103b237fc0a58c8f16f22b0c6ab80bf181e03ec6d4835909c635f41cb81a50e6a035c6f592bd05ea0dec42f88d9038d035e0d283a506ae01fc3da82230d9e051c27e96172d025afc11b83ed101217cc2fb86990192033442c82fd06f21834a3340bfb1ce011c700814b191e36a41ce81d91bfe0d4c6ab835b2365011e0ec8047295636a46ff814b191e0d4c4818871113a2de40038df902fa065c49a8df309ee13e429f873d1bd60554a7481591ba6035c06682c7017e100429c404783b2303c07d8da9008e355c6ff88a51bf1011e1ac804683b307645d98da883b337e40a58c8f03b20a4c70041d981f6303c35c8007064a146c0ec9882838f071c6fc417d9bf223640a5817d191d065e1d994850686011c4b9414b832e0d24607831f0692303c0a5856b1bfd052e5bc8349181e37e411881eb0a7e1ee42bb814b11b90d266fc834926a661246ff88a506b2355a1a4c0fb1b510d1e06594b283d707ac18fd4cf1b5107ae6fc812d046a000c18f8df3036607aa18fce0116f208c4ab888dd10e60eecc0b8cee8253303c6ff8b7915862b1c6fc966d0252071c6be88d509c6202c6ab8857069e0c7c19dc2f508cd0c960018c8f16f252ac6d48df90f8e14fc2a98df3034e2bb467783250a3602c2192cb790006323c11194ab1b5237e43e3853f0aee237443998bf1bfd02fe1928b79010a0e8c6478547115238046778647017e11aa06bcb791ba603349cd8155085611cca4783ef026e2104279879701ae02141d1833a81af646c24b853302aa13cc3cf8797108210fc9cd80070a72035c0418545067710a4647844713f2151c3fc8e0082b34e6c0aa800707d60fa455a8741191e53a429c854702b21004700843d058d0c963e38df8858f154c9cd8325041e13cc3cb87a5058e525207dcb7900fe0d441178df925ce21c43fb80fa832f000c70040fb96f24c446e9404781f6011c60783510006323c1a391b31afa0e640cb8cee81f761746d44047a956011c19d8d7d1b520d1c1a987ad1bfd011e6d48153008e37fc001835301f6323a1a3c0030bb246ca196c77f0f1219ba183d3cf11ae1fd4118931104f639e215cc2832c6502c605d80b0856b04b4575412b81060214095426d84a2003212ac51b06d21eb4014422590c209b411283c70f9a617405d981f04aa63649bb936f015909b605d802884ab02ec2e94225817608e42e94221819a1944177412984461f94980812883e3156c060979080bb04b402e40198d6e1f2428a848503e20f9c00c86a882fb08942a19610813302ec041818502fa29c41f88098840719443e194fe83bb1ab4a84414d825a05320dcc17503a2068455d8441260a03bc46595cf0b6643aa0cdc58d065905661f581592f1504f667781b91a1a34140cd87bf027a33dc3678047177213ec1168a0703ba337c101853f0ab615348b2806919fe23544688733034e1aec40588af10a6245445e96b12842088466184e3199e1bdc12a82fd0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6c9f7421f97ea049c63b41ef80ea0a340a141eb8892088a0d6c1ad2369075e3a980b6835b106480741ab803a40420ccc3691d9102ae05582b482ff21049cd877d02c905de9cd817682f70304484412b825a06ac09582b482ef0c64b3041678abe3d820a0c547279e234c47b881511a2216446e87b9074a4684a7d81a5319a1cd4bcd80a70ebe19e40a0826705da03240b341058d72006400d810506860d9c3bd853f08be0fcc512849c82772ffc5a4411f8a1205da027c131009d041600d83d6818716fc0614015802a0412081c12d02fd03ee103833081c70e740eb40db855e036a05bc5b5257e0974a0d403180460d0c11a812d06d227b405b81ad074602d4a1888390a7e006c125855508da190c18495472a9a244c56f82a70dea09e401890e2816f02dc06080b7025a0c6c27b835b068608d4001801b08be0f4c353810324de273a05bc12d0a2e27b41b4834300360b4451281ef0a7e190a011c3690842002c1a18425025a102420b930f035a14fc027823502c202d44f682eb00462b44321801b0382090c05b89a915c102ae41c83a28087010c490407581c21b741a4829680b72ecc66b405780ea60fa00dc0570176218407d81eb00363b2408f80fb017611842e1852500b602ec07d85c30a4a0cdc071845d08c2015c0f5801b10c204ec0558224827729ac099819881c7218431380e315d1047e07d86c500ad006e1c382c3043e047c00d40fb8176015c430817b01f6145c28a813a82f7015c43080bb02f6174c099831c82f7218402b80ab8a2e26f202bc05710c2325a02ed29503f6205a02bc05d0176015c23088610052109439480eb16f6324467880ab2a2a417413b906880af02ec0bd8861070e08ecafb876b0ba600a432f8083015a091402b423b817611640bd88610ba600a40a9842522260b3c2ca895f0159017605d846108ba218402e85d2837f08ec0df80de800f1984003429d846a0f4a14dd701053a0a6a1b7d7d926b90d3e19397c082b30c540ac831c84cf0ea40658266869b573c8844349845e2c92003c00708990cfe00389d4804b001c0124177800e05da04cc007013100660038018820b001c082433d800e0efa167c007059d0b1600382c48677001c1d04325800e22d218fc00715650c66003843a85fb001c27840fd800e03f217cc0070ed10bc600388c485d7001c47f42cb800e1aaa0dbc007036d0b1e003874e8587001c34d42bd800e1842154c00729d90a96003852e853f001c295429b800e13d2092c86121d647840929200851346d412ad0dd04ea404a11bd0ed04ea4072092c861024a4824b05887d11ea16ec29f86a723a6208480181cd119619cc8fa982f01da147c25089f316ad0496b058881100e16ecae78861061a002c092837504f208dc15f8289119508de8d2901101de00740b08e748117022cae281c10c0e21dc43d888311de10e42c8955e840b234446141cb86a24ee20cfc54d090d06268f0875523c5061e90292070ea647fa0c2c67b0cfe0802090c2c3039652e202ac0550fcd02762dd87728127024c04e82ca814704b444f40a189820482036c00713a25094069404d809a08d405084c30b8e06140c3820508ae095420b8443086a01b42c740a1809a06240c384ae8137002c056404d86d20132036c3e70995013628d82370a36001c026806d089e0284041809a8143001c34e80a1067e00a2036c417009a146c00387290536250c20c8007033e1a7403687e101460a7c014429b8a361ca402680072226171c2ca82cf08321a74c6e80288493116c1f9423788320672009c02300261e0a111c45f0ce100e61608038843f047c4fc421382d65f8cb24850483d71abc20e41d990c20b42071c0e308c2470a0e3c6bf151d06e61c6839b151506be09c8dac835327946cd419789b6555c49141818f8a12ec67040558c0e17441e685a9104e01541e688830fa20f440d4985a82fb16d412741758c4257e430183d9005104560c0811482cf0224a61829082b3140c124414da80653f49e740258ac211140124135852a27da07cd5dd093e0c5204fc135049d006e00d981e8017002c43098c9001616fc38c809f067a102436484bd06220c34430842108be0584291814d144a100c03495cf2102072481c400b8842002c18880f90d1224da07cc311013e10840d680f90622002c2df87191fde027c210830d06ca1b141f386012e0a131c2ee939b02b20abc4308425037105660b08aa70946148c3e792df072503e6188886101f1002e1888159013e1084212933f02ce20fc38c85bf061a3fbc4308365035a03e4204858d2e0a14c400595db03a20b2493797ea82cf027c2108425267e1c642df830d1fde0d0c2f7821f046a08e4204860100164e6c0e883c91645056604f8421084a50c2079c22f04662cea04fc09f0e3210842df8fef003a5f0204fc9ab01e61c644fc85dd013e0d64b5b81751459027e38c89f90b1a26ac18680f3311a027c43084210b7e17bc1b6817d07ce1b14212857d0b46065c18680f30e320db42d1842113f216340be83e7311a0c4404f845f012a06bc1548aa702b24e340b341af861a1c641b6845f084a16340be83e713560c4443082af037105c60b88b18832f0a0c2e5836f08d614fc255863d12ea38240cb8213052a2ed4153807f070202ac15e826b209240ec822862f0c5618da0cbc653265e) (ReplayFast.packedGroup 6 0x72024c04b003a000402582af04960124000804b062226f2024c03f0096035451280a5020e012451480911fea05ac11b8c2f031a301c2148c2b07de059a048c091007d01260838001144a116c01f8049096a12940368091857e28ca036d0db21ba439c0ed90e2809313dc51280a5009603540484001944a49bc04a803f055e08342d8804901b2041c0368aa72e8e27bc0ad800104d2133426780db14660afc86e8193039a1a5428f898481b70abc512926f012a01b4ba3804901b209a44cc4001944a0abc036926f13de0254ba380d300920364083820d007e08943aa9011238e28cc18981d1000228ecb1691a480db01242ad804901b228949378095055e0c6c22d88f3017a2a3cc8a844902161a54036898481b3289402582af024a04342e94049944a49bc04a803f055e0124081812530da28ec9a986a7009603544a28dad06aa06ba024c049041a00fc02580d5031a056c4a280470c622df40d590db21ba438c3ce932680932894024845b05310126512926f012a0abc0818049024a61b408080f901b6077c334829f316608fc06c80de85330834512803f009603540838945008e18c45be831b2eee147c22f81ab039a43720d5c03f00960afc03f81aa841b00fc8ea82bf21d9073686d90e7039a60ba0c9d32710fa23d4b4188de831f08342c6418d88b62892084c343137902460238dd71bfa3f2c5be404b8212006c512926f012a0abc025950908be167a025c1090036289422d804b012206740058107007e058422f80f68097042400d8a2524de025404882af031a0674025819308be133c3bd83651302063a0c9c0910212063499f829c8097012cba3823505d5063e0488109003600fcbdc818d033a041c5128161055e471c519852303a226a4b1681c101a50636048801b144a49bc04a8107007e058415795090382116c0ad8119100621f4993818d21b90426048801b020e49bc512803f02c20abc22d8109000627bc22f842101ef063c51982bf21ba03dc8734109b1ce006c512845f00362894157926f09ee024421085110a2e146c2118299021257e40c98f5705fe22ac2658b9885331a9c6fe8dad063a04561a1948482070abc51294d724dd02461578299020604b408a804913425354048831700510a9e28a80468533006c512429780fe2e1a13ac55b098d08de58c86311629035606a801b00060abc11b40d58036289400e82990d861ae400182af052e035413a801b007e011c3178107135a092c1868a3311be317c48c8b98853309d400d877a852f006cc9d8275803609a622f8a24846f49bc2908a24835f000c1a181af06a24d4c6e541af8686000c94281af06a237120d7c23706a2000c1a1928505aa058400e807f035e308c6d041af800606bc389423780062e4410e8b7c83af156c0bd4187830e085a07fd0171fea075c7f1404da03a3fb41f29012800f0d0c01498e704b2067452887ab0bc24d744b98007009a0a243508041053203fc17882370ce621320f9c3e703e5099e23c945884bb418422b9066842f43a422d9069240e089c430803f04ba075c10b425d94da47aa12ad2070eaa4742113c41914a1085e22591fe83cb0f7c0d083e32cd221f42c1869e83b703c4068403990c2076c211803883b7269c4308311143600fc05b901d024a00cc127882f105621fc47781db089e11948f686a72541076e48b91e2816f00e405b81e503b6106c34741e586222d6205bc03f058210844454039882a00fc0f29013006600e48ee8753016e475c96b818d857e471a05bc03f03ca00e48ee8753089202dc830403983ca063401f845f20c200e422291d683cb085c11381e52c0a045210bc217044f2894ae742178082063401f8217044e573c15f91ce844f101449587532b9e21f433982af119a4dec08a851f0382152a10bc041007e085c49595cf0cee0afc8e54217a02e573c0928275237d063625c84b7094e063410b8041044e58140864227807e16c41f195cf10fa0b0449688f50e4a418a10bc03f0b62404c8ee91d900661d4c33b82550d4a46d4486883102fa0494570418d831a00720eacb730e5100fe01f901b005607544d391c283ab07548aa826921d50756015803f2036373c21283ac807f00fc0399592807f105c8f0802b03aa470c875960b110220c410b841723c207548e190eb2c162204418800b007e482210bd607024b001402482af0e3a49ba01fd06b0646474a015d0eb044e4784ae78a25042e097490290eb007e406c851822723c2002c904826b22aa573c15785a7005605ac3b998e5038246c4069962c805700fc80d8227042e0974902800b24124784851834321d609ac8aa802b2b9e0abc17d91b12c5a019c06986330249097601f9030844f00fc20b9592842f00fc80d91c303ab09d4875403f803a020c20c8161214609740ea8425015a43ac8f091fb240a28843d391b12c3a172c01f830d241100fe01f821710f21f5c43e88b70dea573c4d4850727fe089c2fd41d5a14610648f0825d23f6020c0b091c3075a104c43a98db110246c441890eb0b7609a4b038965277a455415780ed23ea135c2f081d50d2a054c4fc83f684bb065421383ac8497002c21085d2848b337459d8ce51a1201fc57e424381960bda11dc5e92859018e535802909ee018c80740c9819203a2112d0eb21b61d54876422390e221a444e9307288a)) (q (ReplayFast.packedGroup 6 0x14402e80bf024a01c45ae412580a236aa05fc0511b5601445ae805d0bf202fc0288001024a31c40a08dad0a8e049a0a0c05100ba17e400d814109ee13e46d181551b2a033473c92fd0a7e0fbca4a84f2828308c43408d94824b17e40968cd70182055c6d68125024f39e46ca41258a7e15041468da482270d0c00087ff063e29ba05fcbef00a3017400d80bf00a217e4baf8113024a038c5f687b31cf2052c052853f121d049602e80bf00a2044c2fc814309fe0d5c03888a511822d445af8509263e103c206965282272d8c5fa89531b35014605f814300ba006c0008dc316ce33845fc807f1b3e2d9c02880cd262220043f8853f05762264a018103885605ea05fc05d0036145c05f8dc30206372c0288dbd0b2e55c446b87f511a222642a08b671b3e041e06f8e791ec24c442f783ef00e613aa081c0bf0002071467040c381863fba05fc0bf0a2e0f9c8c0410187ce145c08040bf80ba02fc039810300ba02fc03985f9020e2da41108da0820f01740838517017e01cc042808307ce044c130975f00ea15dc46b88fd11a222f400083e70bf2145c577842515f613e42078d991b2e31bc13397a082270004093812d058e07d413a8b3119c6336c23c83b0820f02fc041808500e6017400081b70a2e0f9c2a682a90206041c1dc8491012d041e2fc8113044236846cb8c6f0a8e041a089cabd16be041e27c826282072d8c0938d9b00ea290a05fd75f00ba17e400d80bf16c6049c03a81030a7e0f9c6cd80cd15de052c480842b0fee2634235410380ba17e428b800107ce0964081854d22be002c2e44103826602fc6e28db90e665d7c02e85f90a2e06741ad8d4d074e1b4418086511b3502fe02e80bf0bf2145c15e8075164204cc0ce933f06862304639819f04c239e463740bf80ba17e405f813316d203840e08517033a4cfc1a188c11b6e067c1308e791b4102fe070975f00ba17e428b813304b24cfc1a188c10bf251cc09988d1117a235448a80bf0a8e2d7c73c8d96817f151c2fc8517033e02fcbd084792e4614d426f40bf96c239e46cc405d800204f408180470a2e041c03980b518f205846e3825906860d6c6a781132ebe000409e8a99152a37045b2801b0a8e5e64a3988d510a6245434686d100f6017440b81fd065602fc1944107808e040c000813d020e007c63c4107808e37045b28231000204f40838d19019603a43fa88d728e6044e0e28dc8820f040c0238517000204f454c8a951b82006c1f391812eca3724bcc8d6e8207011c6e3975f1b822d94b478bf709fe01fca9788a5327204fc6a7801d1b661bac2848a0f2ca502f644795ec812f02f404b40f9827a343c0388d0881c703e40718b1902262c32071cb151616041c0818b111602038ca3d40f9961a0004581812501f22c645898b1500022c0c092946b160a194c1d4810316221ccc0838b150f862c04c6a98d711a211e4100814117662c5a0a0c6d10d9e2c1cbbc8b0e824b041c580825b1612044c58c810716022c540a08b12822700040e28b028207040c5898113024a2c6458a810716021b040a08b090e9206f41c4828328e6234498388bf160e2c54582865304a60b7a0a0d47311a623dc40a88d110b2151c39a839729f611ec26c93428227044c58c8125838a2c32089cb13020e2c041498b0b020e2c04a3988d3102a234442c85470d820b4ca358b09075e19b4bcd847b29f60a4441d803701de2012086c1b30aa2520410394550551041e0008b0301825e3c586410380022c0a080c74502ed03e639f977a81ef030414640c9a79e234c40a82310282044c23d40a78c5218b49e788d311ee205446888bd11325ed43ed87332f42508401b8111014e4d0c3518677120a220c45088270fa2587c24183f51ec101de03b80c881bf03343e1814d03ce205a06dc7c50ca6070c497827b08a9036632988cf071609cc49740519b5603646e58b671b8e370c0288c7b28e61f0c2cb80db28da346a06dc0d91b96371c6e1805118f651cc46988f711a221642a387c305a6153406d8d7103465e6c3368735075e1af4148862d05161d7a06dc0d91b96370c0288c7b0a8e2d9c6e386711b3e10ac0a640519b56367c2aa80d91b96370c2cb801b16ce371c028817b1212338405282b080a3371c3288555036603646e58b671b8610ac21f8203280613dc44c88f91ee2338406081f500a20be4a4040d981b207146d540d98002338206ac0d30846006c000824d007e0c241138aa901aa573c45840d582b6420475690e921da43740b697bb27964ffc4d485810cea21f43a98af9116e0acc102850681a701cc04ec1ad21b2025600095ce8123358c1a58c2c80db1094056404b800204f2024c12d13ad000600d803f009218c4023809d144a0abc9378095007e012c06a80490c6209a42248001055619c406c4001855e02740818a2500da024402580d524de000401f80952e8e09a412584c7020e034c02486310b2a4d2424486d5143203da06cc6d5239e0afc873409d8122012c06a8001144a49bc15780db1f4e5c240ba80d90139036e048800124de2894157809d06220b9400b409d807e0124318804700da28a408381c1012200fc024855b07ce027415f875921cd027686d9011013a471a036c107012200fc02486310002289422d842106ea011c22f84a500da28c486d406d807e0afc03640918096) (q (ReplayFast.packedGroup 6 0x1fd446888990036041c05480a700ba0b5401b8075005e07842ba88d70fea019403b80af110e1f4c449887700ba0b5401b8075005e07842ba88d711fa01248fb801b08ae117c22283dd24924944b10967b20f502be1fd88e90baa0cba054c0a7006e01d402e82d5005e07842ba8065011e234444c801b1ec202a4057926124c6115c22f8629088a490c83f925f017a59ea057c51500a102a604780510a2a017401b807500ca0b5401781e10aea234444c8f61014e22f463797a108f262ac0b240a780ba00dc01781e100ca368473c85ef011e01440cc805d006e019416a8075005e07842ba88d70fea2fec03f93111b41023e6d6802f1b4a00dc638803700ba00bc0f08051011e158428d91f6811f017416a803700ea00bc0f0857511a222f4a1083cf00ca235c3fa88d510160144376804717de29fc03f92d31dfe07f40b981c9014e07a2032cb5d006e2c8402e82d500ea00bc0f0857511a222f45b08b692f4211e4a10805111ae23f45b2804900022cc44698815260e2d6c1f385150ca210bcc9196550be202a41698065298e3e240c282412f36467c14a8b5480cb069c0e9810f0d7e137a01bc02f00ba0b5400d800100ca00dc5b48b61041615c446888d7260e226445e88fd009201545ad8651085a247c2f880a9011e2cc406088bd12ba25840e0976516aa0e94b738185104a1fbc057825c815302a45a1408f806e000459880c10036017416a806516d200bc5b0820b0ae2234444c88bd00aa10ac1ed846b0ab62d7202ad41f03f6508c5ad4037806e019402e80511b4260fc46b87f5019a4b4c2b58bfa806f0194017805d00a200dc2a08054806f0144032805d005e00dc02ac055019a366202ad83f11ae1fd4969856b17e500de032805d05aa01740288001046260fc46b87f500ee234445e81c100aa07ec0fe80c7019a4f9c53d8a77006e15ac5f64037b07e2354405823100fe05cc77f803701e21f6202ad83f11ae1fd446888bd113208c40e08057102e4b4c03d856b13362fb410199231cf23d8421780552b890196017805d05aa01445b28dc91b7608c4ab888d70fea36740668c23296601cc5fb814f008d01262fa862d0cd5010e2aa80f6805f0144000802f011e010c5988b21018202fc8324043809201fc02e802f05aa010c0738bec80870174047802f00ca31e402180cd18dd023e017805d011e37245b48043019a3682047c0e1005e017416a87e501ba544c0478d9d28da3452047c05d005e0374a8985470002070416a8cd5011e205c0fd81ba81bb070409f402f8092017416a80dd005e0384092805d01ba049c01787e511a24c1c02482d5000204d454a8a992f3234646ce8d6f0572523209ac07f00ba1f942a380e128da34545df81411cf1049e16a8dc916d234745ba983e805f012406e80a500ba0b540178b210aaa07bc092cb651686194c02e85792c9e23441398a7516b500be028804901ba00bc28f805d000201fc0928c790ad62fda092c2d5046215e4a3681251a29037602e82d5024e012406e8135005e147c000814b18f20494637414b80ba00040a58a95153204f46e49799252235ba0a5c12701ba04d403a851f00ba0b54000814b1b421944a7f9923316e181c2f185f5112d052e02e82d500ea15e44698815009204d4028851b00e600042a381411cf233549489885059a359a0a0c0510a3609ec1b491bc826b014428d804900ba2d945b48b21157a1f9446a885316b61944b2a827b04e646f45ae836305d22d44ab58b5e81bb049c03a82d30092147c02e82d5000215e44688899027e01fc06e8b9b17f62fdc5d78bed2846151cc918f61085624442f18e792f3622445f08885026a19c4a0595a50a9a0cd209fc04900ba01445b28b21157a2d6c328965504f22d7428a854d224d049e024851f00ba0b5400081c100ca049c0a1896112ba2d945988b6925222d541d28735015e2d6c3f385790ca2648c3e9888311a2593c100862d0c52178c44c85f1104e058c2384127838200bc28f82d500fe2fdc5f6812584621944a7f99230d06178a032c56b00a1012602e82d50092308c6ce805d00ca012409282d5184608c4000983f00ae235446b81fd10161fd407280a50aaa0a3466a8bed050a05ca092c2d5184631ba024c06500a200045988b21036603042aa8049003a405405fc51516b9019602e806516d21f9446b88fd03822af45b2805116b6194448f85ef16ba14542a684ed205902a613693ee80cb017416a8c231b420384028805d05aa15e446b87f501d2032c61180011a2a0b546118a7b0a8e15e446b87f501ca02a407480c703fa07ec03b88fd11aa22bc0e08d9d14ee33540478287017e593c4d1832d0f1a1934327862d312e4e042738d970a1e019434b83db2cc2365205fc5470af2235c3fa80e903f60a1c6118a771b3a29ec07280a9018e01dc2f785f500ca0f8c43b87d102222fb40cc8d94811f4a44c0440659846151c6ca851507ce1534926405d80a201740828dc480bb014402e881f011d01766e087b700a201745b18d9b019a019432880e117ea01fc96993f30fee0fbc480866f0bde023c038c6bf07ce075464240658a2a023a02ec00119ba31dc02e8dc100a22d8c10f822900fe05846cd931127e61fcc1f7880b043a277c29e84c90e8e04fca2e806480bb014410f816116c601fc04780510a2a1872028c0511b4e) (ReplayFast.packedGroup 6 0x34ec0808d36812f004c6a18813179102460098d3d0f8e2d2c69180cd05ee2f242b58c510526351400c8136811f02940ec408b8ca6105c2f78bd92c8a0f2c29f80a500cb11acb6b8bd280c7109400b405d8ca2212202dc30307210146212801b00a20b24366405180a2091c18e405180b600642108051005200042fe85ff0036105c5d981c70ace2ba4554844102de0c5400082c9155a0a8c1bf829a80b710840148503000217f42ff801b082e618c5d9810500b65eac556933b0536118a02dc31500a31084014801b067a185c164404f97f22ea4618893317d1012602487530eb20d3412b404997ca1d5489895cf24ad010e6638bbd1a122294687403b81220d5c542403988462d64021803b000221841888039007e43b49e284231fea105486e80412c6e18d42c185f92761010e211842121d200e4528403b803600fc25b80010846105422f80b70076437481c83e111021fbc222808b21c100de1a9827e806301fc5404011804e004c000813d0302000c008803106da15cc43788fd006e2eec5778bb0806f000401b8013027a06042b9887111b20b64122836b102655c427b96a5176a53246804037977a03e45a040318022007400080628023009c000813d0302004c07983bd0022034c49484f7086e1caa008c027000204f40c0801301e60ef443888d9046a04b400180310a2e156c15e8011025601cc052809705ae53c459d811d0aed00c60138001006e00c421185ed0b3d00de11a812d0006009c00980010d2e0f4c0d981b108de24d468481b9051d009e01b802705cd00de1a181130846028a013c343000204e40138517046a013c4258011042a03f49c78a6e804f00040f88a6a804713dc0238027006e04b411a812f02aa4e6c008848b010a008c16280ad09de12342eb4037804e000409e84f700261f1c119803701c60d441db8573171e21c446c810d2ae22e1201bc027000204f40098037043a00b41db8c2f0f8e15cc43888d909ee08ccab8810d184100de00987c706a215cc43887f700fe24d4072853f014a5e42013c027043a3822017c0e309f62e02013c4f7046a04b40088001027a02d404282c703e9004e02e802709ee00bc0248231002600dc0238dad0a8255c446888d711321fd40218c71046236540668f611cf24c4496983ef0bde01cc5f784eb0155010e02e804900a2009c0178013006e011c1188dad2ae2234445e889909ee5e8423c805b1b4622b41f7804280b701740248027005e004c01b8047046236b4ab888d1117a5e8444c84d300873d846ca40378026011c009805d009208c401782d5004e014400d800100ca36b402d8da50182010c2aa94e313be2fbc01b849500fe1fc43fa8d9505e2035c44c88d728064f3c215875908d610645194065802600bc6d6805d0092004c01782d5004e000403288d70fea234444c823128da13dc63885471b4a08c46ca931128063d8473c8073085624441f785ef2f3613ac3388d6880cb51cc6384037802601246ca80cd25a62fba009c01300aa01740248231005e009c27b80510036019401b8dbb279e234446b88990fea041c6cc403780a200bc02a8013006e01962b58260806f01740248231005e0b5401384f7003615dc46888d711321fd401b8dc9020e368201bc05d009208c401782d50aee235c3fa801300aa009c27b80510036000401b8d9d014e4c4201bc733046215dc46b87f511a222f444c83e7020e3354032842b03ae31bcc6b84790a2600da032d421286a31bc44d8d668027015402e8049046200bc01384f70036004c4f0806517e62fdc2a093cf11a2235c44c87f5011d0196017802713c2012402e807f09f636bc6d98541100203340d4401380ba0124118802f05aa009c27b801b00ca14fc2bb88d111ae22643fa801317ee023e0838bec802701740248231005e0b542bb88d70fea015401384f700a201fc98880e91b3236846ce80cb0762345423c98e909de197435f815d081a0f5426f8013064901962688055009200bc01380510dda00741f38065202e477403f807b0c1d019610e826080af0fbc2f78c8480ab153402a8049005e009c27b805d00a2006c00086bf00ca27844f2808f043a04f402b8068811f153435f9437091e006c0f8808f00e217bc178843d12120294a8987b318f1023e9d2840d0d7e07547fc40658a9a1b7ca989661055a101c391405580a2015401340578a8e037a02ac54d09ee07ca024c02709ee0174028804916c201545af84fb01c62d742a681f280ab0144013804916c213dc5ae86df2a620ffc1f396610e8a0b2a024c049164200bc5b4805d0a8200045988b6500a2006c2b581432ae223445ae8899117a156c0818054809301740178b6901c255c446888990e660b545b298d708f223642a0802709ee2d6c328965500922d7c277800c8093134c26a847703fe082201bc6bf026616b2017c10500a1009e028810500ba014416a802f006e01d40f0857511aa202c032808f009236ec63a8dbf15122a3402b81fd01522fcc03f817302f23bfc08781c902220d0c1a580c91a96009c6b540a980a2207c04740a780e6159a02bc2d503c215d46dd88d70fea015c96980730ace2fca024c08f00ba0b5401b8075005e07842ba88d70fea014403280491b3a033461194b300e6159c5fb4049811e014428a808f00ca017416a803700ea00bc0f0857511ae)))) (q (q (ReplayFast.packedGroup 6 0x15c009802106865ec4438886910de1fdc98388fd001a0364071400d8042006c01f801d0002003c0068251015a105c00597b903420104ae7822503c90036004801300ae008c01083432f6221a498393ef0ca624bc54d869109ee13ec006967701f608642798b6a8043004c011800f00120084071821110d24c1c016802f27de2dc2017c0090046004c01080e3042221bc47e8351013a1f0c13992f0805b004c01080e300260d4404b40218012008c3298057019600b401097b1013a09cc434930705c500b6065865301b609bc13882ee8047003c01684230046004c01782a7171a072c616402f89ee0452011c03106ce00c41a1802d09ee008c007800900ae2e346168e0f00fe00bca134031805a008c025800f00122ecc5c68c2d1c1e147403f8147013a00ec2718d8f00b207c4654402d801e00c46168bb3005900c6016800f00622ecc5c64031805a2ecc004802d0046012c0078e0f028e00c401d84e31b1e016465481f1008d016606583a900ae069417687f1068d00c60118e09001e383c0a3800900fe015c0bc802f901a1fd41a3402d8046003c02b80130f8e00bc5c68c2d1c1e38240168030805f00740098023009600240178059174e0874b549015290a09ec1a1805123f1016614980b1185d00be3e38a9b048600ba011c00900ae017403c807700261f1c1a88a9b077a21c401187f7020a0d1c5c78059164d01de03d807906ce01da03dc50f00f3003c03c85091bfd01e6004800f00ba015c5c683470fe6214c3f8930700f2226498f83ef288a379203ccb8d0076358c0a2838480ef014438680ac80bb002407180cb001e30b4268804b055e015c2878c0300ba004c3e38077077a55e40a88869044601ec983888d020a52343f78c2f052656aa03bc343068a62a45ed405d801e30b4601850f0096002402b810508ea30bc5ed8a53108a2364ab894730115003e00480570f7e017404784f70af2234446e930710e6003cc5f801300ee300c9f78a5304a25a7c5ed407781c6015c3df84f70af2235c3fa80cb01d201ec4908077136226d4468930711aa2454457801b18321b3cc6293ef125e0b743c486570cb2022403e827b0dfa1a5c048867700f21054210856c81231b3c27284e707f605243ea407d8d9e26c44da80570f7e15e446888bd11aa22bc00d8fe511821a5c2d580790d3219dc61784e70f961dec3fc81f90a7e14b4610407990460de43ef814909d1003e02e80570f7e023c27b857911ae1fd4468930711aa2454457800906ae0d1c4bd897701222e04367823d1fca64e446089632d6203c433b85ab00fa01e4c6285f327de0fec1bc888d0cae033c0074091914a017400480570f7e023c27b857911ae1fd41a38b531026004c468930700125a7c12893ef16dd023e02e800900ae023c1ab84ff114a594440991bd11ae004c3fa834706b22d4a047c05d0dda002404780911c1262a4386803b313a2f6a048c08f01c60024065805d00ae5b3c8de88d111ae4c1c3fa80e904de4fbc601408f81c601743df800900ae0d0c601808f2d9e308c468930711324fbc529944504e62f6c1f788c1263e3062047c05d1806002407180cb00961efc376966d011e02940e28817185e151c0608ba6811f0174004804b0f7e006ca19865b01c6032c00d805705c26044422842b11b215dc29f8908811730844a88ba680bb01742fc80090ca6006c02b85692c9e44fc2ae890111f213fc29f80130fee4c1c0719331265e0f2c14180a5291658cc5d1405d80ae002432985f90ad2593c2ae890111f213fc27c80130fee227498385cf0166002407183cb014a194c497825100ae44fc29f801b00ba2f3c0459791327647445cb839717bd017629f801b2d3e5e44c9d8ba10a8e307200fd46b001100662b5801080130064c738019003e006c5d982c900ba1f2c1f9985d001202e4aed94832eae066c07a405d80ba006400f801b1766024404782d100e6026c1bb80a38b7e26b2047c05d003e04ec2a4808f0a8e01cc00d83f30136002c22f8b9881370004112845b2b9e062455640098032006c3e5971930ba586c39f8009013502465a7807f1799023e58e807f1729017600c98e7003e007400083f31fea116cbef4057846208b4071401f8002007c65a8001027a1ef42fc8b2d003632cc65780cd0f6639e409480a50a7e10ac4848136803f2ecc00cc0a3026e0f9c04780910026000400c8b2d163a2d1400f8651003a038c34885ef001a59dc6424019803600fc0488001002604dc047801900ae028c053805d043a312a02ec05d0eb20c1c49a40a78f8a2d3c65b8c55003e349c2938bcc8147015c04781370032004c04887c505262d3c69380cd05ee207c5e6405da81e501ca6f88710a7e029444e88fb1211015e047813700320f9c00980910f8a00046598b491a8208bc0518c4f28f621c443787f7113a23f469093111ec20174039805681472d2400f978905ee2f1a04bc05101a62942047c0910026023c5a48d3f0bf20d4cb238d20811f024404b808f0122004c1da88131781023e0098acd003a00045e58b4d196a01fc0e5808f05ad025e09b80130002025c5a68cb5003e314c41e81c51a8d025e09b8517002608cc1f380910f8a0d4c49a83c50a7e1a5c8af40918026000469e813d0122350cc5f887111b2025c09b801f18a21f1c5a5822f0af20a4cc6a84f91a8a) (q (ReplayFast.packedGroup 6 0x19404a803f013e01f40108528800b0db4001800b2d82329c00983430bde15944368833014a00dc0e287fa8007000c00a9353002a00ac00283f2802b008c00a802b00060d9c76c8ec926e9008e0158015000602ec04c89a701a601149ca808726ea0d7c531806100be008c18786c501420ce417987590435008e1af8423061203ac1a087550afe242c43f841907ba045a00ac00317662944001802b01760d641b283f3007263740569653250e008c0e7801511c500ae018800331ce26f2006c09f013a0074396808b269213441094003801a000c124802b007226f4016cb7302d100ae00689bd0492000c5b9835d015a4a1c21480af0e3600ba013c095013a023cc6d809e801b009c00680030a3602ec0158027222611a40698083010a550c05780950b5200b405880ed1546106404f402786d2000a006c0bb0246637419d40038006009c01e8013001a0d44614403d804e000c1a1802d815a02ec5288083010a031c05c98dd056d009e0018109004e000c1a180bb016e048c52880c501260cfa013c003068626f4001802708460202013c02d0006009c05d809d015e02d437d8d7f006d00b60018027068602eca6680d5016a1b140268036804700e419283e70e5a02b2001c089049200b401180bb007a000cc6e804f0072140c1889691013a12c417e88e2809f00dc3a580bb0d6a027c01f82af02b60254027830d011e03bcb3488cb0c0e02442228064809f076405d894e807b02bc01680bb006200e4188809d00fa008437a8e0280630254124809f015e02ec01f802f061a0fcc047803701de00c2017c09f017600fc157807d03b200f45548423011600d4017403d812a027c03e808d006d00b60e28089017600b4188830b00fa023c01083e70cf2161c04f402d8046025400e802c80630344017c45f012100b605d803f015e16a4011808b005a022c057816b07ce027c3b981c1009e28ca011c5490112008c28b84f7005e004a011c0bb07e6116cc6e835b055e30544d3818303220cfc224845f00620c3405680bb0d6a00f4164825f017a2f441e180bf0b5e008c01b40318ef60c6c578830508c600c2016c143002601642b24009805a0022007c2d3001d0036169800c818f0b4c11d402180420892060c2d306dd02fe3f48008817b0b4c56e40b985a6565205bc811001102d6bb28008816319f400440af804243a2055c021219902a601090f2814f008487840a580420a0204fc02121b9027601090e48137008487c4097804209f204ac0212101024601090e6811f008486b408b80423fd2044c02121b101f601090ec80f700848654079804240e203bc021218101d601090fa80e70084897406d804244da032c02121c1017601090e280b700848834059a90a4e1421b8297184d013e33185f9181101364d98012809722ec09e4035806a24ac3a985832c6d00f601091110042422c8e890ef123244b201bc02121b500ce56b831a8063008457b9107221243fc3c991028047078c0234021803600c40108a51082e008a018c001004200f409e803f00960c440188417012a404c8f191c700660a82018c311000200dc01088df0dde19e451980310eaa116c02c81b50bf216e2025c03f0b6a000401b80210096105c005809f105e4cdc43f805d0099012e000802117e2116c00080210096002c2598bf0809700fc02584170842000401b80212b9e1dbc8d390610936401a025c00100423fac01f817d105e21fc025804f04f2013201ec03d062200e416880c105920004010845b155200c403285e100da016c5d998e706b2030c13295cf01362eb4809819702e2117c03f96611746477202dc03707060004010805b020a0da4ae78aad0ff6404a02dc013006e0e0c0008065006217bc1a180c3155a0e3c634964700b501b62f0818f006e576c9ae94291f6662341ad893f175a102422f858480cb000401095cf034100f601080370636002cac985b505a20004199803d02fa20bc43f802107c6116c62f405d88422aa4ae7876f2d26469a027c0012f7d012e01f8457009e09e40254059882e095410b404380021dec3538042809f008480e845701fd012e20b8186806f00dc22d8037082e089c01b8861061612ca01dc35106a6013a01bc0010042008c430830b061a169c04f882f266e21fc01b960b0882426c8e393170f4204648ee845f0c1100de2108031804200045f8402f808e01d42b2843713e900b60858ae3252256ea011c0012b9e0a24010c02100021064039809d04ee10946324021804221841688023000204f400e818b032206541a1801300e60d6c1b4801100d20b6c436883310a601b409e8251259600dc67c956b1989008e20c801d00e60d94011802d012a477cc6c84d6805b09dc04e4023803a0d9404a841900e62b540d6402180421094039809d10c21814356801d067e03b40b089a70832056c000824f26721dba010c42504ee0004ae7845b23bd003e00680090046194c3e1800f0036015c07180cb28da4f3c29f8021120223e43fb889d260e0f2c074892f25de02941358273005e00b41b08064805f105c874402d88d6301421581288043008c071800900ae1f0ca3693cf0a7e032c329800f0036008442287f7113a0f2c052802d005e11aca298c04805f00341d983e717dd00b61b3800c8043008c07180090f864bc42f7865306e224ba006c0230012) (ReplayFast.packedGroup 5 0x460018417001a027c005807d00020144009805b06865ec443688330036169c2f786ed014a245c43e88f5004215fa006c0030012109401440098842000e0158001001200a40578011001a0d6c056928708520f9c001400d815e0004028801b007e16a404e8013006e0db405685f902be4e34208801f002e00341154011800200ac0048029013a0da41ae80ad250e00b401d807109d6116c0fb84c90122083c10381ed0099002600d803f0002014400980af00322dcc4d38011012a0154024807900ba17e40044019800202bc015809d003a022437d8019002200f400b8009009210642078023263e460401c40198056007474098bd03aa4d1400c8419003a013c0448001009a0244042808302fe0094aee849f004d00ae21184f70002014404580af005629441a183690bf2011a015c00104f6011403f80408047008c41e802a8007000c02540438006010a008c00300210066001801880bb000c090405b800603ca02cc0030ba5015600181dc80a3000c09e404f8006054a026c0030ac501260018068808f000c39540458006297a020c0030e1100f60018a6e8053000c014403b8006261a01cc00314cd00de0018bb48067000c59a403180062ec2017c003167500ae0018d0e8047000c670401f80062eea00bc003167d00560018b32801f000c67240098006341a003c003176d001659b8003800610940028003000e16fc02889ac800f001400383c10f2e639c004850300724d4cc2e800300a2105c05d82af073e0fccc6e87ab023e117c00a81968013001418e4007800e109400140078006001402880a3000600140318005062a0bd405d98dd02b20c74004800307e60b2400380510236618c033806b038a06fc02a81eb007500260028088800f000c00286930262048c004831f00a202ecc6e803700720a94037859b002e27e4061800732220132004c003000a014420b80bb055e02a42d080a3014e026c03a87552cd2160c1d54005801200141b2801c801300141b380030842000c0058417017600240074015809201b402d875700e5003e00283650006003c059801500160c6c0608fef003e5662007c00506ca0d64001800b082e02ec0e28033016a29f40078015869e022a007c00f14aa30ac03d80770eaa02aa002c003084a02ec00280030016105c004c30b013e01f4010808f00821e6a002c5490006002c20b80bb000a1bb404a809f00fa00849ff400580061084001800b068617bc00497d72f8200144a583270115001600280098006002c20b8013068602ec157835b06360b241f98283002a011c04a803f013a027c045803700fa1cc4190805d2a2e002200ac4cf08a6))) (q (ReplayFast.packedGroup 2 0x1fc00f85f9015e002c003853f0085003e0018367001b2f1402c400980020142003c051000e39e401840038006105c2f7800100a2004c00d805b007e00341a1800b2f62027c2d3807d10da21c441988d9001202740088019011600d404b802102c2014c9e79647001d0086000803714220db200cc4250005) (q (ReplayFast.packedGroup 1 0xd9401981330916001427c8517013900260048001000e00bc0718057001e005c27f86810029001e00198e700060024000801b001a0d9c1ac801d0116) (ReplayFast.packedGroup 0 0xc000800700123b6400b8239005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36421 : (runProg 6 (evenMask 217) (s36421,get4 s36421 0) p36421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h94 h100 h102 h104
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R (R Z6765 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z739 15),Z4296,(R (R Z7562 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u100 Z1800 100),(R (R Z5032 u103 103) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z5851 u42 42) u120 120),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R Z163 u36 36),Z3641,(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z163 u36 36)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4526 u42 42),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5168 u103 103) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),Z6088,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R (R Z7243 u82 82) u94 94),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),(R Z4733 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5410,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3094,(R (R Z6350 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z595,(R Z4044 u72 72),Z7389,Z595⟩,⟨Z1491,(R (R Z4891 u72 72) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z5692 u42 42),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6540,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,Z6825,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4340 u103 103),Z7679,(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5048 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2744 113),(R Z5872 u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R Z7092 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1064,Z4550,Z1064,Z1064⟩,⟨Z2134,Z5185,Z2134,Z2134⟩,⟨(R (R Z2988 u26 26) u42 42),Z6152,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z486,Z3873,(R Z7267 u82 82),Z486⟩,⟨Z1343,(R Z4757 u72 72),Z1343,Z1343⟩,⟨Z2300,(R (R Z5484 u103 103) u112 112),Z2300,Z2300⟩,⟨Z3116,(R (R Z6382 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z617,(R Z4092 u103 103),Z7484,Z617⟩,⟨(R Z1525 u26 26),Z4915,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2536 113),(R Z5731 u103 103),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),Z6588,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z6907 u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4428,Z7735,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1923 u103 103),(R Z5084 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u102 Z2796 102),Z5982,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3737,(R (R Z7177 u82 82) u94 94),(R u102 Z293 102)⟩,⟨Z1095,(R (R Z4660 u42 42) u112 112),Z1095,Z1095⟩,⟨Z2181,(R Z5348 u112 112),Z2181,Z2181⟩,⟨Z3008,(R Z6196 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z513 15),Z3915,Z7305,(R u15 Z513 15)⟩,⟨Z1393,(R Z4798 u72 72),Z1393,Z1393⟩,⟨Z2351,(R Z5505 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6416,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4130,(R (R Z7509 u24 24) u88 88),Z671⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z4958 u103 103),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2570 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),Z6668,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R Z6949 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R Z4484 u103 103),Z7787,(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5127,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6036 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3769,(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z374 u24 24)⟩,⟨(R Z1153 u24 24),(R Z4696 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,Z5371,Z2204,Z2204⟩,⟨(R u127 Z3051 127),Z6244,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,(R Z4007 u72 72),Z7339,Z565⟩,⟨Z1427,(R Z4854 u72 72),Z1427,Z1427⟩,⟨(R Z2397 u112 112),(R Z5648 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3201,Z6488,Z3201,Z3201⟩⟩,⟨⟨Z710,(R Z4178 u120 120),(R (R Z7529 u24 24) u88 88),Z710⟩,⟨(R (R Z1735 u36 36) u38 38),Z4991,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R Z6714 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R Z6779 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R Z4302 u120 120),(R (R Z7566 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),(R Z5036 u42 42),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3647,(R Z7049 u82 82),(R u1 Z200 1)⟩,⟨Z1027,Z4533,Z1027,Z1027⟩,⟨Z2110,(R Z5172 u42 42),Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z6104 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R (R Z7247 u82 82) u94 94),(R u65 Z450 65)⟩,⟨Z1287,(R Z4739 u72 72),Z1287,Z1287⟩,⟨(R u100 Z2270 100),(R Z5414 u112 112),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3099,(R (R (R Z6358 u24 24) u88 88) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z604,Z4052,Z7396,Z604⟩,⟨(R Z1497 u94 94),(R (R Z4899 u72 72) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2524 49),Z5701,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z6549,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z6843,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4350,(R Z7688 u94 94),(R u15 Z763 15)⟩,⟨(R u100 Z1868 100),(R Z5052 u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2755,Z5934,Z2755,Z2755⟩⟩,⟨⟨Z258,Z3706,(R Z7122 u94 94),Z258⟩,⟨Z1072,(R Z4632 u103 103),Z1072,Z1072⟩,⟨Z2167,(R Z5190 u120 120),Z2167,Z2167⟩,⟨Z2992,(R Z6172 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z495 90),Z3878,(R Z7284 u82 82),(R u90 Z495 90)⟩,⟨Z1364,(R Z4766 u72 72),Z1364,Z1364⟩,⟨Z2304,(R Z5488 u42 42),Z2304,Z2304⟩,⟨Z3121,(R (R Z6390 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z631 15),Z4100,(R (R Z7495 u24 24) u88 88),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4919,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5735 u42 42) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6600,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,(R Z6915 u82 82),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4450,Z7743,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5091,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2801 u120 120),Z5995,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R Z7184 u82 82),(R u15 Z305 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4664 u42 42) u120 120),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2185,Z5352,Z2185,Z2185⟩,⟨Z3012,(R Z6204 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z525 15),(R Z3976 u72 72),(R (R Z7310 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1401,(R (R Z4809 u72 72) u112 112),Z1401,Z1401⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5601 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6436,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z4142,(R (R (R Z7514 u24 24) u88 88) u94 94),Z688⟩,⟨Z1659,(R Z4963 u120 120),Z1659,Z1659⟩,⟨(R Z2593 u82 82),(R Z5751 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3291 127),Z6676,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z6956 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z972 20),(R Z4498 u112 112),Z7843,(R u20 Z972 20)⟩,⟨(R u102 Z1970 102),(R Z5135 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2880 u40 40),(R (R Z6047 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3794,(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1171,Z4706,Z1171,Z1171⟩,⟨Z2214,(R Z5397 u42 42),Z2214,Z2214⟩,⟨(R u127 Z3062 127),Z6260,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4022 u42 42) u72 72),(R Z7345 u94 94),Z579⟩,⟨(R u90 Z1436 90),(R Z4858 u72 72),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5656 u42 42),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,(R Z6497 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z719,Z4188,(R (R Z7541 u24 24) u88 88),Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5000,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2635 113),(R (R Z5839 u42 42) u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6727,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R (R (R Z6795 u24 24) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4310,(R Z7635 u94 94),(R u79 Z748 79)⟩,⟨(R u100 Z1853 100),(R Z5040 u42 42),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2719 49),Z5862,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,(R Z7071 u94 94),(R u65 Z221 65)⟩,⟨Z1046,(R Z4538 u112 112),Z1046,Z1046⟩,⟨Z2116,(R Z5176 u42 42),Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z6123,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,Z3855,(R Z7254 u82 82),Z460⟩,⟨(R u90 Z1330 90),(R Z4746 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u100 Z2277 100),(R Z5436 u42 42),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3106,(R (R Z6363 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z608,Z4064,(R (R Z7405 u24 24) u88 88),Z608⟩,⟨Z1504,(R Z4903 u72 72),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z5706 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3245 63),Z6559,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z6881,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z4358 u120 120),(R Z7696 u94 94),(R u15 Z767 15)⟩,⟨Z1891,Z5056,Z1891,Z1891⟩,⟨Z2768,(R Z5963 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R Z272 u38 38),Z3722,Z7131,(R Z272 u38 38)⟩,⟨Z1081,(R (R Z4640 u103 103) u120 120),Z1081,Z1081⟩,⟨Z2171,(R Z5320 u42 42),Z2171,Z2171⟩,⟨(R u90 Z2998 90),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z499 90),Z3882,(R Z7289 u82 82),(R u90 Z499 90)⟩,⟨Z1375,(R Z4788 u72 72),Z1375,Z1375⟩,⟨Z2328,(R Z5492 u42 42),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4109 u120 120),(R (R Z7499 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4944 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5739 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z6615,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z6930,(R u1 Z89 1)⟩,⟨Z917,(R Z4458 u120 120),Z7761,Z917⟩,⟨(R u102 Z1958 102),(R Z5099 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2814 63),Z6007,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3758,(R Z7197 u82 82),(R u15 Z315 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4678 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2189,Z5361,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6219 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3988 u72 72),(R (R Z7316 u24 24) u88 88),(R u79 Z543 79)⟩,⟨(R u20 Z1411 20),(R Z4827 u72 72),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2381,Z5606,Z2381,Z2381⟩,⟨Z3188,Z6456,Z3188,Z3188⟩⟩,⟨⟨Z692,(R Z4158 u103 103),(R (R (R Z7519 u24 24) u88 88) u94 94),Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z5819 u42 42) u103 103) u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6684,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z6983 u94 94),Z139⟩,⟨(R u20 Z979 20),Z4508,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1998 u40 40),(R Z5141 u42 42),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6063,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R (R Z7227 u82 82) u94 94),(R u1 Z415 1)⟩,⟨(R Z1180 u88 88),(R Z4713 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,(R Z5401 u42 42),Z2238,Z2238⟩,⟨Z3079,Z6280,Z3079,Z3079⟩⟩,⟨⟨Z586,(R Z4032 u72 72),(R Z7351 u94 94),Z586⟩,⟨Z1452,(R (R Z4881 u72 72) u103 103),Z1452,Z1452⟩,⟨(R Z2475 u40 40),Z5661,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3220,(R Z6520 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R Z723 u94 94),Z4266,(R (R Z7553 u24 24) u88 88),(R Z723 u94 94)⟩,⟨Z1782,Z5006,Z1782,Z1782⟩,⟨(R u20 Z2654 20),(R (R Z5843 u42 42) u112 112),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3392,Z6738,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R (R Z6803 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4322,Z7648,(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5044 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),(R Z5867 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨Z1053,(R Z4543 u120 120),Z1053,Z1053⟩,⟨Z2125,Z5181,Z2125,Z2125⟩,⟨Z2966,Z6132,Z2966,Z2966⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3863,(R Z7259 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4750 u72 72),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2284,(R Z5461 u120 120),Z2284,Z2284⟩,⟨Z3112,(R (R Z6370 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z613,Z4076,(R (R Z7409 u24 24) u88 88),Z613⟩,⟨Z1514,Z4909,Z1514,Z1514⟩,⟨(R u113 Z2532 113),(R Z5727 u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z6572,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4366,(R Z7708 u94 94),(R u79 Z790 79)⟩,⟨(R Z1896 u38 38),(R Z5080 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z5975 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3730,Z7163,(R u102 Z283 102)⟩,⟨Z1085,(R Z4652 u42 42),Z1085,Z1085⟩,⟨Z2177,Z5341,Z2177,Z2177⟩,⟨(R u90 Z3004 90),(R Z6188 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),Z3886,(R (R Z7293 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1388,(R Z4794 u72 72),Z1388,Z1388⟩,⟨Z2344,Z5497,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6404,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4114,(R (R Z7504 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1629,(R Z4949 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z5743 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3267 63),Z6624,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,Z6940,(R u1 Z101 1)⟩,⟨Z960,Z4468,Z7766,Z960⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5120 u42 42),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2824 63),Z6019,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1145,Z4686,Z1145,Z1145⟩,⟨Z2197,Z5367,Z2197,Z2197⟩,⟨Z3042,(R Z6228 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z551 79),(R Z4000 u72 72),Z7324,(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),(R Z4848 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2391 102),(R Z5636 u42 42),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3197,Z6472,Z3197,Z3197⟩⟩,⟨⟨Z702,Z4170,(R (R Z7525 u24 24) u88 88),Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4987 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5823 u103 103),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3633,Z6995,(R u20 Z149 20)⟩,⟨(R u20 Z986 20),(R Z4522 u103 103),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2083,(R Z5145 u120 120),Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6072,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z429,Z3826,(R Z7236 u82 82),Z429⟩,⟨Z1248,(R Z4720 u112 112),Z1248,Z1248⟩,⟨Z2248,Z5406,Z2248,Z2248⟩,⟨Z3087,(R (R Z6296 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z590,(R (R Z4038 u72 72) u120 120),Z7371,Z590⟩,⟨Z1465,(R (R (R Z4886 u42 42) u72 72) u120 120),Z1465,Z1465⟩,⟨(R Z2479 u40 40),(R Z5688 u42 42),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3227 u94 94),(R Z6532 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4284 u103 103),(R (R Z7558 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),Z5010,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u20 Z2665 20),(R (R (R Z5847 u42 42) u112 112) u120 120),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3399,(R (R Z6753 u82 82) u94 94),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R Z6768 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4298 u112 112),(R (R Z7563 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R Z1817 u103 103),(R (R Z5033 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2700,(R Z5852 u42 42),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z176 100),Z3642,(R Z7044 u82 82),(R u100 Z176 100)⟩,⟨Z1023,(R Z4528 u42 42),Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R (R Z5169 u103 103) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),Z6094,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R (R Z7244 u82 82) u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),(R Z4735 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5411,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3095,(R (R Z6352 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z599,(R Z4046 u72 72),Z7392,Z599⟩,⟨(R Z1494 u94 94),(R Z4892 u72 72),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),(R Z5694 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6545,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R Z6834 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4342 u42 42),Z7682,(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5049,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2745 113),(R Z5886 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3701,(R (R Z7093 u24 24) u88 88),Z244⟩,⟨Z1065,Z4552,Z1065,Z1065⟩,⟨Z2135,(R (R Z5187 u112 112) u120 120),Z2135,Z2135⟩,⟨(R (R Z2989 u26 26) u42 42),Z6159,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u90 Z488 90),Z3874,(R Z7278 u82 82),(R u90 Z488 90)⟩,⟨Z1344,(R (R Z4761 u42 42) u72 72),Z1344,Z1344⟩,⟨Z2301,(R (R Z5485 u103 103) u120 120),Z2301,Z2301⟩,⟨Z3118,(R (R Z6383 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z618,(R Z4094 u42 42),(R (R Z7489 u24 24) u88 88),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4916,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5732 u42 42),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),Z6591,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R Z6908 u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4440 u103 103),Z7736,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5085 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2797,Z5984,Z2797,Z2797⟩⟩,⟨⟨(R Z294 u72 72),Z3738,(R Z7178 u82 82),(R Z294 u72 72)⟩,⟨Z1096,(R (R Z4661 u42 42) u120 120),Z1096,Z1096⟩,⟨Z2182,(R Z5349 u120 120),Z2182,Z2182⟩,⟨(R u90 Z3009 90),(R Z6199 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z517 15),Z3954,(R (R Z7307 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1394,(R Z4802 u72 72),Z1394,Z1394⟩,⟨Z2352,(R Z5506 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6420,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,Z4132,(R (R Z7510 u24 24) u88 88),Z677⟩,⟨(R Z1655 u94 94),(R Z4959 u42 42),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2572 113),(R Z5748 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6669,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R (R Z6953 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R Z4488 u42 42),Z7789,(R Z966 u84 84)⟩,⟨(R u102 Z1967 102),(R Z5130 u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6040,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z375 u40 40),Z3771,(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z375 u40 40)⟩,⟨(R Z1154 u24 24),(R Z4698 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2205,Z5372,Z2205,Z2205⟩,⟨(R u127 Z3056 127),Z6248,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,(R Z4008 u72 72),Z7341,Z567⟩,⟨Z1430,(R (R Z4855 u72 72) u112 112),Z1430,Z1430⟩,⟨Z2401,(R Z5650 u120 120),Z2401,Z2401⟩,⟨Z3203,Z6492,Z3203,Z3203⟩⟩,⟨⟨Z712,(R Z4180 u120 120),(R (R Z7530 u24 24) u88 88),Z712⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z4995 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z5833 u103 103) u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R (R Z6717 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z6790,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R Z4304 u120 120),(R Z7567 u94 94),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5037 u42 42),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2712 49),(R Z5858 u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R Z7050 u82 82),(R u1 Z201 1)⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨Z2112,(R Z5173 u42 42),Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z6108,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7248 u82 82),(R u65 Z452 65)⟩,⟨(R u90 Z1317 90),(R Z4740 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2271,(R Z5415 u120 120),Z2271,Z2271⟩,⟨Z3100,(R (R (R Z6359 u24 24) u88 88) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z605,Z4058,(R (R Z7399 u24 24) u88 88),Z605⟩,⟨Z1499,(R (R Z4900 u72 72) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z5703 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3240 63),Z6552,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z6844,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4352,(R Z7691 u94 94),(R u15 Z764 15)⟩,⟨Z1871,(R Z5053 u112 112),Z1871,Z1871⟩,⟨Z2757,Z5959,Z2757,Z2757⟩⟩,⟨⟨Z261,Z3716,(R Z7123 u94 94),Z261⟩,⟨Z1074,(R (R Z4634 u103 103) u112 112),Z1074,Z1074⟩,⟨Z2168,(R Z5191 u120 120),Z2168,Z2168⟩,⟨Z2994,(R Z6176 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z496,Z3879,(R Z7286 u82 82),Z496⟩,⟨Z1366,(R Z4767 u72 72),Z1366,Z1366⟩,⟨Z2315,(R Z5489 u42 42),Z2315,Z2315⟩,⟨Z3122,(R (R Z6391 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z634 15),Z4104,(R (R Z7496 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4920,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5736 u42 42),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6608,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z6916 u82 82),(R u65 Z68 65)⟩,⟨(R u20 Z876 20),Z4452,Z7758,(R u20 Z876 20)⟩,⟨(R u102 Z1955 102),(R Z5094 u103 103),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z5996,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R Z7186 u82 82),(R u15 Z308 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4668 u42 42),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2186,(R Z5356 u42 42),Z2186,Z2186⟩,⟨Z3018,(R Z6212 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z530 15),(R Z3978 u72 72),(R (R Z7312 u24 24) u88 88),(R u15 Z530 15)⟩,⟨(R u20 Z1402 20),(R (R Z4810 u72 72) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5603,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3177,Z6444,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4144,(R (R (R Z7516 u24 24) u88 88) u94 94),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4964,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z5752,Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z6677,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R Z6957 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z973 20),(R Z4500 u112 112),Z7852,(R u20 Z973 20)⟩,⟨(R u102 Z1975 102),Z5136,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6048 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3808,(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1176 u88 88),Z4708,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2223,(R Z5398 u42 42),Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z6264,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,(R (R Z4024 u42 42) u72 72),(R Z7348 u94 94),Z580⟩,⟨Z1439,(R (R Z4877 u72 72) u103 103),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5658,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R Z6500 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z720 u94 94),Z4254,(R (R Z7543 u24 24) u88 88),(R Z720 u94 94)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5001,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2636 113),(R (R Z5840 u42 42) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z6731 u82 82),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R Z6796 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4312,(R Z7637 u94 94),(R u79 Z750 79)⟩,⟨(R u100 Z1854 100),(R Z5041 u42 42),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2724,(R (R Z5863 u112 112) u120 120),Z2724,Z2724⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z7077,(R u65 Z225 65)⟩,⟨Z1048,(R Z4540 u112 112),Z1048,Z1048⟩,⟨Z2119,(R Z5177 u42 42),Z2119,Z2119⟩,⟨(R u113 Z2956 113),(R Z6125 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,Z3858,(R Z7255 u82 82),Z470⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z4747 u72 72) u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2278,(R Z5447 u42 42),Z2278,Z2278⟩,⟨Z3108,(R (R Z6364 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z610,Z4070,(R (R Z7406 u24 24) u88 88),Z610⟩,⟨Z1508,Z4905,Z1508,Z1508⟩,⟨(R u113 Z2529 113),Z5707,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),Z6563,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R Z6884 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R Z4360 u120 120),(R Z7697 u94 94),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),Z5073,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R Z5964 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3725,Z7133,(R Z273 u38 38)⟩,⟨Z1082,(R Z4644 u103 103),Z1082,Z1082⟩,⟨Z2172,(R Z5323 u112 112),Z2172,Z2172⟩,⟨(R u90 Z3001 90),(R Z6184 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z501 90),Z3883,(R Z7290 u82 82),(R u90 Z501 90)⟩,⟨Z1376,(R (R Z4791 u72 72) u103 103),Z1376,Z1376⟩,⟨Z2339,(R Z5493 u42 42),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4110 u120 120),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u79 Z648 79)⟩,⟨Z1606,(R Z4945 u42 42),Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R Z5740 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,Z6616,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R (R Z6932 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z922 20),(R Z4460 u120 120),Z7762,(R u20 Z922 20)⟩,⟨(R u102 Z1959 102),Z5100,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),Z6008,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3759,(R Z7198 u82 82),(R u15 Z318 15)⟩,⟨Z1129,(R Z4680 u112 112),Z1129,Z1129⟩,⟨Z2191,Z5362,Z2191,Z2191⟩,⟨(R u63 Z3030 63),(R Z6220 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3990 u72 72),(R (R Z7317 u24 24) u88 88),(R u79 Z544 79)⟩,⟨(R u20 Z1412 20),(R (R Z4835 u72 72) u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2382 102),(R Z5632 u42 42),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,Z6459,Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4160 u103 103),(R (R (R Z7520 u24 24) u88 88) u94 94),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R Z5820 u42 42) u103 103) u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6688,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z6986 u94 94),Z141⟩,⟨(R u20 Z980 20),Z4510,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1999 u40 40),Z5142,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,Z6064,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),Z3816,(R Z7228 u82 82),(R u1 Z421 1)⟩,⟨Z1181,(R Z4714 u112 112),Z1181,Z1181⟩,⟨Z2240,(R Z5402 u42 42),Z2240,Z2240⟩,⟨Z3083,Z6288,Z3083,Z3083⟩⟩,⟨⟨Z587,(R (R Z4034 u72 72) u112 112),Z7357,Z587⟩,⟨Z1456,(R (R Z4883 u42 42) u72 72),Z1456,Z1456⟩,⟨(R Z2476 u40 40),Z5662,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3224,(R Z6522 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),Z4270,(R (R Z7554 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1783,Z5007,Z1783,Z1783⟩,⟨(R u20 Z2656 20),(R (R Z5844 u42 42) u120 120),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3394,Z6744,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R (R Z6804 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4324,Z7649,(R u79 Z755 79)⟩,⟨(R u100 Z1858 100),Z5045,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2733 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7085 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1057,(R Z4544 u120 120),Z1057,Z1057⟩,⟨Z2130,Z5182,Z2130,Z2130⟩,⟨Z2976,Z6135,Z2976,Z2976⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3864,(R Z7261 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z4752 u72 72),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u100 Z2288 100),Z5462,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3113,(R (R Z6371 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z614,Z4077,(R Z7423 u94 94),Z614⟩,⟨Z1515,Z4910,Z1515,Z1515⟩,⟨(R u113 Z2533 113),(R (R Z5728 u103 103) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R Z6904 u82 82),(R u1 Z42 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4368,(R Z7719 u94 94),(R (R Z810 u72 72) u112 112)⟩,⟨Z1897,(R Z5081 u42 42),Z1897,Z1897⟩,⟨(R u102 Z2787 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z290,Z3732,(R Z7173 u82 82),Z290⟩,⟨Z1086,(R Z4653 u42 42),Z1086,Z1086⟩,⟨Z2178,(R Z5345 u42 42),Z2178,Z2178⟩,⟨Z3005,(R (R Z6190 u82 82) u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u90 Z505 90),Z3898,(R Z7296 u94 94),(R u90 Z505 90)⟩,⟨Z1389,(R (R Z4795 u72 72) u112 112),Z1389,Z1389⟩,⟨Z2345,(R Z5500 u120 120),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6408 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4116,(R (R Z7506 u24 24) u88 88),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z4950,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z5744 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),Z6628,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,Z6941,(R u1 Z103 1)⟩,⟨Z961,Z4470,Z7767,Z961⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5124 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2826 63),Z6023,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3763,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨Z2198,Z5368,Z2198,Z2198⟩,⟨(R u127 Z3045 127),(R Z6232 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4002 u72 72),(R Z7332 u94 94),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),(R (R Z4851 u72 72) u103 103),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u102 Z2392 102),(R Z5639 u112 112),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3198,Z6474,Z3198,Z3198⟩⟩,⟨⟨Z704,Z4172,(R (R Z7526 u24 24) u88 88),Z704⟩,⟨Z1712,(R Z4988 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R (R Z5824 u103 103) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z6703,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3635,Z6996,(R u20 Z153 20)⟩,⟨(R u20 Z990 20),(R Z4523 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2095,Z5146,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6080,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R Z7237 u82 82),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z4724 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,Z5407,Z2249,Z2249⟩,⟨Z3091,Z6311,Z3091,Z3091⟩⟩,⟨⟨Z591,(R (R Z4039 u72 72) u120 120),Z7373,Z591⟩,⟨Z1470,(R (R Z4887 u42 42) u72 72),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R (R Z5689 u42 42) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3228 u94 94),Z6535,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4288 u42 42),(R (R Z7559 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z5011,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z5848 u42 42) u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3403,(R Z6754 u82 82),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6775,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4300 u112 112),(R (R Z7564 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5034 u103 103),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2701 49),(R Z5853 u112 112),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3644,(R Z7047 u82 82),(R u100 Z182 100)⟩,⟨Z1025,Z4530,Z1025,Z1025⟩,⟨(R Z2108 u42 42),(R Z5170 u103 103),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6095,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R (R Z7245 u82 82) u94 94),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),(R Z4736 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5412 u112 112) u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3096,(R (R Z6354 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z602,(R Z4048 u72 72),Z7393,Z602⟩,⟨(R Z1495 u94 94),(R (R Z4895 u72 72) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2520 49),Z5696,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3235 63),Z6547,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z6835 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4344 u42 42),Z7685,(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5050,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2750,Z5918,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3703,(R Z7119 u94 94),Z247⟩,⟨Z1070,(R (R Z4624 u42 42) u103 103),Z1070,Z1070⟩,⟨Z2165,(R Z5188 u112 112),Z2165,Z2165⟩,⟨(R (R Z2990 u26 26) u42 42),Z6164,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u90 Z491 90),Z3875,(R Z7282 u82 82),(R u90 Z491 90)⟩,⟨Z1355,(R (R Z4764 u72 72) u112 112),Z1355,Z1355⟩,⟨Z2302,(R Z5486 u103 103),Z2302,Z2302⟩,⟨Z3119,(R (R Z6384 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),(R Z4096 u42 42),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4917 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5733 u42 42),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),Z6595,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R Z6911 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4444 u42 42),Z7740,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5086,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2798 102),Z5991,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3739,(R Z7180 u82 82),Z300⟩,⟨Z1112,(R (R Z4662 u42 42) u120 120),Z1112,Z1112⟩,⟨Z2183,Z5350,Z2183,Z2183⟩,⟨(R u90 Z3010 90),(R Z6200 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3958 u112 112),(R (R Z7308 u24 24) u88 88),(R u15 Z518 15)⟩,⟨(R u20 Z1399 20),(R (R Z4805 u72 72) u103 103),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2358,(R Z5507 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6428,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,Z4138,(R (R Z7511 u24 24) u88 88),Z679⟩,⟨(R (R Z1656 u88 88) u94 94),Z4960,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2573 113),(R Z5749 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z6672,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R (R Z6954 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),Z4492,Z7809,(R Z967 u84 84)⟩,⟨(R u102 Z1968 102),(R Z5131 u42 42),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2860,Z6042,Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3773,(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨Z1167,(R Z4700 u120 120),Z1167,Z1167⟩,⟨Z2210,(R (R Z5393 u103 103) u112 112),Z2210,Z2210⟩,⟨(R u127 Z3057 127),(R Z6252 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z569,(R (R Z4018 u72 72) u103 103),Z7342,Z569⟩,⟨(R u90 Z1432 90),(R (R Z4856 u72 72) u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5652,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z6495 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z715,Z4184,(R (R Z7534 u24 24) u88 88),Z715⟩,⟨(R (R Z1737 u38 38) u42 42),Z4996,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),(R (R Z5835 u103 103) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z6720 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R (R Z6793 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4306,(R Z7583 u94 94),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5038 u42 42) u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2713 49),(R Z5859 u112 112),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R (R Z7054 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1032,Z4535,Z1032,Z1032⟩,⟨Z2113,(R (R Z5174 u42 42) u112 112),Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z3849,(R Z7251 u82 82),Z455⟩,⟨(R u90 Z1318 90),(R (R Z4744 u42 42) u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2272,(R Z5416 u120 120),Z2272,Z2272⟩,⟨Z3101,(R (R (R Z6360 u24 24) u88 88) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z606,Z4060,(R (R (R Z7400 u24 24) u88 88) u94 94),Z606⟩,⟨Z1502,(R (R Z4901 u72 72) u120 120),Z1502,Z1502⟩,⟨(R u113 Z2526 113),(R Z5704 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z6555,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z6874,Z35⟩,⟨(R u15 Z765 15),(R Z4354 u112 112),(R Z7692 u94 94),(R u15 Z765 15)⟩,⟨Z1885,(R Z5054 u120 120),Z1885,Z1885⟩,⟨Z2764,Z5960,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u38 38),Z3718,(R Z7124 u94 94),(R Z270 u38 38)⟩,⟨Z1075,(R (R Z4636 u103 103) u112 112),Z1075,Z1075⟩,⟨Z2169,Z5192,Z2169,Z2169⟩,⟨(R u90 Z2995 90),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z497 90),Z3880,(R Z7287 u82 82),(R u90 Z497 90)⟩,⟨Z1369,(R Z4784 u72 72),Z1369,Z1369⟩,⟨Z2318,(R (R Z5490 u42 42) u112 112),Z2318,Z2318⟩,⟨Z3123,(R (R Z6392 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z645 79),(R Z4106 u112 112),(R (R Z7497 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4940,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5737 u42 42),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6611,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R (R Z6918 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z877 20),(R Z4454 u112 112),Z7759,(R u20 Z877 20)⟩,⟨(R u102 Z1956 102),(R Z5095 u42 42),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2808 63),Z5999,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z7187 u82 82),(R u15 Z309 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4672 u42 42),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2187,(R Z5359 u112 112),Z2187,Z2187⟩,⟨(R u63 Z3023 63),(R Z6215 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3980 u72 72),(R (R Z7314 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u20 Z1403 20),(R Z4811 u72 72),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u102 Z2379 102),(R Z5604 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3182,Z6448,Z3182,Z3182⟩⟩,⟨⟨Z690,Z4146,(R (R (R Z7517 u24 24) u88 88) u94 94),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4965,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z5817 u42 42) u103 103),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3297 127),Z6679,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R (R Z6958 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z974 20),(R Z4502 u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1989,Z5137,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),Z6052,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3810,(R (R (R Z7214 u24 24) u82 82) u88 88),Z406⟩,⟨(R Z1177 u88 88),(R (R Z4710 u112 112) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R (R Z5399 u42 42) u112 112),Z2236,Z2236⟩,⟨Z3071,Z6272,Z3071,Z3071⟩⟩,⟨⟨Z581,(R Z4028 u72 72),(R Z7349 u94 94),Z581⟩,⟨(R Z1445 u84 84),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6504 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z721 u94 94),Z4256,(R (R Z7545 u24 24) u88 88),(R Z721 u94 94)⟩,⟨(R u102 Z1755 102),(R Z5004 u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2645,(R Z5841 u42 42),Z2645,Z2645⟩,⟨Z3378,(R (R Z6734 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R Z6801 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4318,(R Z7639 u94 94),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5042,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2727 113),(R Z5864 u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z7078,(R u65 Z226 65)⟩,⟨Z1051,(R Z4541 u120 120),Z1051,Z1051⟩,⟨Z2121,Z5178,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6128 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3860,(R Z7256 u82 82),(R Z480 u26 26)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z4748 u72 72) u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u100 Z2282 100),(R Z5456 u103 103),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3109,(R (R Z6367 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z611,Z4072,(R (R Z7407 u24 24) u88 88),Z611⟩,⟨Z1509,Z4906,Z1509,Z1509⟩,⟨(R u113 Z2530 113),(R (R Z5725 u42 42) u103 103),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z6568,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R Z6887 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4362,(R Z7704 u94 94),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),Z5075,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),Z5968,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z281,Z3726,Z7147,Z281⟩,⟨Z1083,(R Z4646 u103 103),Z1083,Z1083⟩,⟨Z2174,Z5325,Z2174,Z2174⟩,⟨Z3002,(R Z6186 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),Z3884,(R Z7291 u82 82),(R u90 Z502 90)⟩,⟨Z1381,(R (R Z4792 u42 42) u72 72),Z1381,Z1381⟩,⟨Z2342,(R Z5495 u112 112),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4111 u120 120),(R (R Z7502 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z4946,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),Z5741,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),Z6619,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z6935 u94 94),(R u1 Z92 1)⟩,⟨(R u20 Z925 20),Z4464,Z7763,(R u20 Z925 20)⟩,⟨(R u102 Z1960 102),Z5101,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2820 63),Z6012,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R Z7199 u82 82),(R u15 Z320 15)⟩,⟨Z1141,(R Z4682 u120 120),Z1141,Z1141⟩,⟨Z2192,(R Z5365 u103 103),Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z6223 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3992 u72 72),(R (R Z7318 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1413,(R Z4838 u72 72),Z1413,Z1413⟩,⟨(R u102 Z2383 102),(R (R Z5634 u42 42) u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,Z6460,Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4164 u42 42),(R (R (R Z7521 u24 24) u88 88) u94 94),Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4984 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2606 49),(R (R Z5821 u42 42) u103 103),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3319,Z6691,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3620,(R Z6987 u94 94),Z146⟩,⟨(R u20 Z984 20),Z4512,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2001 u40 40),Z5143,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2914 49),Z6068,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3820,(R Z7233 u82 82),(R u1 Z424 1)⟩,⟨Z1235,(R Z4716 u112 112),Z1235,Z1235⟩,⟨Z2241,(R Z5404 u112 112),Z2241,Z2241⟩,⟨Z3085,Z6292,Z3085,Z3085⟩⟩,⟨⟨Z588,(R (R Z4036 u72 72) u112 112),Z7359,Z588⟩,⟨Z1457,(R (R Z4884 u42 42) u72 72),Z1457,Z1457⟩,⟨Z2477,(R Z5686 u103 103),Z2477,Z2477⟩,⟨(R Z3225 u94 94),(R Z6527 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4272,(R (R Z7555 u24 24) u88 88),(R u15 Z727 15)⟩,⟨Z1785,(R Z5008 u112 112),Z1785,Z1785⟩,⟨(R u20 Z2660 20),(R Z5845 u42 42),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3395,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z6805 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4326,Z7656,(R u79 Z757 79)⟩,⟨(R u100 Z1859 100),Z5046,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2738 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7090 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1058,Z4546,Z1058,Z1058⟩,⟨Z2131,(R Z5183 u112 112),Z2131,Z2131⟩,⟨(R Z2986 u42 42),Z6136,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3866,(R Z7264 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z4753 u72 72),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R Z2291 u112 112),Z5463,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3114,(R (R Z6372 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z615,Z4078,(R Z7439 u94 94),Z615⟩,⟨Z1516,(R Z4913 u103 103),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R (R Z5729 u103 103) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),Z6584,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z6905 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4422,(R Z7721 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),Z5082,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2788,Z5979,Z2788,Z2788⟩⟩,⟨⟨(R u102 Z291 102),Z3733,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u102 Z291 102)⟩,⟨Z1093,(R Z4656 u42 42),Z1093,Z1093⟩,⟨Z2179,Z5346,Z2179,Z2179⟩,⟨(R u90 Z3006 90),(R (R Z6192 u82 82) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z507,Z3902,Z7299,Z507⟩,⟨Z1390,(R (R Z4796 u72 72) u120 120),Z1390,Z1390⟩,⟨Z2347,(R (R Z5503 u112 112) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6411,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4120,(R (R Z7507 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z4951,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2568 113),Z5745,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6656,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R (R Z6947 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z963,Z4472,Z7768,Z963⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5125,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2829,Z6024,Z2829,Z2829⟩⟩,⟨⟨Z354,Z3764,(R (R (R Z7205 u24 24) u82 82) u88 88),Z354⟩,⟨(R Z1150 u24 24),Z4692,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2199,(R Z5369 u112 112),Z2199,Z2199⟩,⟨(R u127 Z3049 127),(R (R Z6238 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4005 u72 72),Z7333,(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),(R (R Z4852 u42 42) u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2393,Z5641,Z2393,Z2393⟩,⟨Z3199,Z6476,Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4174 u112 112),(R (R Z7527 u24 24) u88 88),Z706⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z4989,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R Z5826 u103 103),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z6712,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3637,Z7000,(R u20 Z155 20)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4524 u103 103),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2096,Z5147,Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6084,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R (R Z7239 u82 82) u94 94),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z4728 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2252,(R Z5408 u112 112),Z2252,Z2252⟩,⟨Z3092,Z6332,Z3092,Z3092⟩⟩,⟨⟨Z593,(R (R Z4040 u72 72) u120 120),Z7375,Z593⟩,⟨Z1471,(R (R Z4888 u42 42) u72 72),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z5690 u42 42) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u94 94),Z6536,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4292,(R (R Z7560 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),(R (R Z5029 u42 42) u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2681 100),(R (R Z5849 u42 42) u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3412,(R Z6760 u82 82),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,Z6777,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4301 u120 120),(R (R Z7565 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),(R Z5035 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),Z5855,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3645,(R Z7048 u82 82),(R (R Z188 u72 72) u84 84)⟩,⟨Z1026,Z4532,Z1026,Z1026⟩,⟨Z2109,(R Z5171 u103 103),Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z6100,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3843,(R (R Z7246 u82 82) u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),(R Z4738 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5413 u112 112),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3097,(R (R Z6356 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z603,Z4050,Z7395,Z603⟩,⟨(R Z1496 u94 94),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2522 49),(R Z5698 u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3236 63),Z6548,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z6836 u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4348,Z7686,(R u15 Z762 15)⟩,⟨(R u100 Z1864 100),(R (R Z5051 u112 112) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2753,Z5922,Z2753,Z2753⟩⟩,⟨⟨Z249,Z3704,(R Z7120 u94 94),Z249⟩,⟨Z1071,(R Z4628 u103 103),Z1071,Z1071⟩,⟨Z2166,(R Z5189 u112 112),Z2166,Z2166⟩,⟨(R (R Z2991 u26 26) u42 42),Z6168,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z492,Z3876,(R Z7283 u82 82),Z492⟩,⟨Z1356,(R (R Z4765 u72 72) u120 120),Z1356,Z1356⟩,⟨Z2303,(R Z5487 u103 103),Z2303,Z2303⟩,⟨Z3120,(R (R Z6388 u24 24) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z622 15),Z4098,(R (R Z7491 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4918 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z5734 u42 42) u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),Z6596,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z6912 u82 82),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4448,Z7742,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5087,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2799 102),Z5992,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R Z7183 u82 82),(R u15 Z302 15)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z4663 u42 42) u120 120),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2184,Z5351,Z2184,Z2184⟩,⟨(R u90 Z3011 90),(R Z6203 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3962 u120 120),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u15 Z519 15)⟩,⟨Z1400,(R (R Z4806 u42 42) u72 72),Z1400,Z1400⟩,⟨Z2364,Z5508,Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z6432,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z680,Z4140,(R (R (R Z7512 u24 24) u88 88) u94 94),Z680⟩,⟨(R Z1657 u88 88),(R Z4962 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),(R Z5750 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z6675,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z6955 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z969,Z4496,Z7834,Z969⟩,⟨(R u102 Z1969 102),(R Z5134 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2870,(R (R Z6046 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3774,(R (R (R Z7211 u24 24) u82 82) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1168,Z4704,Z1168,Z1168⟩,⟨Z2212,(R Z5395 u103 103),Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z6256,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z578,(R (R Z4020 u72 72) u103 103),(R Z7343 u94 94),Z578⟩,⟨(R u90 Z1433 90),(R Z4857 u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5655 u103 103),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R Z6496 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),Z4186,(R (R Z7540 u24 24) u88 88),(R Z718 u94 94)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z4998 u112 112),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2634 113),(R Z5838 u42 42),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z6721,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z6794 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4308,Z7623,(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5039 u42 42) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2717 49),(R Z5860 u120 120),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R (R Z7068 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨Z2115,(R (R Z5175 u42 42) u120 120),Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z6119,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3854,(R Z7252 u82 82),Z459⟩,⟨(R u90 Z1324 90),(R Z4745 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2276 100),Z5417,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3105,(R (R Z6362 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z607,Z4062,(R (R Z7401 u24 24) u88 88),Z607⟩,⟨Z1503,(R (R Z4902 u72 72) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z5705 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z6556,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z6878,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z4356 u112 112),(R Z7693 u94 94),(R u15 Z766 15)⟩,⟨Z1886,(R Z5055 u120 120),Z1886,Z1886⟩,⟨Z2766,(R Z5962 u82 82),Z2766,Z2766⟩⟩,⟨⟨(R Z271 u38 38),Z3719,Z7128,(R Z271 u38 38)⟩,⟨Z1076,(R (R Z4638 u103 103) u120 120),Z1076,Z1076⟩,⟨Z2170,(R Z5319 u103 103),Z2170,Z2170⟩,⟨Z2997,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z498,Z3881,(R Z7288 u82 82),Z498⟩,⟨Z1370,(R Z4786 u72 72),Z1370,Z1370⟩,⟨Z2319,(R (R Z5491 u42 42) u120 120),Z2319,Z2319⟩,⟨Z3124,(R (R Z6394 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4108 u112 112),(R (R Z7498 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4941,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z5738,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3262 127),Z6612,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3561,(R Z6921 u94 94),(R Z87 u82 82)⟩,⟨(R Z889 u26 26),(R Z4456 u112 112),Z7760,(R Z889 u26 26)⟩,⟨(R u102 Z1957 102),(R Z5098 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2811 63),Z6000,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3756,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u15 Z314 15)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4676,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2188,(R Z5360 u120 120),Z2188,Z2188⟩,⟨(R u63 Z3024 63),(R Z6216 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3986 u72 72),(R (R Z7315 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1404,(R Z4812 u72 72),Z1404,Z1404⟩,⟨Z2380,(R Z5605 u120 120),Z2380,Z2380⟩,⟨Z3184,Z6455,Z3184,Z3184⟩⟩,⟨⟨Z691,Z4148,(R (R (R Z7518 u24 24) u88 88) u94 94),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z5818 u42 42) u103 103),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6683,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z6960 u94 94),(R u65 Z130 65)⟩,⟨(R u20 Z978 20),(R Z4504 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1990,(R Z5140 u103 103),Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z6062,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R Z7224 u82 82),(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),(R (R Z4712 u112 112) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R (R Z5400 u42 42) u120 120),Z2237,Z2237⟩,⟨Z3074,Z6276,Z3074,Z3074⟩⟩,⟨⟨Z585,(R Z4030 u72 72),(R Z7350 u94 94),Z585⟩,⟨Z1447,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5660 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,(R Z6512 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R Z722 u94 94),Z4262,(R (R Z7552 u24 24) u88 88),(R Z722 u94 94)⟩,⟨Z1765,(R Z5005 u42 42),Z1765,Z1765⟩,⟨Z2647,(R Z5842 u42 42),Z2647,Z2647⟩,⟨Z3380,(R Z6737 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R (R Z6802 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4320,(R Z7640 u94 94),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5043 u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),(R Z5865 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,(R (R Z7082 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1052,(R Z4542 u120 120),Z1052,Z1052⟩,⟨Z2122,(R Z5179 u112 112),Z2122,Z2122⟩,⟨Z2965,Z6131,Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),Z3861,(R Z7257 u82 82),(R Z481 u42 42)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4749 u72 72),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u100 Z2283 100),(R Z5457 u42 42),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3110,(R (R Z6368 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z612,Z4074,(R (R Z7408 u24 24) u88 88),Z612⟩,⟨Z1510,Z4908,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z5726 u103 103),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z6571,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z6901 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z4364,(R Z7706 u94 94),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),Z5077,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z5974 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3729,Z7158,(R u102 Z282 102)⟩,⟨Z1084,(R Z4648 u103 103),Z1084,Z1084⟩,⟨Z2175,Z5326,Z2175,Z2175⟩,⟨Z3003,(R Z6187 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z503,Z3885,(R Z7292 u82 82),Z503⟩,⟨Z1382,(R Z4793 u72 72),Z1382,Z1382⟩,⟨Z2343,(R Z5496 u120 120),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z6400 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4112 u120 120),(R (R Z7503 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z4948 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z5742,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),Z6623,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,Z6937,(R u1 Z100 1)⟩,⟨(R u20 Z926 20),Z4466,Z7765,(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5116,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2821 63),Z6016,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1142,(R Z4684 u120 120),Z1142,Z1142⟩,⟨Z2193,(R Z5366 u42 42),Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6227 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3998 u72 72),(R (R Z7319 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R u20 Z1414 20),(R (R Z4842 u42 42) u72 72),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2384,(R (R Z5635 u42 42) u120 120),Z2384,Z2384⟩,⟨Z3196,Z6464,Z3196,Z3196⟩⟩,⟨⟨Z695,Z4168,(R (R Z7523 u24 24) u88 88),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4985,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R (R Z5822 u42 42) u103 103),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,Z6695,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3632,Z6992,(R u20 Z147 20)⟩,⟨(R u20 Z985 20),(R Z4521 u103 103),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2002 u40 40),(R Z5144 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6071,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R Z7234 u82 82),(R u1 Z426 1)⟩,⟨Z1247,(R Z4718 u112 112),Z1247,Z1247⟩,⟨Z2242,(R Z5405 u120 120),Z2242,Z2242⟩,⟨Z3086,(R (R Z6294 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z589,(R (R Z4037 u72 72) u120 120),Z7360,Z589⟩,⟨Z1464,(R (R (R Z4885 u42 42) u72 72) u112 112),Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R Z5687 u42 42),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u94 94),(R Z6528 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4282 u103 103),(R (R Z7557 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z5009 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u20 Z2662 20),(R Z5846 u42 42),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3397,(R Z6752 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z6815,(R u65 Z26 65)⟩,⟨Z758,Z4328,Z7674,Z758⟩,⟨(R u100 Z1860 100),(R Z5047 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),(R Z5871 u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R (R Z7091 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1059,Z4548,Z1059,Z1059⟩,⟨Z2133,(R Z5184 u120 120),Z2133,Z2133⟩,⟨(R Z2987 u26 26),Z6147,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3868,(R Z7266 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,(R Z4756 u72 72),Z1341,Z1341⟩,⟨Z2295,(R (R Z5481 u42 42) u103 103),Z2295,Z2295⟩,⟨Z3115,(R (R Z6380 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z616,Z4080,Z7448,Z616⟩,⟨Z1520,(R Z4914 u42 42),Z1520,Z1520⟩,⟨(R u113 Z2535 113),(R Z5730 u103 103),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),Z6587,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R (R Z6906 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4426,Z7733,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),Z5083,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2789 102),Z5980,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3735,(R Z7175 u82 82),(R u102 Z292 102)⟩,⟨Z1094,(R (R Z4657 u42 42) u112 112),Z1094,Z1094⟩,⟨Z2180,Z5347,Z2180,Z2180⟩,⟨(R u90 Z3007 90),(R Z6195 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z512,Z3914,Z7304,Z512⟩,⟨Z1392,(R Z4797 u72 72),Z1392,Z1392⟩,⟨Z2348,(R Z5504 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6412,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4126,(R (R Z7508 u24 24) u88 88),Z669⟩,⟨(R (R Z1653 u88 88) u94 94),Z4955,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2569 113),Z5746,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z6660,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R (R Z6948 u24 24) u88 88) u94 94),(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z4482 u103 103),Z7771,(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5126,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2847 127),Z6028,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,Z3765,(R (R (R Z7206 u24 24) u82 82) u88 88),Z364⟩,⟨(R Z1151 u24 24),(R Z4694 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2203,(R Z5370 u120 120),Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R (R Z6240 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4006 u72 72),Z7338,(R u79 Z557 79)⟩,⟨Z1426,(R Z4853 u72 72),Z1426,Z1426⟩,⟨(R u102 Z2394 102),Z5645,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3200,Z6483,Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4176 u112 112),(R (R Z7528 u24 24) u88 88),Z708⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z4990,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R (R Z5828 u103 103) u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3639,Z7004,(R u20 Z158 20)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4525 u42 42),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2099,(R (R Z5165 u42 42) u103 103),Z2099,Z2099⟩,⟨(R u49 Z2929 49),Z6087,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R (R Z7240 u82 82) u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),Z4732,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2261,(R Z5409 u120 120),Z2261,Z2261⟩,⟨Z3093,Z6344,Z3093,Z3093⟩⟩,⟨⟨Z594,(R Z4042 u72 72),Z7376,Z594⟩,⟨Z1490,(R (R Z4890 u72 72) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z5691 u42 42),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),Z6539,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4294,(R (R Z7561 u24 24) u88 88),(R u15 Z738 15)⟩,⟨(R u100 Z1799 100),(R Z5030 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R (R Z5850 u42 42) u120 120),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3413,(R Z6762 u82 82),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36421 ok36421)
