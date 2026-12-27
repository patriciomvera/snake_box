import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 8707628905994274553894) (lf 57349)) (node (lf 121506572181645) (lf 1116999922186387510) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 954848888547016732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1135009369000869946) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 134154512400466) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1135026965952036954) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315497029) (lf 92364077367336) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 9298276015816687157320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 107212047745040) (lf 9731956875) (lf 9731956875)) (node (lf 11068532865973856010252) (lf 7600959357463881646096) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 46734814781461) (lf 900819985864507436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 111059801817096) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 4362412057) (lf 819738700165857304) (lf 4362412057) (lf 4362412057)) (node (lf 68725987057749) (lf 7822320302841473335342) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 93468420816916) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204363) (lf 3522861) (lf 115460130095146) (lf 1204363)) (node (lf 1319063) (lf 954870336271843392) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 837755297698627612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 9298059838636526469184) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001391241) (lf 3342691) (lf 120958225186866) (lf 92919001391241)) (node (lf 1384489) (lf 8264825971336519286800) (lf 1384489) (lf 1384489)) (node (lf 130855776862350) (lf 9150404808059149271080) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449731119) (lf 1135026961187029068) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 1116982327450206224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284424723) (lf 927820695592353808) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330671253) (lf 105558217064492) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284712) (lf 134149546344456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677893641) (lf 92369916395560) (lf 1677893641) (lf 1677893641)) (node (lf 1126003273486450858) (lf 8265006119719660945432) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890928797) (lf 7379562420672666271798) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 103364025614356) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 1458226) (lf 9463472261)) (node (lf 6510092321) (lf 113260637044812) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147973) (lf 7822320292945868685340) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1008911877164236864) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3252619) (lf 8117477227315245695044) (lf 11476770955)) (node (lf 127554691580068) (lf 8264898028930557345808) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510190609) (lf 900812291967615016) (lf 6510190609) (lf 6510190609)) (node (lf 16443662515) (lf 1008922872280514644) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 107212584878104) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 8264843990133075312664) (lf 16443138197) (lf 16443138197)) (node (lf 135254360342726) (lf 116553870311468) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846250203) (lf 107761535320076) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 113262784528428) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 981868287690899480) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1008906378532192310) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 6272640672762163413028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 129755526299716) (lf 11208302727)) (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 8265096193911231774748) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020815994978472) (lf 927851481917931592) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 115462277578826) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 7084369458605781860368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361361107) (lf 8265105207707556298792) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 6051198663690790535176) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 878301993364799516) (lf 14295408787) (lf 14295408787)) (node (lf 65424633258023) (lf 837753097467297816) (lf 65424633258023) (lf 65424633258023)) (node (lf 990912328639266970) (lf 117655261069356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067180253) (lf 108861046964236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 981891932828155950) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17181450400) (lf 1116976278525575192) (lf 17181450400) (lf 17181450400)) (node (lf 1925283) (lf 864793388137316410) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 1359910) (lf 155655)) (node (lf 8117288054694580748428) (lf 102265520750650) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276696404162) (lf 7379481341585722294300) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 981886980865081402) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 1998964) (lf 79791760605869320014209028)) (node (lf 100617059377319) (lf 1135030262339436640) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315496973) (lf 1008898681950535720) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 113257214492748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 878307490117713936) (lf 11745222795) (lf 11745222795)) (node (lf 1360147563759878182) (lf 900799097828081680) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 64327672045589) (lf 100063074762796) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 134149546344456) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 864783498371137576) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 9150404799263056248856) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 954858784151928878) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 97866467393556) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3506479) (lf 129753781469226) (lf 1597587)) (node (lf 1237135) (lf 109962102145096) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9150422815860589019164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 981890277923455040) (lf 16040911047) (lf 16040911047))) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 111063291478076) (lf 6198790635083801870468)) (node (lf 2751782921) (lf 6198808649475800924176) (lf 2751782921) (lf 2751782921)) (node (lf 7583948877) (lf 7379562412976084877352) (lf 7583948877) (lf 7583948877)) (node (lf 16040911023) (lf 136347495825484) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662154376) (lf 878287699444989976) (lf 87970662154376) (lf 87970662154376)) (node (lf 12282388627) (lf 9150539902853831098384) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 105560632983596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477928) (lf 90169349013516) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 720660063086346376) (lf 1116999921246863400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 900803493458673688) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 864791191529979958) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034753) (lf 8117450179329202356244) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 108864268189756) (lf 10000375941)) (node (lf 15100813469) (lf 117660831105100) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325892) (lf 9150485866255372320796) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 1135012667536048192) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3449251) (lf 127556503011396) (lf 11476885643)) (node (lf 127554691563656) (lf 819734300642869264) (lf 127554691563656) (lf 127554691563656)) (node (lf 7583899665) (lf 954855485617045544) (lf 7583899665) (lf 7583899665)) (node (lf 16846315699) (lf 9150593986731289870426) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 963877532842246168) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443023509) (lf 756688303235072024) (lf 16443023509) (lf 16443023509)) (node (lf 1108003719927611542) (lf 7516815404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366109) (lf 120955675049996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 123151745122339) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 1134990677303197720) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 927841586313281590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 6936741473815424745508) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 127556637229126) (lf 11208417415)) (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 9150566931048665137180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 954873079682203720) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3539327) (lf 8707854105766852788298) (lf 702640716170477700)) (node (lf 33538124898341) (lf 9150404794865009737744) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953375891) (lf 9298140890235679752232) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 6272631650169745866760) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268876933) (lf 900827138327379996) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418967) (lf 927825091356885016) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1117015860944044076) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 115458116829196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 1135002774548742190) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 7084306414808068325404) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 864793390553235514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 9002893903664964468772) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 134151559610406) (lf 1138821)) (node (lf 8117414157133615890572) (lf 981886984287633466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 6863008536317934354460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 900825483691229248) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 3440993) (lf 129757942218856) (lf 92919001325703)) (node (lf 127005875314855) (lf 5756068777307456864272) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625468941) (lf 7822203205952626606120) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906717924) (lf 1008922871206674508) (lf 15906717924) (lf 15906717924))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 954842291477512208) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509764628) (lf 900822184887795756) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150697582724241866934) (lf 8560172030501967134728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 107213658619944) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 837753098675372056) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718491165) (lf 8265096203806836424750) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 111060607123476) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 108863060230186) (lf 2483101701)) (node (lf 2214830097) (lf 954873085252239432) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 7600923335263932383260) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1135012667535753280) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 120958896275516) (lf 7379454317793767399558)) (node (lf 7046766629) (lf 702640711807500304) (lf 7046766629) (lf 7046766629)) (node (lf 5302198289) (lf 8265006128515753967656) (lf 5302198289) (lf 5302198289)) (node (lf 7584194665) (lf 954876378217087054) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 107212584615960) (lf 5570453523) (lf 5570453523)) (node (lf 16308920467) (lf 1134986279256981520) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 927851479636181036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 6272640659568023879692) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971199107208) (lf 102265520603180) (lf 87971199107208) (lf 87971199107208)) (node (lf 33539064438813) (lf 8043681219631762702360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 7600959378354602573878) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 111060607123476) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 127555966140476) (lf 13221666949)) (node (lf 12953329809) (lf 123158389325900) (lf 12953329809) (lf 12953329809)) (node (lf 127556839325832) (lf 981870486714155036) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 963880277192048712) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3375485) (lf 8707908145663846449220) (lf 1155085)) (node (lf 58827831894059) (lf 79169937834000) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 1134999473396219944) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 1135030259722092640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187346) (lf 107212585173016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 134152365310100) (lf 756688305382555672) (lf 134152365310100) (lf 134152365310100)) (node (lf 12765696388745191374874) (lf 1008919572671741996) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419804) (lf 7231970430594467725324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 13087146028) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 8265096191712208519192) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 9298113876334496874550) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 103365099356196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3227987) (lf 120959835799626) (lf 1122313)) (node (lf 10773348921001831055364) (lf 1117009268907638868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5167996941) (lf 9298167905236374257692) (lf 5167996941) (lf 5167996941)) (node (lf 15906726059) (lf 981894677446475848) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771370446980) (lf 13086851107) (lf 134154512400466) (lf 85771370446980)) (node (lf 59927477723179) (lf 7379562399781945344016) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 1116985074618597416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 8707601867903835865096) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252212498582) (lf 1116976278525018136) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332555816989) (lf 1135043453861691436) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 129751768203276) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 900827140072210486) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 8264898035527627112476) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7822320309438543102010) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 120957285662756) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 127554489745446) (lf 1138823)) (node (lf 221207) (lf 900827140743299136) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 8264961085922410414108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 8043681241621995257920) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454789) (lf 3162467) (lf 103366038880306) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 7379382255796850196496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 7600878305864728363048) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 117655261069388) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 130853629149326) (lf 79172354015248) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470319301) (lf 102262098051116) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131113) (lf 115457848393736) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 963862690173468712) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9297996766251510611992) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 1008901981559586862) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754267586798) (lf 129752305074196) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 9003001993354556440618) (lf 4630618117)) (node (lf 4362346521) (lf 109962102440008) (lf 4362346521) (lf 4362346521)) (node (lf 7047028805) (lf 9150449837458353291292) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 954868681635692608) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3539313) (lf 8707854098070271393852) (lf 5033271307)) (node (lf 128104447402149) (lf 756683905188560912) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510190665) (lf 900812289551695912) (lf 6510190665) (lf 6510190665)) (node (lf 7718199347) (lf 1117005965339525198) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 14161191059) (lf 14161191059)) (node (lf 12685041813) (lf 7084252369413516525592) (lf 12685041813) (lf 12685041813)) (node (lf 1540295949585793046) (lf 109958679560236) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599003) (lf 6936741460621285212172) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 109964249595948) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 9298059816646293913624) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101296800) (lf 900819988549009462) (lf 15101296800) (lf 15101296800)) (node (lf 17249018049) (lf 120956211920916) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 111063828348996) (lf 4764803079)) (node (lf 303139) (lf 138551552344140) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 1134992876326453276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425576) (lf 1117002666804346952) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42333143965709) (lf 3506557) (lf 115462009143366) (lf 42333143965709)) (node (lf 129205167055019) (lf 1008885487811002384) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 8265096200508301541416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566740) (lf 6272523563778688778248) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876947) (lf 89620667007004) (lf 10268876947) (lf 10268876947)) (node (lf 3691405351) (lf 756688307798474776) (lf 3691405351) (lf 3691405351)) (node (lf 138003542139035) (lf 1008922871206674476) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852565098911132447113276) (lf 7453367388276404027404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537050976269) (lf 95668450983982) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953551008) (lf 8265123213309972791320) (lf 12953551008) (lf 12953551008)) (node (lf 1892547) (lf 9150593966940080570422) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 1343524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 1720402) (lf 40133852274697)) (node (lf 1026913085091496068) (lf 1008926176385433690) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59929625469003) (lf 819747494782402600) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 9150593976835685220424) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 129757942218856) (lf 5301739535)) (node (lf 59926403915789) (lf 864770300809052176) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 1008901980485435436) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 97865662087176) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 8120705079) (lf 7822203197156533583896) (lf 8120705079) (lf 8120705079)) (node (lf 68725718605901) (lf 7822284274044454305838) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 7231862348601457147924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 954863187500105782) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734143692805) (lf 864776894657429532) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 9150485882748046737466) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 8707854084876131860516) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 97867675353126) (lf 155653)) (node (lf 121508719730837) (lf 1135014320695902262) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115943859833552900) (lf 1008892084880769052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 954865383100809274) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 1802332) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553314) (lf 123156241973344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5167947789) (lf 927833887449907240) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930605) (lf 954876376337989708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 100060658843692) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 1114120) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 92369915838504) (lf 5838659603) (lf 5838659603)) (node (lf 8120705065) (lf 7822239225953552613400) (lf 8120705065) (lf 8120705065)) (node (lf 53332555767837) (lf 8265042160611307880494) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 6936741465019331723284) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1392682) (lf 1335435)) (node (lf 1319055) (lf 1008911880586788928) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 7600896313666168111132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 927847081589702720) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 3178857) (lf 134152364916786) (lf 110511187435657)) (node (lf 2751782949) (lf 684626315713904656) (lf 2751782949) (lf 2751782949)) (node (lf 1071970524325265550) (lf 9297978760649094119464) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943823) (lf 123152819290188) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 1116999919636250640) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289920813158002606098) (lf 9150512881256066826256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206549) (lf 927847081589604396) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284712) (lf 81373255860236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330320810210796666888) (lf 92366493474856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126003273486450842) (lf 864774698855563288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 864791189114060854) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 8117414150532183326740) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 127555295051826) (lf 10000343173)) (node (lf 10805813401) (lf 113262784528460) (lf 10805813401) (lf 10805813401)) (node (lf 110514274869385) (lf 8043681221830785957916) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 9150593972437638709312) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3375481) (lf 115461874925636) (lf 13624254603)) (node (lf 1044928033423917192) (lf 756683909751963664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583932433) (lf 9150485872852442087464) (lf 7583932433) (lf 7583932433)) (node (lf 16577880275) (lf 9298167936022699835476) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 14161436819) (lf 14161436819)) (node (lf 12684927125) (lf 702645112269930520) (lf 12684927125) (lf 12684927125)) (node (lf 118211594469526) (lf 117653516156972) (lf 118211594469526) (lf 118211594469526)) (node (lf 16846250171) (lf 111060070252556) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 116561319460908) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 1008889885857775640) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 100063074943030) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 91270471270436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 134153572876356) (lf 13355786375)) (node (lf 1368227) (lf 113260637323342) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 954848890426392604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 9150512912042392404040) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 8117513259410799607882) (lf 81000834017453136196747268)) (node (lf 1053937981793255562) (lf 7379517363785671557136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 963862686750916648) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 81372987424776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657349) (lf 837759151358033948) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 864774695634173976) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126020867820241050) (lf 1008926169741606956) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067180221) (lf 111060070252556) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 1008901984982138926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 9298275989428408090648) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 7600923351756606799930) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 8707709969688055742500) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 120957419880486) (lf 155659)) (node (lf 8117414157133615939732) (lf 107214866579514) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954873085387358340) (lf 783712102170083356) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 9150566947541339553850) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432583) (lf 3318163) (lf 127558113624156) (lf 84122371432583)) (node (lf 96218610196615) (lf 136350381572208) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468997) (lf 92366493286440) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824868412175078228012) (lf 1117005965339246668) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892706443) (lf 900827137522073616) (lf 13892706443) (lf 13892706443)) (node (lf 1360147563759878158) (lf 9150485859658302554128) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135043605) (lf 1116992771199516716) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 103363220307976) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 9297978751853001097240) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 1008901980485681198) (lf 68725718556749) (lf 68725718556749)) (node (lf 1720445434587955310) (lf 103364025614356) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 134151828045866) (lf 7158066364012550996100)) (node (lf 87971266216078) (lf 109964249628744) (lf 87971266216078) (lf 87971266216078)) (node (lf 1646665) (lf 9297996768450533867548) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1008911876090331200) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 115461338054716) (lf 7379382255801213173892)) (node (lf 7046766631) (lf 702640709660016656) (lf 7046766631) (lf 7046766631)) (node (lf 5302231057) (lf 864783492532666408) (lf 5302231057) (lf 5302231057)) (node (lf 16040714415) (lf 138546787516492) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 756694357796782104) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 1008885488885170192) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 1116998268757737516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200461544) (lf 6936714439023520940044) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 720660063086346376) (lf 1134999476013858856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026797) (lf 7600959361861928157208) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 9150449851752004452406) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 7748524305053594992660) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 111063291478076) (lf 11074117765)) (node (lf 10805780625) (lf 119857706909772) (lf 10805780625) (lf 10805780625)) (node (lf 110514207752328) (lf 9298059818845317169180) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835915945) (lf 9298276011418640646208) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 3539321) (lf 129755526299716) (lf 13624369291)) (node (lf 1400875) (lf 837748699420786704) (lf 1400875) (lf 1400875)) (node (lf 7584096273) (lf 1008898681950797864) (lf 7584096273) (lf 7584096273)) (node (lf 16309182643) (lf 9298167939321234718810) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 981891931351760920) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366039732372) (lf 6715371531134182948888) (lf 103366039732372) (lf 103366039732372)) (node (lf 1794139) (lf 136347495530540) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 127552744914956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 123156241842220) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 8265069170114444247064) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 8265096208204882935862) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 93469494558756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 129755660517446) (lf 13355901063)) (node (lf 10773096719422698307588) (lf 981901280086278228) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5167996997) (lf 9298140883638609985564) (lf 5167996997) (lf 5167996997)) (node (lf 16040960235) (lf 9150539933640156676168) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 89619861889040) (lf 120960372670546) (lf 702640716170477700)) (node (lf 24741897609229) (lf 7084387473004291375120) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 1008898683024703528) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114405) (lf 90169080578056) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108257235077) (lf 89620667269148) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617260679318) (lf 954846689523761176) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555817045) (lf 1135030259721961516) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 8117513225325939146764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736230924) (lf 837769597188259894) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 756690504405811228) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 9150449853951027707962) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 108862657576996) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 107763280150566) (lf 1204357)) (node (lf 270363) (lf 981891933633462330) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 7084369465202851627036) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7600959383852160712768) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3490145) (lf 134155988795496) (lf 110511187370119)) (node (lf 100617059360903) (lf 684626311150501904) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 7084369471799921393704) (lf 1695823) (lf 1695823)) (node (lf 16913375466) (lf 116555749425228) (lf 16913375466) (lf 16913375466))) (node (node (lf 1187857) (lf 927848735286345744) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 963849490866470928) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 102259682132012) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7748524298456525225992) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 927848736896958504) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 7822257240352062128152) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890978005) (lf 954858786031042606) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 1212436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 120957688315946) (lf 4630585349)) (node (lf 4362346525) (lf 963880284506996808) (lf 4362346525) (lf 4362346525)) (node (lf 7047028807) (lf 7822284264148849655836) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 8265069192104676802624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 3441009) (lf 127555966140476) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 7822122127965194256400) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096335) (lf 864783494948585512) (lf 7584096335) (lf 7584096335)) (node (lf 13577380161132323242088) (lf 1008919573745631310) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 6198808653873847435288) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 954873077803057196) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 91268860657676) (lf 8255135803) (lf 8255135803))) (node (node (lf 87971199090824) (lf 107214866432044) (lf 87971199090824) (lf 87971199090824)) (node (lf 68723570860077) (lf 8265042148516679974936) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 7822320307239519846454) (lf 8657838173) (lf 8657838173)) (node (lf 17249050849) (lf 8117477200926966628372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 129754989428796) (lf 13221798021)) (node (lf 15100813457) (lf 10939662412) (lf 15100813457) (lf 15100813457)) (node (lf 127556839309448) (lf 1008892084881031196) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 981894675969966152) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944059559947) (lf 3391869) (lf 9003056050843736145988) (lf 15944059559947)) (node (lf 90068884478223274941366282) (lf 954842291477250064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63227757764691) (lf 8265069178910537269288) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250681444) (lf 9298276029010826690656) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981044251920580612) (lf 1116999920173121560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675118133396) (lf 7600815246673852039192) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12765696388745191309338) (lf 113257214492716) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658419772) (lf 7453331359479384997900) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 136350381572140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 954846691403137048) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 8265105215404137693238) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3277139) (lf 127556905664586) (lf 13745036271623)) (node (lf 10773348923200854310916) (lf 1135023667417153620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 1116978477548830748) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 9150566955237920948296) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798148) (lf 734170311808974864) (lf 9003002015344788996178) (lf 85771571798148)) (node (lf 59926403964941) (lf 864770298393133072) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 1134999473396514856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443547861) (lf 91268592222216) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474325) (lf 963877533110681628) (lf 14295474325) (lf 14295474325)) (node (lf 1107986125593821334) (lf 1134990677302935576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294605) (lf 7822257252446690033710) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664395965) (lf 134149814779916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 100066497495094) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 756690506821730332) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8043681238323460374586) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 127554355527716) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 97867943788586) (lf 1204359)) (node (lf 221199) (lf 107215269232704) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 9150404801462079504412) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 8265042170506912530496) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 3195235) (lf 8117414167024857743410) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 684626313297985552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130855776895174) (lf 7822239234749645635624) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584211023) (lf 1008926169741606988) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629116558) (lf 1116971880478769168) (lf 130853629116558) (lf 130853629116558)) (node (lf 117112149942421) (lf 1116994970222805036) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 8117513223126915891208) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7896026202252887867526) (lf 981877088682983464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393259) (lf 7379562404179991855128) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 9150593962542034059310) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 134150351650836) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 103366038880306) (lf 2483200005)) (node (lf 6509830169) (lf 109964249923656) (lf 6509830169) (lf 6509830169)) (node (lf 4899512329) (lf 9298023790048298139676) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642281) (lf 9150539929242110165056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033517067) (lf 3178869) (lf 7748524331441874059332) (lf 5033517067)) (node (lf 128104447402121) (lf 7379454313390888255504) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583932489) (lf 7600959370658021179432) (lf 7583932489) (lf 7583932489)) (node (lf 16577896691) (lf 1135020364117442638) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 878307490654584856) (lf 12013723795) (lf 12013723795)) (node (lf 16443220147) (lf 7379400274593406222360) (lf 16443220147) (lf 16443220147)) (node (lf 135804116164807) (lf 1117002666804314156) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 8707628891700623392780) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 10939367468) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 927825091357147160) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589652128) (lf 9150485880549023481910) (lf 140752589652128) (lf 140752589652128)) (node (lf 17248821441) (lf 129752305074196) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1605700) (lf 4765048839)) (node (lf 319523) (lf 954876383787122766) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 8265069172313467502620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1049465172316979368) (lf 1135017065582264392) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3539325) (lf 8117513257211776352326) (lf 42334217707533)) (node (lf 129204361715851) (lf 79172353753104) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 954855487496159272) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 76974940848136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108257235091) (lf 107212853051420) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405335) (lf 9150341748868272947224) (lf 3691405335) (lf 3691405335)) (node (lf 138003407855819) (lf 116555749425196) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 107761535320076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 107214061273134) (lf 51129237020685) (lf 51129237020685)) (node (lf 17181450428) (lf 1008889886931681304) (lf 17181450428) (lf 17181450428)) (node (lf 1892515) (lf 9298167919530025418806) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 120957285662756) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 120960372670546) (lf 40134926016521)) (node (lf 1368103) (lf 119857707090010) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 837761893560320040) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 9298167929425630068808) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 756694357259911184) (lf 134155988795496) (lf 3154239499)) (node (lf 59927477723149) (lf 9150449830861283524624) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045651) (lf 95665028186156) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 103363220307976) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 89620667564060) (lf 1677910035) (lf 1677910035)) (node (lf 3691323417) (lf 6863008534118911098904) (lf 3691323417) (lf 3691323417)) (node (lf 51133398229021) (lf 8265006131814288850990) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345000124) (lf 90169885884436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 954870335600754742) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115943860034904130) (lf 900805692213264412) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 9298059835337991585850) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 9003074047650059616292) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 103365233573926) (lf 286725)) (node (lf 121508719730829) (lf 864793393975787578) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377215173) (lf 85769423519772) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 9298113878533520130106) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1900648) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 123158389456992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628109) (lf 954855485616783400) (lf 7315628109) (lf 7315628109)) (node (lf 62129722466349) (lf 981897974504865868) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 8043681215233716191248) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 954863182198259756) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 127552476479496) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 819747502097350696) (lf 5838659591) (lf 5838659591)) (node (lf 8120705049) (lf 8264961083723387158552) (lf 8120705049) (lf 8120705049)) (node (lf 68725987057741) (lf 900815590502498350) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 93468420816916) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3408175) (lf 120957688315946) (lf 1597579)) (node (lf 1269911) (lf 107215269527616) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 8264979100320919928860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 954868679756578880) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 3211625) (lf 107764756545596) (lf 110512261177481)) (node (lf 22542605918217) (lf 9150269686876188377104) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231113) (lf 837761897184313384) (lf 5302231113) (lf 5302231113)) (node (lf 16040943791) (lf 1117015860944044108) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 1134996725959720976) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920815357025861650) (lf 8265096187314162008080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 954868679756480556) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477940) (lf 81373255860236) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84122774184073) (lf 107213658914856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486385306) (lf 9150449835259330035736) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053717661) (lf 7822284278442500816950) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 129754318340146) (lf 11074084997)) (node (lf 10805813393) (lf 116559171977292) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 8265042150715703230492) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 9298167925027583557696) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476787339) (lf 3408249) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 1044928033423917192) (lf 9150341744470226436112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096329) (lf 9298059825442386935848) (lf 7584096329) (lf 7584096329)) (node (lf 16577880243) (lf 1117009263874408532) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220133) (lf 9150287705672744402968) (lf 16443220133) (lf 16443220133)) (node (lf 135254360342678) (lf 119852807847980) (lf 135254360342678) (lf 135254360342678)) (node (lf 16846119099) (lf 115458116829196) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 119857706909740) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 83570400526360) (lf 12685107357) (lf 12685107357)) (node (lf 827427) (lf 1116992771199696950) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 91270471270436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 1622086) (lf 11208351879)) (node (lf 1400995) (lf 113262784806990) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 9298113862040845713436) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 9298086864632337252424) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3473791) (lf 129755928952906) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 7822239221555506102288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133604958691475) (lf 8265123222106065813544) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 7231790284410349322248) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345173) (lf 878304192388087836) (lf 10537345173) (lf 10537345173)) (node (lf 100617327796375) (lf 900803493190008856) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820175514) (lf 119854284357676) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067049149) (lf 8117477196528920117260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 95668451278894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 756690502258327580) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7822284280641524072506) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 107763145932836) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 954870335869190202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 7822203199355556839452) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1008908578629353530) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454791) (lf 3375457) (lf 129757136912476) (lf 92918464454791)) (node (lf 127005338443943) (lf 136352529055856) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458639373) (lf 1116985074618040360) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554371817700) (lf 1135020364117164108) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222791) (lf 89619861962768) (lf 11745222791) (lf 11745222791)) (node (lf 1360147563759845390) (lf 9298059812248247402512) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12544308438262509879364) (lf 1135007169977434156) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 900812295390167080) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 7084387477402337886232) (lf 67623924949035) (lf 67623924949035)) (node (lf 51132995575837) (lf 1116988373153185838) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3162419) (lf 8707709972986590625834) (lf 872488965)) (node (lf 1318945) (lf 927851487487967304) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 7379562406379015110684) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 105560633081920) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 8117513251714218213436) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 7084252365015470014480) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510207049) (lf 7600923341861002149928) (lf 6510207049) (lf 6510207049)) (node (lf 1076488969238724782) (lf 1135043453861691468) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422724115) (lf 878294296514854936) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 9150593946049359642640) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 1135012667535654956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 90169349013516) (lf 2056315) (lf 2056315))) (node (node (lf 87971199107220) (lf 95668450738220) (lf 87971199107220) (lf 87971199107220)) (node (lf 35738222026781) (lf 7822320290746845429784) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 9298023804341949300790) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 108861583835156) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1540156) (lf 13221601413)) (node (lf 12953329817) (lf 119859854393420) (lf 12953329817) (lf 12953329817)) (node (lf 1044945627757707400) (lf 927827290380402716) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 927851479636213832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 3187075) (lf 134153572876356) (lf 13624500363)) (node (lf 32438747504683) (lf 864770297587662864) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716463577138528272) (lf 92366493548584) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9224480056519836713138) (lf 1135026961187209306) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074117) (lf 1008895936929988632) (lf 46730922074117) (lf 46730922074117)) (node (lf 134153036513444) (lf 7084306412609045069848) (lf 134153036513444) (lf 134153036513444)) (node (lf 51133398278219) (lf 138546787221548) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 129751768203276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 123158389325868) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 927825093638864920) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 954863184077553718) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 8117333094534983532580) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 134153707094086) (lf 13356032135)) (node (lf 10773348923201055662114) (lf 1008922877850550356) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6241755211) (lf 1008892085954936860) (lf 6241755211) (lf 6241755211)) (node (lf 16846266603) (lf 9298113886230101524552) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174300680324) (lf 92369916026920) (lf 127557442535506) (lf 79174300680324)) (node (lf 59926403964965) (lf 837748700628860944) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 9150593959243499175976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 7231862342004387381256) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295441557) (lf 107212853313564) (lf 14295441557) (lf 14295441557)) (node (lf 135252212596902) (lf 1008889885857513496) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332555817037) (lf 136347495825452) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653501) (lf 120955675049996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86322065875085) (lf 864791194952532022) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 7822176177757792567324) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9298023806540972556346) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 111061680865316) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 108862791794726) (lf 1335429)) (node (lf 270359) (lf 1008908582051905594) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 819740899189112860) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 7822320312737077985344) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111943) (lf 3514795) (lf 134156257230956) (lf 110512261111943)) (node (lf 127005875364007) (lf 6715299469142098378768) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 7379517376979811090472) (lf 5302214727) (lf 5302214727)) (node (lf 138554371817700) (lf 1117009263874179148) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1140973581) (lf 954870333050617872) (lf 1140973581) (lf 1140973581)) (node (lf 96218677297294) (lf 981863889644388368) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206611) (lf 927843783054671916) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147497) (lf 108860778528776) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159239) (lf 954855490918711336) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8264979098121896673304) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 9150539919346505515054) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 120956211920916) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 129753781469226) (lf 1409392645)) (node (lf 6509830173) (lf 1008916278633300040) (lf 6509830173) (lf 6509830173)) (node (lf 4899528713) (lf 8265006121918684200988) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 927847083871420480) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3457393) (lf 129754989428796) (lf 1138699)) (node (lf 7046766601) (lf 8264843985735028801552) (lf 7046766601) (lf 7046766601)) (node (lf 6510206993) (lf 9150449844055423057960) (lf 6510206993) (lf 6510206993)) (node (lf 7852679251) (lf 9150593980134220103758) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 837759151089598488) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 702645107706527768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1540295949585891398) (lf 981894675969933356) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 105564055535660) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 900803495874592792) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088905760) (lf 8043681236124437119030) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 17249050817) (lf 115458653700116) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3195205) (lf 134153036005436) (lf 1105927)) (node (lf 15101075617) (lf 13087146060) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 85769423781916) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 1008916274136842312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944059559941) (lf 3416479) (lf 9003074065242245660740) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 963849490866208784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 927833889731887144) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087124272316500) (lf 1135043453861691504) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 1135014318682636312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134153036398740) (lf 7822176175558769311768) (lf 134153036398740) (lf 134153036398740)) (node (lf 121510733439179) (lf 1117005965339246636) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 136352529055788) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150539907251877609496) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8265123229802647207990) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 108862657576996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3342675) (lf 129755928952906) (lf 13745036271621)) (node (lf 11342749829) (lf 1008923977362178134) (lf 11342749829) (lf 11342749829)) (node (lf 59928551710789) (lf 9298275991627431346204) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9298140907827865796680) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 878285499884830736) (lf 129757136912476) (lf 1171471)) (node (lf 33538124849165) (lf 7822284257551779889168) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 95662612267052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 93467615510536) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 981891931620196380) (lf 14295408773) (lf 14295408773)) (node (lf 4362526761) (lf 7379481339386699038744) (lf 4362526761) (lf 4362526761)) (node (lf 68725718605909) (lf 7379562416274619760686) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 8707854071681992327180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 107214598144054) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 9150341751067296202780) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 8265042167208377647162) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 129753378816036) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 103365502009386) (lf 1335431)) (node (lf 1288047087359016974) (lf 927848738507571264) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127007486189767) (lf 7084387479601361141788) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 900825486107148352) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3260771) (lf 107764085456946) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 7600743184681767469072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813011087502) (lf 8264961092519480180776) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584210991) (lf 119854284357708) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 89619862257680) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071952929991475342) (lf 1134986279256686608) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319253) (lf 1135009369000722476) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 864774696439644184) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 9298167915131978907694) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 97866467393556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 107764085456946) (lf 4630683653)) (node (lf 4362346513) (lf 1117002671837872200) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 900805692481929244) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9298113881832055013440) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 3277173) (lf 108864805060676) (lf 9597722763)) (node (lf 128104447385737) (lf 756683907336044560) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167980561) (lf 7822320299542938452008) (lf 5167980561) (lf 5167980561)) (node (lf 16846332147) (lf 8265123246295321624660) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 900827138058944536) (lf 14161207443) (lf 14161207443)) (node (lf 12013838485) (lf 702645109854011416) (lf 12013838485) (lf 12013838485)) (node (lf 118211661586583) (lf 1135017065582231596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 97865930522636) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 13086851116) (lf 3959644171) (lf 3959644171)) (node (lf 68723570745373) (lf 954846689524023320) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589652128) (lf 9298059833138968330294) (lf 140752589652128) (lf 140752589652128)) (node (lf 1157563659344150720) (lf 134150351650836) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 120959433146436) (lf 9597689991)) (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 927827292662120476) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150634525732254580904) (lf 7822347338732888768584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 24740957888517) (lf 3359103) (lf 8560235114981610897478) (lf 24740957888517)) (node (lf 129205167022219) (lf 1116971880478507024) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092925651) (lf 9150539916047970631720) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114419) (lf 76974940848136) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 878297595318222876) (lf 10537312403) (lf 10537312403)) (node (lf 3691307031) (lf 9297915701458217795608) (lf 3691307031) (lf 3691307031)) (node (lf 120410684874907) (lf 1135023662652096556) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 8117450174931155845132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 954858789453594670) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441906336) (lf 9150593950447406153752) (lf 140750441906336) (lf 140750441906336)) (node (lf 1990891) (lf 1116992771199991862) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 127554355527716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 127557442535506) (lf 40134926082057)) (node (lf 30239724216359) (lf 119859854573658) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 864783491727196200) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 1117002666804641864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239495) (lf 878294295977984016) (lf 134156257230956) (lf 3154239495)) (node (lf 11068532865973856059428) (lf 9298023783451228373008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132995624981) (lf 1135002771930857516) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 107761266884616) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910023) (lf 107212853608476) (lf 1677910023) (lf 1677910023)) (node (lf 8120623145) (lf 7084369463003828371480) (lf 8120623145) (lf 8120623145)) (node (lf 68725718605853) (lf 900815588086579246) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 8117306064141126238228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 1008913531129298998) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 85767007600668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 954865381221695546) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 93469628776486) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 107763280150566) (lf 90119)) (node (lf 6936696433977169445004) (lf 900822190994817082) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853765) (lf 1116978477548273692) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 8265123232001670463546) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 1933420) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 1117015865977405536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241755149) (lf 963862685005742120) (lf 6241755149) (lf 6241755149)) (node (lf 68726792233005) (lf 1008919572671742028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 13892722831) (lf 13892722831)) (node (lf 61026049810471) (lf 8265042144118633463824) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 1008906378532012076) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 129751499767816) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 837761900606865448) (lf 5838921751) (lf 5838921751)) (node (lf 8120508441) (lf 819738702581776408) (lf 8120508441) (lf 8120508441)) (node (lf 53332555702301) (lf 9150485876150976970798) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 8117333085738890510356) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3457327) (lf 127554758180906) (lf 1335443)) (node (lf 1269903) (lf 1116999922857476160) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 837755300114546716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 963875879145537600) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261243017) (lf 3309929) (lf 9002893916859104002108) (lf 110512261243017)) (node (lf 57727112241189) (lf 9297843639466133225488) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510207053) (lf 9150422822457658785832) (lf 6510207053) (lf 6510207053)) (node (lf 16040911055) (lf 1135030259721961548) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 1135014318145765392) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550856883) (lf 954842293356625936) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364932) (lf 1008911876090232876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437736) (lf 6272631652368769122316) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88520954912905) (lf 1116985077504344104) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 9298023787849274884120) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520916) (lf 8265006136212335362102) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 107762072190996) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 107764756545596) (lf 13221568645)) (node (lf 12953329821) (lf 116561319460940) (lf 12953329821) (lf 12953329821)) (node (lf 128106595131529) (lf 900805694897848348) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205353373736) (lf 1116998268758130752) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624270987) (lf 3424633) (lf 120959433146436) (lf 13624270987)) (node (lf 127554691580040) (lf 783705503087034384) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510157841) (lf 927833887450169384) (lf 6510157841) (lf 6510157841)) (node (lf 16846315731) (lf 1135023662652325972) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 963859940656201752) (lf 1220629) (lf 1220629)) (node (lf 16443220117) (lf 9297861658262689251352) (lf 16443220117) (lf 16443220117)) (node (lf 135254360244374) (lf 123151745384492) (lf 135254360244374) (lf 135254360244374)) (node (lf 2072701) (lf 1146892) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 119859854393388) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 1116976278525280280) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 8265069186607118663734) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 93469494558756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 120959567364166) (lf 13355835527)) (node (lf 1466531) (lf 1117005970372755534) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 8265123215508996046876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 8043735289215570313288) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3506559) (lf 134153975529546) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 7896026197850478526480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 981877085260431400) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 81372987424776) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 83567984345112) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020317460381850) (lf 123152819290156) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719085) (lf 8707773006888699510796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 107214061568046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 6715371533333206204444) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 8265006138411358617658) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 8707745998485074772004) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 129753513033766) (lf 1106053)) (node (lf 8117414155484147122316) (lf 963872585778118714) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 8264925057125391384604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9150593969139103825978) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 3408225) (lf 134155183489116) (lf 110510650499207)) (node (lf 100616656707719) (lf 1135043458626453624) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 1134999473395957800) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817700) (lf 981901273039798348) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892706439) (lf 107212048007184) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 927820693310636048) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 864793387331960876) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 11584825526706189451290) (lf 7379535382582227583000) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725718556701) (lf 7822347324439237607470) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 108861583835156) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 107763548586026) (lf 1409359877)) (node (lf 2214830105) (lf 954873083104755784) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 864776895462899740) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1116998268757835840) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 9002956967253887303740) (lf 7379454317793297612932)) (node (lf 2751766537) (lf 7379400270195359711248) (lf 2751766537) (lf 2751766537)) (node (lf 7583948873) (lf 7822284270745919422504) (lf 7583948873) (lf 7583948873)) (node (lf 62129856946281) (lf 8265096221399022469198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 89620398571544) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 1116971880479064080) (lf 16308986035) (lf 16308986035)) (node (lf 9003002017000365523092) (lf 109956263641132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 8707601870102859120652) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122707067016) (lf 100066497314860) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723839311931) (lf 7896107267041817853976) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 900819986133090358) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8657838145) (lf 7748542319452104507412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 120958896275516) (lf 11074183301)) (node (lf 15100813465) (lf 123156241842252) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 954848888547278876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 954873077803089992) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 9003002007648207601732) (lf 7453250302387237781643)) (node (lf 58827026571307) (lf 900799095143497744) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 1116985074618302504) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1117015860944175200) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 1008913529116033048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 7379454317788934766616) (lf 134153036513428) (lf 134153036513428)) (node (lf 67626206978131) (lf 954876376337989676) (lf 67626206978131) (lf 67626206978131)) (node (lf 68726792364093) (lf 134149814779916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 10939662380) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 8043735262827291246616) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 9150539923744552026166) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8707628904894762926116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 1654858) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 116561319690324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315497035) (lf 9150593952646429409308) (lf 7315497035) (lf 7315497035)) (node (lf 15906726091) (lf 8265123239698251857992) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798154) (lf 10939293740) (lf 129756465823826) (lf 85771571798154)) (node (lf 33538124898317) (lf 9297996761853464100880) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 9298167911833444024360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 90169080578056) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 927848736091652124) (lf 10537312389) (lf 10537312389)) (node (lf 135252212596886) (lf 83570400264216) (lf 135252212596886) (lf 135252212596886)) (node (lf 68725987057755) (lf 138546787516460) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 127552744914956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 878307492667850806) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 8043537106642709839900) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 900822185156345914) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 115459727441956) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 115459861659686) (lf 1597573)) (node (lf 270351) (lf 102265521045562) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 7822239228152575868956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7896107289032050409536) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3539297) (lf 7748479285549995622450) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 7084234350616960499728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 819747496258879528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913375460) (lf 1135023662652096588) (lf 16913375460) (lf 16913375460))) (node (node (lf 1140957193) (lf 963859940119330832) (lf 1140957193) (lf 1140957193)) (node (lf 130853629149350) (lf 1008885487811264528) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330785941) (lf 1008908577555300396) (lf 121510330785941) (lf 121510330785941)) (node (lf 8658034805) (lf 8560181037701221892104) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 9150422813661565763608) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 9298113871936450363438) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 127553281785876) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 8707854088174666743850) (lf 2483134469)) (node (lf 2214797329) (lf 1008916280780783688) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 864776897878818844) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8265096213702441074752) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3482023) (lf 134153036005436) (lf 2885787659)) (node (lf 92919941079177) (lf 9150287701274697891856) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583948817) (lf 9298023796645367906344) (lf 7583948817) (lf 7583948817)) (node (lf 7852679219) (lf 9298167932724164952142) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 12013707411) (lf 12013707411)) (node (lf 12685041829) (lf 6715317487938654404632) (lf 12685041829) (lf 12685041829)) (node (lf 1540295949585891350) (lf 1008916274136809516) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599019) (lf 6567806579146423091212) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 109962102112300) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 9150485864056349065240) (lf 35738221912093) (lf 35738221912093)) (node (lf 17181712604) (lf 8265042165009354391606) (lf 17181712604) (lf 17181712604)) (node (lf 17249018081) (lf 8117513229723985657876) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 108864805060676) (lf 2617319431)) (node (lf 1335331) (lf 136352529055820) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1116978477548535836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 109958679593032) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 3441021) (lf 111063962566726) (lf 24740957921293)) (node (lf 102816082649227) (lf 981863889644126224) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 9150512894450206359592) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 6051162634893771505672) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 756694358065217564) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1499191) (lf 8264898033328603856920) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 981901273039798316) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 8707709956493916209164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 138549404860460) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253865304096) (lf 9298113859841822457880) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1990887) (lf 1008906379606097974) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 111061680865316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 134153975529546) (lf 22541666230281)) (node (lf 15369314469) (lf 1135024766928781398) (lf 15369314469) (lf 15369314469)) (node (lf 42336231399437) (lf 783718697226567720) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1008916275210747976) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 134155183489116) (lf 3154255887)) (node (lf 59927477723173) (lf 8265006115321614434320) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 954858784151683116) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 1008895937198424092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 783709903146827800) (lf 4362526745) (lf 4362526745)) (node (lf 51133398294557) (lf 864786791067549742) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 90169885884436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 927848737836482614) (lf 103914654638229) (lf 103914654638229)) (node (lf 55531042054213) (lf 9297915703657241051164) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 900822187572265018) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 134151425392676) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 107763548586026) (lf 1597575)) (node (lf 1319067) (lf 954868685058244672) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 7379535384781250838556) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 9150485886046581620800) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 3309923) (lf 115460666966066) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 7822104113566684741648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130855776895118) (lf 819747498674798632) (lf 130855776895118) (lf 130855776895118)) (node (lf 7449927727) (lf 1117012562409111628) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 107212048302096) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 8265069165716397735952) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 900825483422728236) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283625) (lf 129751499767816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910037) (lf 92366493253667) (lf 1677910037) (lf 1677910037)) (node (lf 846779546229620890) (lf 7822284261949826400280) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103322218709) (lf 8264979114614571089974) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067569) (lf 8117369114535909539860) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 108863597101106) (lf 4630814725)) (node (lf 6509830161) (lf 1135017068199903304) (lf 6509830161) (lf 6509830161)) (node (lf 7047028745) (lf 7600959364060951412764) (lf 7047028745) (lf 7047028745)) (node (lf 66527500509225) (lf 8265123235300205346880) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 3309941) (lf 111063828348996) (lf 10403029131)) (node (lf 92919873962120) (lf 7600815242275805528080) (lf 92919873962120) (lf 92919873962120)) (node (lf 7584096333) (lf 8265042157312772997160) (lf 7584096333) (lf 7584096333)) (node (lf 16443662547) (lf 981901274516242516) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 89620398833688) (lf 12013756563) (lf 12013756563)) (node (lf 16443138213) (lf 7822122132363240767512) (lf 16443138213) (lf 16443138213)) (node (lf 135804116164759) (lf 113254932774956) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 103363488743436) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 113260637044780) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 963853888912982040) (lf 12953559227) (lf 12953559227)) (node (lf 17181712544) (lf 954863182198439990) (lf 17181712544) (lf 17181712544)) (node (lf 3162371) (lf 9003001981259928535060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 127556503011396) (lf 10134560903)) (node (lf 417827) (lf 1008919577168183374) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 8043735265026314502172) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117020816129196200) (lf 8265069196502723313736) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 42334217805837) (lf 3383707) (lf 127556637229126) (lf 42334217805837)) (node (lf 837765199679471754) (lf 1134986279256424464) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118211795902611) (lf 9298113868637915480104) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549875) (lf 8707493781512778776584) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 819738698689380376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820241098) (lf 1008923970718318636) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245789) (lf 8707745985290935238668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 954870335063883822) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441906336) (lf 9298167903037351002136) (lf 140750441906336) (lf 140750441906336)) (node (lf 1925315) (lf 7379562422871689527354) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 129753378816036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 129756465823826) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 1117012567442522202) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755205) (lf 900812289283031080) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 1135017065582559304) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 89619861700624) (lf 9003074085033454960744) (lf 5301985295)) (node (lf 11068532865973856059404) (lf 900799095412162576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158341) (lf 864791188308672556) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 3691192343) (lf 3691192343)) (node (lf 8120623129) (lf 7379517368183718068248) (lf 8120623129) (lf 8120623129)) (node (lf 53332555767885) (lf 7600959373956556062766) (lf 53332555767885) (lf 53332555767885)) (node (lf 9335178535360133824700) (lf 91269397528596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 100066497790006) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 927827290380140572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1008908577555447866) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 6567806593440074252326) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p36568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1344442888711be23543f6887d03ca085610a8536a44f1e9c2c18b4b046a225c0f287f590a21fd28c5c241231547760df873321e713442a84c938e760e825bec047081d2d360c6836a918f23244634b4b846a160c2da498b93162df45a6837916952df61c2837f1925262e1c3837d07062df2496d0f3125a0e144c550f3870e0e0c49d50cf8c4e1962857c0430151429e30991dc9f7f3efc867850121e532861f2803d02a6477c20044f18d9613c25c4cca11711346e1f983ed0a5930a668d8c3918520eac6034fa59f4a42bc28090a6a103418c7cd850121012e9612781ac89e3050c2784b97974a2e5c1d58b70935326a4513838112a5462e3d785b523160f5a6f5c3f10cf617a268dcdeb1a560eb468d52258bb2007c14e5223849e1ecc2dd5221808a01840544dab849e16ea650cdab07020ddc6504dab996a0dec6d5521f80a610425c4cb8916b60dd45d2521da41e090c112820aa43704e42795219a422484a90bcfef09f23f9290ac33500560b5c0e683a4a427018414e52118c5e18ac3cc432384be0c8a907c243035137ae1d883b71bd5483617d8f28a4170fcc09c84f0a4131cec1d1520787e613c2902cb7f06ea2e6a901c60d01e5480630d80590c860214453c8a70fab222c3ea51ff86e206340ca80aea0ef41b424a9076a3fb098c3138298a3f709341e683dca3f303dc18651f78e760e928fac67b019a0b928f9c24707b147c679a8f3f05e23d327bac5f10c853d9e18b8f658d521a942f443fd87ca0ff27afcaff187a035c69744318862432421b90bc886310f421890de9ebb3d947af8f5d08ea3dd27afcf651ece11cc7af51ef887a17c420051ed84c20dbc14f4f6788f23d967b38f6509163d62860c487090611c486051eb8f261e3439451e99d3a3aac2b78ea2a3cf063c2a247cf87d219a43e782d4a3cb087c11281aa85ab097405d82d490b7222c42d51e3843e08940d847e791161f9a8f0c3870da9477e42e87e990861fa28eec05301e544be318912ea3b71804313919ea3b3041c24f51d78f7609541ef51d58d3a03dc18551d391a6235445851d1820a04928e7c3cf239b1ed41ef51cb87720f5a8b2c5f90cce097405b916505a6472640a8800a38f20b43f151c5a33e1ec43cc51c384a6466a8dec7bb2379470618e80c7022211928dfc0bb05a520b6466882c825304a434186851d4d04a66a386811ad5048e0948223024546f612a85be9fd3041c0904fe79fce17f42fc90d49fcf3f9c2fa8fe8836717a436d868c835f06bc11081b2a377050c27a408180660ffc04091b98fa621528dbc60701e546d601983fea3670fbc0338111085146c630391af809603ca8d6c0c308c546ae0e381c308c546a634b802b038208aa8d3c4cb09662c3a8d2c8451047237c41151a3911e1fbe46a87eea343063c0d8519f8e6e1cd42f4519d84a2466e082812684f319cc35640f384c209e2077c0ef002203ca14dc263053546660618464a25f098c89751978f720f828cac7390b3a1df28c9c1b90aa545160889144a323030c23344e18e7a13842b1518f8c0246363378690a3172134449c8951125462602481330055461e0c6824d0361461639981bf0721460e028840c84231b943bd420f841e087c108518187020dec6d142718be609c28bfc24b036145f6137917b810645e640187d3919e1f4a395c2530f7616fa393c72b0f1e1c9a8bbc25904e145d64558804a2e700b4244811701c145c63ba8692a2cb096401b9164a2df090c0d6516d81d245ae0f681f5045545a61cc822a90af0ffc345885711572304455516783f60474074516585f209ca8b1c70f03320dba8b0c1a7034a08aa8afc5fb007a142c201515d8a0604bc0aa515b8bfa09ca8acc70f033215128abc8070fcb22b43f251558e3a1c7c3cc5153809a10328a8c22304420c6c3cb8370a29f1ce42b140b3818203a2058c0b3001e02c28a6c3f10cf6033423251418e860e82002c00500064502099c135026608aa8a5c1731f2545263b88692914b20b446688ba901b22944065147987e30248a2c6ab093d3f361788fcc8f032ea45b2868717711dfe3bf878d0f01450e035802aa2831adc191513f831a06a2431c81310bf222c43147c18f82217a452c8cd114521ae1f6886a902b233440a48199032219a439c47920b921860c7822a8f971f2c43947c58f8a2292419c7cb106520663e288608f9f115c3e78818901f233c407486b8c1e149420847cf8f9e21aa89ec7a907ad1fc640f88b70fe120c6466880c902f20c44608816a277091407382088d2f064c0cb802a8d271a5c2e68692a27306540c8802aa26f041c081802b09c6158c2b0867708c944d60c58189005544ce39c9131838e158a897c06d053944b612383dea257086c39883930eae44a641c88df11a1449e04680990055449606b8118a2473cd417c9028a2430be47a7511f848606340d8511d8386071c23341f983de07e4115511b8446089c106426f84b209ba88cca4d09a2292288bc78d222b07141d15113a0a61ac48285111a08a1ac48215109a212397c886910f9caa132c57f510d898a12bc7435109a2123a8c58c84c71cad4426884910b9cee13045845109897212f42528b1e9cbf12ec25f84a91cbd441e0328069045544160268410a2070bec1788f34a2030bc417b8fc6891b44047b8848d21e94406247848b1ed9) (ReplayFast.packedGroup 6 0x6dc1d681e6a5e30eec3d183d685a70ed416952ef8f2a0e92976c1b70e620e4a975c67105c14ba63d192e787ae1d5c45e8846a5cb0b341c952e38f761bf2970c04d08154b7e18a831b0d4a0b9296ec80b10b94b6e11481a8a5b316542dd51378e6611542a948a9a2720dc244cc0a5024520563a285668dfb09341f0469f8dfe061c29c42d38e6206dc2c487a1046a223444788390fde22f41c9839103ca079c3ab8755226e02dc33386b7025a036434488a9102a20b444c82d306461bf434f889ca5af092c08f52d5809203aa199c73f0665236e08181268667072419983a68feb1fd446d52d3820e049a968c1bf259f1ccc1c952cd854a0462965c1bf0aa54b260c68370a58f018414d52c5888a049a961c62705354b063058408a5534aa41eb52bf849216fa95ec1c70ac94aee31884268243089c09052b9837215f495bc72f0aa54ad63b88530a50b22bc4118839250a0c2a895c7310eae44ac468882306154ace0e887450ac94ac63cb8546a55f08cc956c7ad07ad4aae0838124a5531f8442652a7820a0c62952c5a3250d4a8e1eb8301103e212a950c7af07ad4a7e8d181e6a53b06340d6529b836e079a94cc041252f030c078529589023d02949c7390ac94a463c183d6a51f213c45c528d849e16fa945c2530b754a2612985bea50f09242dd528584360e4a941d229015943ce0dc872f21e54a063558318a10348dc840527f8c0a10223e5c7cb10b149f63978550a4f708a40d852798b6a1d5c93bc8bd111d499e1568fdca4cb22f43ab525d848e0f82914c05d00be08aa90cc6010cb1485610e88a0a41b006405452018bf649728f7c601219d476e20d8546a3271cbc8c951c18f4246fe2c485b4a36b3b6c78382f31de945b67a5909105e6409a8b3c68322cb035c7a6515b90720e4289bc7550bea1d5a892c26724292e260809136935315dc914492d809245b20d9c6090365215e1f2885691d3098c93348e784c6499210ac6f90429239621b920091c7098c90c408187ca020246fc3f1238123563d385b491a708c489248cf806647ba3e7c0bb0f9d233649689a888230fc420848c985ee4832460c98b171122de13191da912b0be48b2488b87ca46d2444c669237d214601d915a84e3096413844d98082459a108c7b1042109ae12c826a85a70974169441987ce1062143c25b050d0a0e12d8282850b096c142445787d2115a136c25904d909ce12c8272864b097c19243ff87ca0ffa1fdc3e507f5100e1f28402882f0f9c20b43eb87d613623fbc8510fed213e428884e90572144415482190a2208210ec89504391fce44a87f29087225444447e1912a1f82405c84310151f7e42187de8faf210c3eb4837908620da006c88b00191f7644587dc916b22dc45a4827916e209a40fc8b7103d21e6464887890ff232443f48bd91aa234a443c8d5110d21de46a88769077235441d481d91aa207244ec8df11391f3646f87cc910b237c442487b91be21ea41cc8df107122b645688bc90d3230443447d991821f62436c8cf10d9226646688988f7f23343df486f919a21ba3c5c8e50f152386474878a91bb23843c548a191ce1e2a44fc8e30f15227646e878a8b9322742e4489b9136172244cc8990b911ffe45085c88ffb227c2e4421d8ffa08723fdc7fb04391fde3ff821c8f9b1fdc10e400d8f9a00323e4c7c900191f1e3e3800c8f871f0c00647bf8f7e003293ac0510a4249ba886c4bb221911661f4845889af0fac26b525387da494a91fc241247d48c615b9230a45f0ae49174b7d87da2df2910c2b72441484e1319212a20b0fb4882521f87da487a6f5c2651bd5486e1f9921a85ab19a416a527384a247428d5c3f1235546b61f891aca3771b2c8dd519187e246428afc3e522bd46661f89198a3070fb48c1515387da454a899c59d22650b7e13282de85c7099417142e184ca0b82938c3f12209103e1f6840e881b0fb4206440b87da102a937c3ed082110261f6840888d30fc4234446387e2118a230c3f108c113b61f984ec853b098c14e429984c60a6214fc263053d0b9613282e489eb0fcc27a44ef87e613ba14bc263052d109e1f78426866b099c19a42e784ca0b9a214c3ef085110961f7842488430fbc210442387de108a232c3f108c9119e1f8846689e70fcc279511d87e24472926c3ef2499489630691aea3eb09948fa45e78bce48928e7c247239d21ae028886aa4db049c935c06505351fae46487eaa4d30b347e35267852e0a743158318a4cb44bc14e8627089d498e18a810d020a02a23fcc7f90439477e01e840082ab05548ef84009103225444052618496049a92fc1c5040d497636a925b880222fe42d88bea4b304b46505257849a0f7a92ac7e7117d494e3058410a4a3093c0d8524f80c201b4227524d80da18c4214524b84ce1cec39a8334a4930434084802a88030f942005247802e174407952458bb2007c14d52438e0e49060c6836ea47f1ebc2da523d8b3e16ea8d3c4bf234d48ee7ca904f03b23d2291cc3ad246548de91b850309fe3e9a91bcfb50a16430a902d237240a2d3c1bb8c94a40b0e049025237973636841bd8ca889e30fcc2785235876e48ce2c1918aa463098402292130b9603ca917c2610c4e46dc007829ca45b08cc1d6922b836e079210ac7a723ba1344442888711be2354446887d042a16d2914c1b723ba)) (q (ReplayFast.packedGroup 6 0x22ec8f08152a8170dec1be940982a6495436a54078fb22012a02c0c105bd455e0a9915704e1500e21b861b00b21062a00c60f16f94ffe05381b0a7fb00ec0a9915722ed4fee217861b1ee94fe63128426900f09cc36a88ad100d4fde023844708194fd6023926ea7e718145be53f182da06b29f7c061052d4fb6398889ca7d74b74137530184ca098c18b50e389a211542b990e28d931b2498053e98e621d5a9f3c0d90462079a9f2c60f22a54f8e3c885bea7c319c434653df8df2060429c53dd849a0f629edc031055e17f49ecc08527af45e48bb43fd80ae00cc04291b907f9450e115813d22854f560e887450ac54f4e3d886e50e494d6e3d0935aa7a31edc39253cf8202040c01553cd8b424a1e3db9286a793025c045802a872306dc3988390a69b09549a653c58f6e16fa9d7c251232d4bb61de82cd25d905ae128810502d64eba9dcc58903cd4dee0c086f90a6d49ce1578fdc9bab3f7c158909082d705ac3cdc3cb23e505ae128810524e603046ea831104ca1e6c0b583e107b21e3c1df82e50bbe4624020919ca31344e4015832906dd375618d879107be0efc96f479b8f3649cc0608265020a09446ea83df0f1a1e4418d85e7233a010403092130056175417281c9065a0e8a73ac6970a8d37563cd9273018204141df92df05ca175414e800f01e11e6e3cd919c9a6b0304132918897b303040784129a78a04a46b34b2d80960b223cdd273018209441ec83bf05ca177c08283e10f220c6c14583cb07521ee43c6879b237a4d24165826501a24eac02080a1014a449c09e8ed3165a4ee469a8bfb098a3012596c25107c21e34082879106360a2c939804107b20efc06082e50bbe0994893813d1da602949a7934907960ea43dc879b237a03449d5830317b24dec5964bd9814a02848fa82cb1cea37549e48731228e06dc976884110721fcc4688bd90eae079c341822f17b5451e6368c45095e316a73acd351cea3b3626284ad18b939d68a38e098966311a69ac235279639d42c485b5111a223c41c88bd25da34d42628e089ceb39d42628ecca79708d40dc8571253f4a7c2da53c997be0dfc6ed4dd5972a0dfc6cf4bd98ad215f49e48bd906fe37529e4d1f5013202341328ed30aca0fcc09e80c9224d4f1e7a582f91fb94f160948ed10d0e3a8a9dccd6916da0dfc6834ed3a3ea09942b380c903960b942ef802a9a6b3b4c9e28d3517f6344439781b907253b4e6fb8ed32772311a9e2c68327421d5c3988df2a7873f6484382f91e8d4f061589084a77f06642a453bd8382081a09ec141027a08aa981d0e526063dc29ddc6850d0235c2635c5850b0e15b463552cf83724b3a9dcc1b707254ede26d8540a76b4ed42c2858916794ed65e48587168d23264649086a76749040c6833903594ec62c285870afe31927aed0c11eb94d9e2b6868521e93b4e398872f1c112cb659693ab1da60efc7078731079631bc0db8d6907520b2c1c988391d9e2344341879f26ce1d5a9d5c3cd26192cb69d58b2d04a204149d7c3190f220f829d6c00f003203c29d5d28102264e6a9d4c2490b4216e29d3c7a30e5e15e497353a5838a08aa9d1c1c507494e863d586830e5e15bc3ab539f85120c72992c2e30d464c929cec4bf09663a2a9bcd3791d9d4e6e9cd8ecf165e12d475c539ba736132c25b8eb4a7372cb42598b22a7331aac08884a0a70b4e146b653979fa23cfc175901ca72b0eac16692d0a727110c22082c8a723132c73c538f83ee04ca9c6c39327120f5a950c2cd07561ccc0df92a127170e4c9c4c83b108d4e1e060930aa70b35a42658adca7070294093530b8ce20b8a40dc69d07560b3417f881b103e208c425830b042e4ab21e4c3c926154e0612092a0a6ff20e41c9537da6f63b3c72f8ea4a6f74ddc9bccea9094e3ae29bbc4bf098a39629b9d373165a2cbc25f8b1aa6eb07149045373a6e613042658ea8a6e73b3c2618ea4a68b035c794466187264d140f3465f8cbe172c330416b821a0a4c18d415b82b605ac0155371808203a29b7c4db0a894db602b8286a6ab1aac9aa536b8cf20b929b4c72f0ead4d9e9b38c6f0b223a929b3c5890b0a315a9b2c04301554d8e0c8836aa6c30c7c1b9535f8b0208ec9ad535d8332151a9adc5b524ee1d52895c2cd22554d66924831aa6af0fcc1f88560a6ab044418d5353859a47529a8c1c504154d3e8a291f525014d363dd85bca6971594113849ea6930f843c7879126794d1e3fa81e6a68b1fcc4205343809202ca9a0c8390f9a0e440bc831f06dd4cfe0dc855091371f1444d533b85120c5c18a879726754cf6144831b267708a41b8533989b64562940c11125014cde3ef885ca66b1f1442a5333809a494a998c043245200aa997d22901514cb693b85b4a657089c0935329808e102a993c3b726314c9633d849ea647071c2cb820ca6430404092531f84a61ecc2df531d8296078a98dc5cd23214c661eb81e7262f1fcc4265315a5ba1002989c2230b7d4a963d992a48f9307040e1912682fb039c8d4417b82fa05ec19188330f914c460e081c300554c3e0c78546a61b09448e6530b838a47da984c1c102be082a983c78f0f261df27a1cf491e8211cc7a15305859a4072981c47720c14c063628798a5ff1a8418552fd8c861f1440152fb8f220c6a97cc03901c54bde3a183a4a5eb1ce42ca877ca5e7) (q (ReplayFast.packedGroup 6 0xc52a9ec3110d5954ee0829539848a049aa9bc0c101d954d66a68d13075e3482a99c019015554c61d293a3039a03c2a97c04101d954b61228206aa57322c666868719e554a601e850b0d6e4802a93c063084954862e685cb2a41549665b83bd17d1548e122811ea9b304b4a6c552186220a6ca8fc01905c5547606482e2aa370c44170551995562b2c1da8ade9713089c5c446d78a061b5a344c5f90d11215e2fb88568dab17bc36a407f855201fa320c5ed0c81200e2f88802a78f4f1c84853b9846a4ee29afc7a126bd53ee31094faa4e7131c9394949846a2522a3fc5ff28fd545e01d9176a96700e4a5954658bda519289bc1bf226d43ce2bb90f2aa2717fca8954f3832a53caa8ac3b7255d0e461da8390a5e308cc978532384924c8a467c24f234121463d9923c87cb0f94467425984b22142a78c04529e147ee3da91faaa2700fc1ff5511843e089c09254c78be2531aa87c04d252d54362ff850728fd542e96f82deaa1315ac91f54cf8be200fca67535d8e1e4d72a83c6210c461e629fbc60527ed54163029152aa070afc30382c6aa03030405e8318a9ff09242dc54fd8bb2174432b4f159e2a10ec21a90bc9e2b3c542168f0ea9f719ac30085e8a9f318a421254f780ce08aaa7ad4f5098e131425c8b18a9eb53d459584bb162d53d626484bd1d4553ce1478370a4e713042658e569e2f0ad49394f119e06045c7a34f0d848a040c115443188623c3478b84331e213c362188f0d1e2f10e42168f16a9e30af48db54ef820e08aa4a4c5710b69251e4a389490bd12a46119823d04722a42a76c67b019a167423354eb8d4617a2993c2350f5e4c9aa74c6c10de951fe01f947ea9cf030417254e58f621c8237ec7b90df9538e39d8327078e0e8c112836aa9c31bb439354df846a0792979c23325e553761bc837717b9536e23784951d11502e2f7871923c2502aa6cc6b70645535e3d393caa3930adc056488984b221448e48888a9ab12a46695431805e50c2a69c4f70c1e44128abc2b30be6455c00493d8a9a307fc96a54cf856245daa66c5dd0b9e1a52a19c03f2865219606082e28faf1f5c432549f89f211cca4f54cb8c16454a99ac17301dd3dd699a8f74a43f184c90f54c9892a4572a63c43d11150a1630e8057055a0a12a26c43d2899531637d889ca98719c417254c198ae15c475254bf80c202baa5ec05124a552ee2a69478a97318243b893e0a96f1c6c463889ea2bb016c30f84168daf1ad436b915ca7f7173417253d7a7ae4feaa23c5cb288d52d63059274a96711dc201548da91a2172234c0cd0cf611a2a58c3d10ef152be25384b3178952b65dd84bf1799495601f93eb08051b5e92a86d6a9570dbc1b8832b052217a297fc0ff25fd52a609c84f4a94f04e427751bb87e646ea8bac8550f8a21743eb88530f8245d2a52c06308454b9e3a281d1074943063d1872f25cd3d0e8608f42a577098c13082c09d9b01b495d4e09878e482261fcecd1c1230fa8e3c12d0d6e054c8e383248243087c0904ef785d63bda3f2c62508491f6e3f287daa9470e548fa54a18e72157aa4fc54d1d1d52763388690a93719ec2335499817211f407054978b4e071c2d75495838e159aa14c2b3285145ce3ee9172a8bf186c21b945ea9271cec3bc54918c3610dc3214641887e1ac4320548f8d0239a2a46c7e902a5522e24783fea9131e4c3c794878dde1de29dfc70f277d5216210842900c6114a3e5c7cb0805520e97887cd10894c661199318a90308cc3d69318a8ff100c42e880b04e551f602080f0a8f304c4a3c547b8bfe00fc13954798d72135aa12d42511411ffe41b87fe9a3b0eec68e5477905a0c8aa3ac5cd0bba1bd2a39c5c7064551c6010801301d951be00c80eca83b0104a0e546d80260084075546b804203c2a34c7750d29519e300865680ff015c0d0807e8dab1c6436a5175887e186c02c8641010612dc20b468984da45d4344545f80b2517aa32c61b0d6210cc3205463914e1902a30c7f711064deaa2fc495082d517630d864088af206422b545b8d7e481aa2cc3771591515e8bb92dd07fd51560ff80f0a8a736841bf8e1ea8a30804075544f8c021a4242fc033080246e404147fd90be1ff2a26c2b50066217442a87d70f8a02141bf8f7491371adc44d544b86fe0e1467f5449801e03caa0fc2e1283e0b7aa23c5d50d1951163788692a887182437a85dd0d1951063b7868ca87f172ca1ec5d50d2150ee09b8334a8730dd46e754378c121dbc37a5435915a1b5292cc50b24b1200e01f880322ed4fee02c8084a7b300ec0d082af27b1147635f81390a3a481a401c8030f8a4feaa19d31522ed50c602c81a1010902de05b80e0a85f19ec06682e6a85b19a422b542b978e4bf66e2837706fe38ba138c5f325fa09c2a14c03104e1509e2fe9176a84b03fc10e4a95952a0de454b54238c6201b414f542183424f6a8abc03b0342455aa0fc5d500320a7aa0ec0ab283700640755317a62e0792a0cc60524e9505e40487dd01c550560318426a82702ec3348458a823183ca0853f3888e4fcaa08c51f2209503e0a186cb06695036023840c9b53181488248e19c8e0dfc6d4482b90562382a05c1a111c922ee69583771a151f9e35b812d28160c8c41a882d0fce22ec0a983850da9502e1bc83772811478635b812d28160c8c41a882d0fce) (ReplayFast.packedGroup 6 0x5b5e33a82e2adab032411556d3a4220a7ab68c777068a1df2b67c337074d5b36310862b058d598637c9660ad97059407856c98486059490e820b013a02440e081c300560984133834aad8f07b407856c5a4c208a48bf56c38bca13cab60d10502454cae10f932aad7f0c9c70496bd844a0dbab5dc3f307da149ab5cd3ad053d5ade14f82c09dbb10f476e56b5809203c4b59c02102ed5ac61df91d6acff0884b3f535f8e620ecc9af56af82f20dcaa01c10727054a6e94d85b4a7731624a0193b8ad5b040407856ab8cea0b82b54c019021a4b7ab53c4af09763a32b52c59f26995a8e02580b2ad3f0f14b4f56a1866e0b22b4fc32f22295a7636f86cc93df052c913493b92760dfc4f75639851258e2b1bc6a50d521e5c1f996371eca098c1b9569ba90a1122b4cc32b2d095a5e4dc89b70bd15a5602480f0ad27188432d5691814e58fab47c26304c20afab46c5a307a21df2b45c5d70bba1ab2b2ec3cb23ad355e89b87332cb9353e6a78d4108aa355ab44c2210a8957d637895f4ad0f46bc079804502454e8e0e293a2ad0b0dbc1b68195053554761d0951d07455a0e0e682e2ad0308a4093567f84520492a12c17f0df6509226ec4dd0a8959f632b82c8acf705940d75679828e078ab3bc6e70e4959d612996470092026409156738bbe1ab29d1c795078a4e8cb328206ace3020cb37c7d5106959b6335868eacd707141e283270745553e378954eacd30294163566784c6099c1b656658cea2192b2ac7950f225952a58c7950f2252c2b31c41307ea113ab30d3ed0e620ed4b2fc8d10ea9597644388dcacb70cdc3bc56598c421962b2bc6210cad59563bc96538cd61a42a75c6a729d5594619783a2ac9f30141dd8d6eac9b0e148de8d28ac97005c01280f0ac930ddc6865647826605da12ac255232d58e6b1c836cac8b02948e15643838a3822b1ec2892c7959060248176ac7f05b40d7563d86560db2b1dc7910f2e1b74391544b9a3e0ddc680454187e60fbc2a048bba89622eab1cc32b064e3d9401292deac6f099c1f986cb0bd14ac611092b0a6934d248a8c28922a158d632a8728ac670f341ed4931925e24c42f449cd939627342f45631801e0064b17c1f301e158b6195836eac5701040575629831a45fab13c32b24815886b1084dd088a15141108126ac4b18e431f8c8aac470994131953eac4313742a0561f8da21d52b0ec2351559586e2bf85811a9957be2a395ef0a81586606282e29aff360c6bf84a71af94a6e44780df0fde4a6a3fcd2ed036e20ec3fc5617ac2e129c25c8baaac2f2ea42568bbaa65b4cb49f45611ac2a58446a884a51a8d584625c9610ac2b34dc69884a71a5d584e0528452ac2312b469f526da58e49b2ab3c4312ace0b0a374c7910f2e1ba2b07c14b03d158362ce92bcac171a1c2c881e90fea1d6ab04c0d917f5581e1939162ac0b06641b956038146574a0c3c1870a6d5806aac92dea807468c2da47d780b2500c3eb8082abff018c24e55fd8f4216042da55fb843e158aafcc4d10a6d37761c283771bb957de12294eeabeb16943bd55f38b3e14c2af8d2a50d2557be0c984f2abdb0a2416055eb864e3822af4c0df0b0e4a6aaf3c22506e51f4e04187c38fa61f0a94dc23507624a6aaf2c5650abe072c90355e38b0e3aa2af0c8bd1189577e01f8402a8bb0164aa8945cabbb38741bb8db8abb704ec1a855d98266066aaebc4af1c6557566ae85851a811bce20286f30c29574e0839260aba3106c35655cf827e08aaae6c19906e1572e2628ad8ab9300fc8bb55c7803602aaae2c6ef0c2956f601f95bcab8708842df4721a1f23dbc24790c88dd31ba439055c1910e211aadfc13d09e556f69f59512ab7712cc6445407806e02dca03826ea6d306e49a39368ab73094c3c885baab6f134487841eb84a64f8a0f4c1e9042607aaadac4bf1901521e3ca8791290d56ce3c8925cab6323443a951b3a49a46cc18a55af884a043418a55adaafe01b435594f8ab572ea470883851cb1554e2e685cb23a2554aad4c39506a1569e70e8db906ee2ed2ad2cec51c720de46e655a38392449a64fccb306f2327a55fcac3157e56862598ac0ab3f09dc164558199aa5604675559d853a54faacdc38717455666034829cab2f2d646598377193d5656a7380c12b270f140785553aaa60492ac8c593269955ae05f956aab1f030c076558daaca48a2ac5c0412ac9562674986831d2d561e3418e3091731a0c3428e5a9043208445c4e359c5a39042538e34ab0b07441d355839cfe1a1c72b5581894e3332abfc06d053555f671a84ad1c8155ee02680f0aaf31a0c3428cd0aaef015c8dc555982125562595cb211656129c58c554f8f2a1e44aa74399844e0e6418a55758c0e184c22955738f221e5c394557180220064057541b801e506aab7c47510ad55b60ff80eeaad707c407455699a7a1a04697556780da1092ab2c0bf03e203c2a99c0112a65558e69d83851a3d55861bc8b5eaabf1e443cb86eb0ca21c8aaaec7910f2e1bac3924eed805e3bb21ccc39901924b7aaadc37f070e31e2aacc0c10629555e1028530aaab08a408f5553820e1ab2aa8c8a70105553e2cf8776aa9b09441f0554b8e3243f2aa4c20501dd551e3c887970e41551614492c8a37300cc8dc5543888a018c3f251b9810646e44455541991e1a04640553f820a)))) (q (q (ReplayFast.packedGroup 6 0x24cc4a954df837215c4a6f557daafa386cbb68e1caafb55f426295d6aaef3f64804905b1e0617fcabb54079e8e42147ec90230be6501a6ccc7950f2e5a72161c66b05860284a279728858719ac6cc95bd05861a441e88245020a588c3ca87910ba21bbc3bd953923a2023404c80e504025c5c01555bd84ee1a426e9c6f91ba52e1e7a3905b20de3f6423b893b8bfe56f2161c2c31132366433586910c0257b4aaf87912a9a24ec5c356ed8966393249dcd99058604140918099011a19ac34886012bda1bbc2e885cf0f22094cb8d893aac270de41c28b80aacf3d2c38c8f4e92771e54b81964706a65c54892493392660e1449d42c3858619ac348860b0c02584a8bad05b20ca42247818059246e217a161cd990f22553433582c30d2209dcaaf86012bda2e1eb878b872ec50b0e161811d1b32041433587910b7a167cb3a87750ede1a4413b8354858719ac6cc81130d221aac35482a10bd609dc377860b0c02559c16196ed22ea5dc26d8cdb9096636c28bac4f7210a416c8328f03006645d41f25771ad6a416c8328f0321123e4c02c850b10bd57d61e887950f2257d2a4fd08320b641bca4f9078aecb4134b66d553185141f682f909320fa41cc83484ff08d6125474155d3886610e482b4d998cd6366405096cd2ba61ab2b94d59f0d21375e6eb837717b5554e8428719211136663358d990d220f4412296730f2a1e442e982772dc61bbcaa981070ef603940f98201024e08ac893813b06a536663c887972cee3662b41c13702ed36666cc87912a9a19ac34882770c020b2405281eb2e213666335869104ee180416480a50cd61a4413b86010f22553433f86990f2e07acba597632e520b04b5f827b168221144258823116a3664b4184c5097e34bc6be976f1bdd5a0e1c297649b333664baf86391b0634dcb4183089b3336647068d672edf0b34184576d8966384abb5c3c72bc65d9c13394eaaecf0f1c19795e2a53738b46948c372ed64a6c6f45711aeda5d9c2629710aedb390471584bb1c355c3eb878e4726ee390ab87d76d2ece1314b87576d97420dfc6d34ba397462e7425f8ba0aed738b42c38c36aed3391c71784bf1c855d9e7168e1d09723902bb2cbc509722ed25a0c7a907ae0e145a18b40aec71e5c6219756aec35d6c61283ab18055d7e3d686b29c1f1e443cb86e70e45366e6cd8d691d9e31bc70787ad0d660b3440d830905fa037430e8270a51f1eb4359928f25595d761db83ad1a315d6e1db83ad1a2d5d66b8286ccaeab30946338c03272a303aa55d6672955501e1759406ad07360c1668df4970f0e141bc8b86abc7324cb4192089b3f1ea41c28d9e98e742dc38c90b298875d5462193772bc631cababd74b2eae5afc6149381255a3b3ababcb45273a4e041db88bb16e15d564268893247e310e7678ea5097639e2604cc43183e30249ca8bfa96870edc1d68b6096832cec5a18b409b3f224c3f985b5172a48b45a04c19909a1fcc44987a91b3e16d4ba88c1901be5d546ff82cd1b155d56423881d109a224c3d485b52ea20edc17f80df06f237025a1c4c516852e1e5bf8b85098a2e1a29ac6f90a69367e3d485b518324bcc1bc8d9e98330de460c5753adb203c2ba8c3791a0d5d3e1f783ed089d5d361f783ed08955d2eb7a823904662d02ba4c1430a595d1e39781b90afa15425a2cc1b06ee2d12ba2d71506695d0e36f8f64ae831e543c896e72de21de29ced4dd1bb128069ce937892a728044a955d18c525742b9fc0a708a15cf605382c6ae7716643bb57398da216049ad573780b60a1ab9ac173041d3d5606c857b1ea946fe3ce91beae67133c8ac57318d024fa2b97c59f0ef55cb62b98d56ae5712ac75957038f2a1e442cf9702955b08e41178aacae530b2416080612db95c8e45e875095f35c8c57c5727ae2a00aab92d13503615af60a184f295f716543bb4ae9864e5af41d14ae1899613047164aa5808202aa54acaa5152a0e141bf8ae0954b2bec552837715d15c8e25f8af295cf1be457357218272149ab8fc015004603aa037c41f00dd5c761108370adc30cac3664a37946e5b8451684b91485585eb0b8bb3179612945e14b3796720de459b4a27971a0de45bd493392760de44994a01944e0ddc500571b8eea4a2a996c58926595c66304868cae2f0d4cb8ac13b2b9d568e0e695a2ae27094c9555711897e3842b87c4bf2b555c36133813f224d5c2e213849cae13176c2f086acace70fbcb39570786de5b7415f5705827205dab81c6f10ef55c063148428ace70fc4b3996ff820e1272b7ec7a70f52390262dc4a918b545f6018917c9bbb2e1c1bc8ba291c33774470501580b2015c80a56fb9d56162462a56f99c3a5bde73e838517695bd6120823504762ce2b79d4f32311399e2b885831ccd5bc63019656addf390411d8ba2884318a4210555584425552b71c5cb2dc55bb603694f8add72ecc1c28e789ceb150473a568184425a02b74cba1045e30d271ac7a90f5a39f2719ce352dd238cc2548e2aadd312cc25f8e22adcf1804b2b56e58f2a1e44a8396572dc717343564dd38df6374a705c1b9036e382ab70c4ad094e28aa51bca5114c2129451b56df8b2215f474d51b98bee46e2272c7950f2e178c36684e5005559ce2ec9672adbb1e543c896d2adb716ac29756d9817e02f4115406780ce1092b17c0bf2c5d) (ReplayFast.packedGroup 6 0x5d0a344c2c31c1a1e443eb82790d561a9415087950246114c8cc9411243e01343bc9595210a421c8378fd920461ac4332846f05da1a22612d101184940b617688889c1b579416447d78c2a09e408286ab0d4a1e44aa682c30f2e54e40918e0d275a46642b494f9210e3c0c832906f086a11bcb88969d1ca9185613c962305863024091964b0c2a1bbcba1461584f25914161954f020a1aac09192e11c1a165460493ad29f2592c352967504a6588c3c881130f2a1de41e394e72a7e0a2430a96570572173cba283508c2b1e543c88779054218547b282c9066e3664b8b853308623c0c82d80330fad399e7338fdc8faf3c0c83287d72109399e81382ed212138363ca87912da109e63c887972cee09e2621c46f09024162503d01f05da3f4a330d06120d641d484a907f08d610b427f8e4e84f309e405280990f2255341618661048a0f44afa94b118124a6cba0840b2d56421482d9087209a408c17887910f2a1df42b496732e2210e450396108cc309e405287912a9a0b0c3ca81eb0cc21bbca06905b210e310c3be95e521060f1c1a38fd909165aac7c9950d05da408a621c6ef281a416cb7890850f2e15a43f8d71108721c5eb4e96ea8cc30a843c887950eee15a43bc83c707521e5c38b859903ae198489e918b1be6310c7338e0c8e2f1e543c88779078e5aac3bb856907521fc438b90872046462c244976a983f307c6168d1f0762377a356d5d320be10b483442798f221e5cb3b82c304f20f44a58824525365aacab087910f2a1df48ca874702464cacb408201282246b4786956f0856112c31486ad0cc640b2880d10120520ba47ef556f8e8e5d04a7c8431210e408c333902caac3091496954dda03a0bcc829510385de440c814502da10e3c0c811904d20de3e4c82d82f1005e55ba7f1d08720de55dc23a905a9b375d2c8164b95aaa6387a2a9d3ad024109e63c892892d02048caa682c30f2a1e5c9d68279172a154c3be87772bca0cecb834553adc610acb328fe301a20a842b48d9b03ae166488284530c6a154a6ffc48120b5366eb328fe30f2a1e443bc9411210e408c826905b1c6630a4178838509022d9a612d01d20a60bb47e84b9582465b94b3982c30f2a1e44ab082c32ce6048cb7294dd075209e42158791251259947f180d12a9a0a842b481d70b321fc43cb913d109a1fcc8c58d9b070a30949798b9484f3048cb728791251259ccaa682c30f2a09e435194dd1bfe5b463bb95e52de20b226ffc3a92cca3f8c06887970ad21dcc38b859923221984837918b227a421c2378c43070a2f0a38bc3a90f2e1fc48c5913d211230946ff8c430e2e4c72a6ec7950f221de4a4394dcabcb1e543c896d09b3f22ec5b141d78752075c33045538f2e0ea43f8974b1b36462c89e8d9f2eba0de4426831f0aa60dbc2548dc68fe30ea43f84d9f8d321e5cba58d9b231644f46cf8553109955863bb86ef29bb1b7ca754e07ae96462c6128dff036e381a698cd31095234ba6f3cde70762349a706cea31ace037c70653a38ae23a3a612cc2518a5344673e83791b71307e60f83b7075a344260fcbfb0756307a706cecf1c1a1ea498ec1b72631367e61282331c0e06dc7068d9f1a2d30966078c6d184a5c3c60152cf84c209d4015515b8d4e5b64061818f2e153f8e3ca8791078e4b9c3bc877d1c7f1bc42d44dff9bea383425d8dfe9be737ccaf24e07a632079c3c187ad0fda456c7064df3988a12ec6364d9f8d0a4a3a6bdc8bb2ac22dc26b1c3c707492e8e0dc81b71be52d163ca87910ef20d2c36f9744966f2cdc5a249ef9d26160c62a47f18fe227bca6e8e2e93df2e8c7f184bf1c4a30bc6f081b713dd1fc68168de7186a38ac6bd8d271742390471b81b701be1a14166931d0fe20bfa330c3a9078e0f4481686612ed23f8c3d285b5111a20e46b184bf1a41358e25f8d77185e378471482cd259d198671f8de7186a38ac6bd8d2703721ccc06f82cd0cc1154e8c595e517863a440a58d9e83af1e5c89e88451072213442187f32e96366c8c597551b3e381c0eb93a31a8e358c68b84710e66154a9d1c0df2745381e97981e70372381a9d1ce9b1bfe4e546c55375907e209c97f529ba7460d049ba502dadea5ba27f1ce412dde5bf494d4f579eae40b41758fe2aed70bcc6a35757875a0edc6894d9b8d321e5cbab8c29108a211c425918b1046207445a8d691d4a3b3c3428d9aabcb314c61095e517f95d76613918b2e530e145ed571b87623782b8bc13d09dd5c3e342881a984f5d7460283ab184d2cde1c28b36adcb005401180f0a6ef4ddc73e569da31648fc44b884f2eae558c1c283b716755a3670d8e11097e3872503c6a70d461e543c88779290e1b7cbb596970bd228d450395e58756462aaebc2cd25fd399e1c284bb1785185613b861498131e543c8968c96871a149814279ad3a5b8c8a9966501a24eb471996e529f210c4378968b0f2a1e443cb8b430efa0ea41e38345227a575c16288450c565b7441c827926ba579460495ab1cce5c0e72f8e7696871bc42b487730b524b9caeb8c29070a2d0c59d569dadc6454cb7280d10f2a1e443cb94b10ef21ddc9d683a9078e15a4a7c84311c66575e89e884d0fe6462c62292f31be9253612082391299537625f8e46a27b5d2c89e9756a73b53749ce83851709558eab18b6492a708e41198b3a9267)) (q (ReplayFast.packedGroup 6 0xa6a7f1d0950a163e62780c2732ca517ae1538270880b00cc9004273845a09cc30284510dde3f8ca58822d04e6381c20285cf0f2a521c02695652a1e1e443bb92890b52159c90385d30ba24f3c90f85cd078e539cae8926106065ad42f54c098d623c1a139c22d04e6181c2294889890246e2139c273089608b22f5c5eb1fb109ce1168fe30b9610ac13c811304e65b8cabf8497181109ce1168fe32d1a092cb4085cd290e0f1ca7387910f2a1bbc3bb94b10b9610ac3cb83030d5646cc8cc854520fa09cc7838eeb1e123c0477a902d1dc509ce1398fd88bd741bc84490231f264e1c444427380621734a4383c729ce416c37785eb26c2100442e880b04e64e1e81182ed210d4d8682d9267a112142c7c9507d8092145cb824d7fa0fa3c146bf8eeaa0fb41f49338fc2a0fb0acc152900c9fc718043058e5f88a608b2703c01328d535fe15982a71de534c6373865c98131a247f147f19de60a8c775422d845a09e4a86865e8de71e443cb87248d133c0c80482a51fb119862689078845b381c3f886f3045a09e4330824507a23024093968d020a46bcb328c252c21198670387f10de65a049b0822d2756034413c87950f22592cb7293ad270e46bc69883c70cc2470c7b297112c22565472f86df187e06dc3bb8569264d198613c822d26c25a0470387f10de64eb49c391af1a620f1cb3286612c22397c6bf95e51cce0b347e382b31de91986b45879104a6553c2de85952db21dcc8d680f1002613cc330868920f934c6b72964b20ea59946128d311a714e1e13c87970b961734a4396e32b8a0f1c19b94e706de5672379d681265608b408394ef24c20914b7f80c30d5659cc9d587950f221e5cb7280f100965714a7586df0eee15a4a7286f28fe318a4b3a82450fe24eb4a7c47f18c5259d4122825307de381c11687950f225b949c394eb0dbe1fc29c3c6292cea08b41298e070f2a1e4437787f18fe21dda9b0c6e91c0f5a0411687950f221e5c8a993e525c2172cb4694b10eee144c11193ad2a1e15142138df3893a1f5a116c27918324eacb29860b1be608b4b4686e904965c44b2b83812c2d08b613c8c19045a0f44b29860b0d56041c2e593ad0536381a8bacf03210a0ab48044e07a75609e4b4086e924c21e5c1b892049be709e460c822d0eea56e260cc6210c02196a5a0cca5075a2fca374c6e9087210fc77e46e99e0a10ec82f422d8f2a1e448ba86f10ef615a4afa9681265607ac9d587972ca64eb4305968d045a092c37494f90d5a5394ae946e9aca6172cafa93ad0cfe034413c87950f2e1aac9c3829b1ac61ba4b88976316821ea4426889318324d842da8e072eb637ca8bad3332d0207ac13c922502261e543c887972ca6172c2f586ef0ef61fc4b46824504965ad41a991750a8e13c2b46d6812656049ca7781052dc51fc62b493ab0f2e59d4122824b29ca42143f8905aaceb5a04995812729de019ab2bccb9198212a465d517588625ad48ba8f179e2e3c0a98ec3ad2639397e6fb8e5f1bdd327e64f8cf0946b293c5148a35097e28e2527ca4f097213145294a4f949e12ec54156559c220e045d456398d464644b7f55e5998232ec2598cbeaba71e543c886f10ef615a4afa87972d1a5a74acad7031ca955de2538e609def32e466084bf197d3bc637394e49db318fc31e8ea89daf3b641768ed69dbf3b7c77b8ef0aadf19d417097670bd1448e1769122aac33c0c21d905aaa1b1e443cb9676a9b717e48bd542183423dea8bdc03122f645da91bc1a11f4d44f686590fd09fe43ba772c2672e4d379e01e850b2401366636596bc9a9f00ec7724b438bf245da30ac34b0ee60d421ccc5f71fcd0b0e6f38c3484f309e405096c484f31e443cb96770c2a029413c86ab0d52549c35282c30f220e641e891952e822d0a1ccc615014a09e435586a92a4e041435282c305421e543c883990de21de43bb83c70b3211846a794f127ee0aec96f955920ca416c21687169a9f1a9435587910f2a1bc43bb8599168711843ebd08720ca421483786b129b50e6630a80a504f21aac35495270132588c161840b07321bbc36f96f11eca1ab41f8964b145626e45a18a3a8733185404c80a5081609e408286ab0d4a0b0c3ca87910f2e1de41e387d729e20aecb2b953f07324b7c2e7914d2b2a00840bb8351066a5734278908920de4f0c2b392371a9d1f5e3c8879505861ddc2b486150132029420582790d561aa4a93954d0de51c5e9e18b868de71e443cb92890d5a1c5cb46468998861ac472b46158f221e5cb3b8279020a588c16187950f221e5c30a824507a2047c3be948720ea07cc00f80290a8208acb1c819a8c2b1f5c21582792c461e4416187950d12194c30a86f12caa1ddc37983ed0a2614842208f651b320cdc706cf0320ca42247ec8f9300b25082379c2790c2a1f5c3448653020a588c355879702465d3422593ad1eca5884b8046158fae1a24329861504f2588c3c8954d05861e543cb86f30dbe3d941f983f12c960484aaa85670b521df419d836f12651bce3eb86890ca65b0430a87910f2a0b0c3bb85a90fae1a2432982792c461aac352879502464cacba6844b275a46642b38f6509ce5c02344c7d704f2588c16187950f2e5d3c70690750ee65a8434486f304ee44f2379d74f0f2a1e5c379913d9eca1b342898452a0eb1e543c88779290e) (q (ReplayFast.packedGroup 6 0x4a6a4cec79103ae4a24020950d05624eac13c87972dea448c05786ef0dbe1bc400f806100c653ac5be91b313394f061c08d20a55756ec9e092ab1c5d4f061ba83831b894aae1be8da29a631bbc69851238562448a6d0c1250d5a041ca7c4b4f969e238e471837d07063682315c791251218aa471cdbb06ea387a315c1d7056209e49d597271832383c31593c104961e5c47192c920ea4aac13c81d727560ac4b938c191c1e18ac9e088e30f2e4b2483a86ab2ce6022c04b824b0236456c77296cb143141d6b76899d8d5a41d45a748e383ae022c04b824b1c1e0ac49d582790f2a1e44471925b133a0634b6c53c18496532c3058b7d26fb59fc9f8462b8f2e23048d98061015e011c31551b3a3fe0dc4020967e8c5718acad692c70d5a1aacaf293c11fb141d69be83832af928661a5877106a126763ca87910f2e098c471862b2b5a46243568a3d133a0e0c50c4fc99cee39c42b88c469bab173c377835506a20f1cba248cd8eea1dbc1aa489587020e0c5ea42b18f2e075ca8682792756028c4609075119a429c22382b1011e59fc1b8902d1f920c0c81a956f1baa22547ec5075919a09e40eb950d0886111c1f682b10136023c05193ab0f2e2304b33918901865bfc3eb48cd83ae543413c93ab01462304158808f0f2e5214466952106da0dbc110925a919b075ca8682792756028c46088cd0562023c8d9965903ae543413c93ab0146230415894850f2e5afc21586ef290e3c047ac91f52cfe0dbc19c9074ab7f404c1518fe4a3671e5cae291b32b9a458c8ac8199205a0cacb1b5485a756075c051950d04f2023c04d88cd0f2e2304b3391891e02030c15893039886421a8d9c7972cce1124ae28629290a1aacb4c94ea9eb34c0c240848908de3d62780cf0123665d0c71751b387060e1c5ce42b18cd65434b7082790562188490c42b18f224a24adf827903ae5c9c33582b124021a448d981d701464eac13c8797118259fc1b851b38b960d341aa87950f221dec0eb808f04f2238c8168fc906ca46ccb7142b183ae09e4b9396530c160ac40eb80a308564eac13c87470f2e23041b683392be90ac60eb808f04f240b435590851fb20ac4a6a55f5aaa65ba2a60d4c11d3d56fe0eb811d023609e404d80a327561e54b2985cf0c161124adf95f5252e03c470396d9017e03046b1974b0eea5d92ba5c5270aca14f427a55bfae4e1e543c895bf0ef65d2c1aa55bfaca6182c2e787950eea0f44ab292970aca56fca4f574b84025ad2ba1c381178d5d06009801b015d5c9e0229202a0eb416c7ec9267270e41d27abcee91ead5c3e23f846d20b15c2e82d842d20c95c1e84297038d62421a79cc1051e715c06a8787d69e5734fc6a384b31a913ba67958ee8ada319cc2304f399e720492886cd212eae2ff279cc1052c013cae17d82f105ee3c9a774cee91e560bb479c4ee985f23ba2759d6d1221a3acc2568e88adeb005400e80aeade342cc21c90a4addf51fc86456ed80c653e2b74d0891f261b6482d42a79fb242141539008a3671aac3cb851723655b8e2e786ab03ae026c05187972dc646ce2a291b308915b8e90d859d2e095b863778690ada344347598ea2ad8312ec6754eb3a21a12e42528eb2ad7b182ca0656a18c52125ca93566580c240b2b18c2250ac53af62bd85871d79515e2ff803f28ad320e6418c8aab0338941db8c4ea4b7474481646d98bf600f4285925b0db15356ac09665097e53527cdd6311f3614147c656318a12141c831512383ae047413c8041015e48a43ca8791224658c43bd512383ae09e402080af023a563281ad12320692f761c18bdcad3b0de464d411f820a047ab46cda706f62e8264ac513243d2d3e6548cc306f232524d2cca919860e145a7499d931e2694262899cad170c9c6494b41968232caa9ec62b2a7959d617a8f3a992f2d446558377192d596e63e8c8d06f231e2addcccf19560de464b556f98fa2d241c28c8caa431e543c8833f2cb53f2613282790c56548418896732add225681188951e8d3ba617982fb1f91215e24788569daf3ba476b5123a2463f2c1798f2c9dd30bcc17c8ee8990756ec6415665999612cc6635035a06a3dc41758ff4acaf12242378f629d6b12a475a42c3aec20b0ab08ccb117e20edc64455d3996232741bc8cecaba3090411a8be8ab735bb472b559d85623f62a16c0bb2859553e6138d28a8d704f490341d783ae048a98ac3cd239948063059652a0fb3a4c74884b31d0541d6a3d85ff007e4c52780cb51199e0e146554e5f87060df467f4273855e3bca116d47b25ba544a0ebc7950f223c0472f81d70ef250443be41d79cbe0fb413982790f2e0f340eb86df0dce0cec1a3907d2401075e3c887970e4a09e413996591cbe0fb41e887910f2a3c043bb93ad2dca44142899075009a381c9e7859901e215a41e683c7045a4a248d7842b28d649846bf81d6a8d709e4aac90758f2a1e5c315829d205a5b847b24e5f845a1e44780827304f21e5472f87790dce59642294e5f84e63c0483a82790f2e0f3472f86e706760d1c900c36d035e230272fc2730f2209e43cb8e5f0c42480283ad075045a09e4a3586df0dce0cecb2c974f20f951ae315822d04f21e443cb845324031c9432c507d8f2e098c3158f652d0a0a6283ac2790c5641d41228127020a49b283ac2632c964eb483a902d8c56) (ReplayFast.packedGroup 6 0x5fbcbf8802b02765faca78834aafe3176c2e986570fad5fbe34994fd0fad5fb62f085d30d195bc62e5842689db0924bbf84ed2d4f5c4c99084629d3334846a5838516cd34fe2ea85cd0cad13b6a7f92a50d26168499482490b7e1e448de977f23b23d6427694f1278613be69f8d49095e34ba276d4a526523a6427684ef0d7e04e435693611c9d3a663498e9904065a9c7288e4f1a5e395c72988b909a243bab53d7f12d4e5bc475583b91c595a9eb7896a7095e0ee47114e99afda1a4cbf78e992fe334fc2578d48afdf3a4c2578e829d330774bf78e9d1d123a64268841521b15fbe34196a6afdb1a4c7278d2f1cae396c34181dcab770994add57bba2b244baa93c0e72e260924bbf94ff0b4216fc3c780e701365fb4bf780132a4e175c27997baafdf59fc2a357ed84924f1404d8011001e16fc3c8977f254a5fa4bc980990136197c00884632fd71a4c3eb57e98846109c8ec85d508cd5f9e9ae862b1339573e0c895cf2fcb1c1c1b757e386520daabf0c79507455f7e302862508821972beed311040d5f6e05381ae81c700d40ec80e2afb30ddc5b757d787aa35ea0eecfbb2196140487741db83b63c8c0ee8f3e917f313c74b85891d210fee1fd88bf0da95f5602791b6aee7014cbb947db8fb6054a6a8c4bf1aa1515602494548397072c0a2535b8b1208d49ad57d38ea61e1c35957d1838e09242cb820aaf9f15d48ee533f8aee4cfabe6c22107c1221e443887caf970d1c0d6538384a24e0a94fc235253d5f2619d9162af8b5f1c30785b90b6e087c3db97c50d7e146437a57c78f6616542db57c58ac61e342db579f8b2a453a0e7c1cf2f3d5de60209778af870cfc1d15347a68e1d52be0c2bb0cbd5efe12883d8af7b094c2dc57bbacfe1512bdcc49b0932127abdbc0d926315ed639e85e908b61592bd8c1d1102a13c4bd857b383a25ec63a283a2af5f1894a0a57ad88924fd422857ab9bae3902bd4c5d30bca1bd2bd3cac1098633aaaf0d5e10e355e9630186f4af13183c204548f87e21824bc451db8f221e3c8ed4e6d9cda523c72757a38f22126abd0c05124dd5e7e0e5802a8933089c24c8566af3b1e5c250579b848a3fa2b44d3c50e0a5a22044c0890bd158de3d99636af3350340915797893612743cb82290a915e5639c8566902b074440a473d8e7a1d042f45793820e1282bc8c051081d5e3e00a802702ed5ace00896b2af1b188c38485e8af171edc2db57898cde17a2bc3c44328195e1698f869290db1ecc2db486790da219abc1c063088602babc0c01b02ed5dfe2cb94feaefb080496a577b80c6112290dc51724355de6061802aaeef02fcb6c9161023a2a92bbac0c100555dce309840caee302f4061849eaedb1ae4191576b8f6a0f6abb4c08b22fd11663328458a89b187402b8853289a20c49b656ab8f6e36aa8e4c04500c24722a17d6ab285e127abb3c25128055d963838798a9370334a4d57638a7a53bab84c06d2e115d8612785b8aebb0f443bf575b8e0a1c8ababc015004603b2baad107053d5d3e2ef85d10d295d2e7ad8f61085e3dbab04c0db2c115d0e3ba85baae1318c4212536b87364daab74d6e9062d5bf62ea85cd0cb9201e2fe88068d8f1b1c3618798addb042418c56e982120b92894c62705390e4e8948392adc71af435d8798adc31cbc2ba8750ad9708f48e5569f82ba05bc92456998e061c042f456738f724972b1ec18d049e1c1c92181ad06824f42b1bc59f0b6d476e20d91db04521282b19c6490c9e467a044c02308cd021e29e806b084d00060448001010d58b668f83831a75589e3168798ac1b541c32b5521aa42197aafac627057d5796309840e88433b3418d86ab084157363db85baab8b4c04015924900c20c6aaddc263063956b611e83d6aaff1a84415830ca55308f49548118aa7b1afc2765521857e546e3138656aa1b175c32b49b7936e26e40154f9b8bae019a7cacf9b20ba423c2858f94a90f1cc410b548586aa0d2c3608334a7e31c443cc4fbf8aea1b447df53b380c602b283dd05d20f614047ca538d84620ef406b93688817014420552a18cda1a3a412c5a50efd085e1d582cd0f5a1a74412830b042e086c9c64825904a208c41d88450726084c9564157849e4f120a8c5ff0a0204bc9fe400382ae000c0a841df8c4a111432d41db83b6077c7c54b8587020dd45c2529b9e960bac813407f805e01fa92dc241254108562b58214a47b19d4a9e43998cfe0e626b1c73b1ac52ab611b8aac89bb1c2426e51ff8f4a5bf28d9c7b52c65456e385962ca2871c2cb1e5123849e48f283ac6752a3537563db92889b431c2cb134d318e7e5a7a60cc7392c19267638795cc8c5718c4abf42b187de450a0bdc17f02f509e63ca87910c423064698877883af0ac413c950d0cbe36841f6862b049626740eb967f2a2204940d694ef020204140ac97092661368615881d70c56025c13c879701162674125925b23fe54349d58da1169d18aea8682b12756075c13c87970c56011c057806123fe2302315c279133a543431593ab168b421c82d8f47091e3c024cec62b0562075c13c811b023a26745a290a70f2e454c994948702da4ecc6ea4b4583ae26740458791251218ac08e811b05624eac13c950d168a456cb6c96ed031a1ab45a74b458082543407883d129620594a4381ad01e606345a290750d56))))) (q (q (q (ReplayFast.packedGroup 6 0x3e63d7935714d61ccc0df838930ee25144fd823b30f261c453485b5111a22143e692cb27421e440eb877d122a605c07b80f913be4a0452d587987de0fcc0bf81812cbd29a639981bf04760fbc1f987930f2a16d4446888525964e843e681790302152453453a187de0fc407a84a314b6115452349fba6ae29ac539856f13f629c4b399875144127ee9ab8a6b14e615bcc3b89450476235444788bd13f628349ab8a6b14e6270c1d993a114dd27eec3b894530f22884b398a7113f6445c89649fb864e0dfc4fd5879a6ae29ac539856f30e961de1218165041561d653985d10bbe270c523869507721a1c85c4997b0e2177c1c28377070229c44fd89970e0e0c9c1b6839f05122192c38c20d048a0924c388914b0e70c9cbf2587194da132c537565f93f64efc53450f38e5e43cc3ce86d1110a597ac37c1c102ba082ac36d2e108160822c35c2470796082ac34d12f26a956a6ad48354b0cf163c6295865870e0e0c5d35863875e5ce2c30c18f035953e69aa94f906355bbeb778ff2b0bf1dac3b08798b0bb1bac393585b864e0dcac2cc62d0e1e505294fc1b70b0e0ec406f929eb0af12cc65d53e9875e4fa262fc56d0b0e15fc62f58558f6e1ca2c29c62d0e0a5052c28c66b0cda1e62243c47f090e3d6a200c5ff0801613e7b285e90ce20c62c26c32707a5612e9888245045604940729138b09319ac33892a6a6d3037c9b4584785b61a94953584599aa12d4675584384461e4418c58198f6e4afaaa5c4df27d7064cc0c46bf8d7e13ca22fc10b08bd1b6e36d86e30bd1100601f93eb080143e6aa590f8b08305640d6583f8f72549ac1ec253024960ee11181acb0734d548a65609828207249a79608b06f137c2964cc79996331c2598ccca9271ed4a4958359ed213fc7b9583385c60b7c33c83a2b06318b43828428b05f120c01c83feaeeb099403183ef00825dd2c16c3490e4d03863838372818b19c406240b98172038292cc5fb24b160ae1949162b05353a41a558278d6e0c92c12d50101e13d8e23584831ec52e7e54f8b9e818b530c17080c50635117e22f849eb047011415b80f2ab8b5404ae254338bfe50cac10c62b225e4a048b1924cae331dbcb8c581f8f6e60763828728b037041418d5733ae661542c0cc7050a89605e33894e6ac0b1bec45051d3a3a61acaaccc18d2b31440e1d4910323e101f6b029817157201f4549581780f601e45a4560598fe2b3c03b8b64a98f1c3cb024f75887a3dd4a63581588365e4ac09d0951e9e0bcc81558118e860e9abddc33f22c55826bdd924c8aab582456745158a2a1552c07c61101e5155e33b855708cd6036a4d928108c5602e2eb85cf0cad47f614e91fd00ca0c62c04c5210815155635f855509e5601e144831aa7ff093c0c693feb00b1c1c9645803836e0ed40f353698afa4da292bc7b924ad50be16f810b285d60061059411040d1a36300868cafff175c2e7865caffb1484b59537fa6fe1fb2bfdc6c906695fe63048690afef037c98c438f836e0e3abfac60d05915fce449923ea8131ad40979408afe3147cbf5c60f24dd5f5e06181eb23b15ea6122820aaedb23845f054af943a264c1c18a66979752b45ed8bc309522f2aa56d4af295921de11283a28a2316d42888877111d5cc63d181b90afa4c62439c47510e54e2e1d692af036e4e2ab6ac7b907b544ae853844c953f44ac54f91bd2daa2f42b28c73f2ca15b562608bbcad871e7cb98482181be1a1c18042fd85fa2084359512ba2564eac5eb512b96d62f4c341879b167e0ef43cf825102d655345bc87bb07b21a745e883bf0b1244ac5c956a785be57be06296d4abb31b9c39355278e0e1ca24a0c941127e00aa90dc1312ed93cbe33784669c03192c32885e89af757641154d4d9e5e0ba479d45418bb6174c32b44eda9fe150410082492efe16fc3c79527243613b2689cd7b1a9a0ebc6894d7b87720eac7004541aefe53fc2d082490b7e1e3ca9384ed0a8246f49e292a52d4e35ecb3f82052fd6099cbd483529b3f5f5c6cf4d7b8d2657bc2a085450a8e018cb61822b29de040408d810508c6081c7ac97e92fe234846a093612f9646246bd57f18d2640d41e282deafd3099481a89baad4f4a9412494ff0b42549c276977f0b7e1e3caf7854104c25facbf486932d4e3d649b097f1210d5fae08d80e503e648a40be57e9868a5444a9656c382825b0c988521b83de59fc2a281390bca486a09cc5410a8a08ac09c93cea1ff17dc2f885fb21fd57be994926f0886173caf744eda54a1a4c27650fb8c024c8434646618be217ec87d44ed89da028c8de94ff04924f14052977f2a4e1984780844307de37fc865846b09064394bf48f70ab370e0cacd4e4797c20e0472357e98146029408d80e503e6464411585e12fd1198612485bf0f2253fcbbf93c50b4213b495291bd2a4e5e4c33097ad0b9a1184bf557f1ab123502b2bd6571ee211c487253bb8d0a1a1c7634ed5a77635b43438ed4a64317542e686588cc3198407293208cc302946a18d45088e5e4c05184630cc20814bf7cf591e0135162ec85d10cb1350e2ed85d30cb1198622394f1011e00ac98897ef0456046c9e18f592a5a350c6a08d4502721982bf7c0a3014a5fa689c88c089db549c12485bf0f2253fcbbf93c5254a13b408d80e5040208140f98693245208acbf4979308c6) (ReplayFast.packedGroup 6 0xfcc7ec907920ca17fc40195c9210a2004416921b06ae0d6480482bb0bcd0b3e383836c8507205c14182cf0b922042141c81714661354a78880f0cc2491c15b83ef07e643b486f90190c3e0a0a40bc4d529e2203c393955320820cf43ee480fa48e0a8426a94f107de0b3c0a8881106b2172490d90df105e203cb9b481189aa491c15b90088b9328cc2f8861d05070d6414142cf87e641e2141c25b0172491c15080250bbe0f8c1f786b9243620bc419880f0b925cdc14182cf06060b8c81847ddaf2a346c53840b987da416cc3e80b908ee26f216ac13107160c9440b82d4885b17ec2fa90ca87d707141cf4151867e410205cc0b9248e13540a883eb014a26e21f5c025002e03b47a341518172135415e93d6817328cc1f589010856135400f801707de054405580af02260a84c3e842d1fd617fc01f988110121f7442d881101723d82408c3f307de4364014846b080613dc2808fad04025902216c901085a28ca05cc4770171054648083ed07de1ab44808a3330fa06741f584d507de0fcc7ec907920ca17fc01f88110542028415d826f20122004404805b0c3e20c442d828706b241040a88f93068227348448f4709fe52ca408c42b127913f67f5842f1fe50fe653a89df22310fde52489df02ed0fae480842b09aa007c1f6801707e20fcc8419469015a0a841fb90bf21863f942a6902f07e60fb486183ef217a005c215801f09aa02b415084fb09fa43347d38341213a0fac2f990c90576404c1fc8359102220cc90d43eb87e60fb4861842b003e005c26a80ad09f6433427e8fa70682427409882a107e60fb486183f1217e15341f790bd003e176435c826d100220c4416886f07f2486c1f5901306ae105414f8a2113810fe602d861f050e0d641a0909c87ef005c480842b003e1354a3480ad0542420c1f683ef07e6435c90b84f90a0a141c1fb83f921b243c47da826f085e200487688310576405c02d861f050e0d641a0909ea1af005c480842b003e1354a3480ad0542420c1f883f321ae43847f7847324a9435e48083ef07e2514421690d6a8a32404a349451210549562ff9254a8a310ac00f801709aa02ac2a6951307e60fb4a28546992020fb41f794691fca10b47f55469a1062404a349477146540bea8985270a520d041a3909d214a51e435c813110ea20dc405832504d609b41c4838b006e17e48178f5b302e432aa89c3f107e629ac81b9357132e157c539821f0f1a16ec7fc547789aa005c215801f015e0a841f783f30bfe00fc137880910b611fc20184f9085a4362a34c901085613542e885d90142196c9eb545182da14a29ebc3ed07de1ab2873c3ed07e2439c8664f639ec642fc2388f5a93a35d3c7ac49cd804a005ca2849019466178c2e885df0bb20fbc1f893d71fda3fac24a89c1144a126c24e890113a21e4411184cb0b7e27329ebc025002e13542f185d10bbe17641f8947b1012216ca898f6301da592c51284ed1382129c4e653b989fe4222519c3ed20b528c62e885df28d24f0a4dbc7a1277125a60eb92a6927b17442ec865a90ef0c9c1b6836b0f2621da26ad74d1e060fb41f78f1509aa3f644b4908906923e4c0d781a1127925a60128029003e005c4db988305420fbc832805907e641e41f6905b0d9e17ec27f885f1462044c2938d1b02e65df44b489f181ae3d1a26ad74d1e060fb41f78f1531060a8482d803320ca01641f9907904d217fc15f93d91f2627c41ab93bf1466135484484ff286513561f6905b0bfe0fcc83c943322ee0d0426984d5100251dc82049f1803e17644f8829f12260ddc9eb5885855e3f62c41c5d1131e176415a865b210962062ff826ea1cf3dcc23b90e6988717442ef8c430d22421ac3fc69d0d36276c5108a4298870fb41f88c42b0fb0fc4837587b8f261e3439256778f6259dac3cc0d91e8d5cde30f9736af2b0fb41f99080a7430d141a4820e94ef1e4c3bc4a0394064efc53b4a2587de0fc4b7f4a1d87e20fccbca4a1b8de21dfa484ca1b144a0fbc1f884c3121212a4b7f8a1c94eb165481b4913922605ac5108a1d144a12a450d4a6f81d240d2489ca6f14ea244c51093a112de12dc4be53a18f3629ba53aca6f14ea4e82c3bc1471a354e8648993a11442270425b89d0a743244c06b81d5004a005c0748a210ba2177c34798771e9a1a0c9d0587794ca46f425a8a8494eb46cc53749fd93fa4efc53a5875a77e27d2489c913237a246ac38c21f07b9244e51089130966247aa50d4a1150e1eac54654a18f4a1e9c54253a18d0a29629b3c3ed07e605cc294496192c24efc4b950f78ba2177c348503787e20fcca50497592ea15f42c48a7892eb25e42b789749ff33fe42c7858914d93fe64b8858112f13f3606c980295030c9c1a64a6f9212288450e84b7144929a62cb899694431aac1f783f10222128a506c2250442082a4fdc3ed07e643ac86384ff21ed277e1f783f3031e150a4e1c9c31f9a3fe24e1c2e905ee40da4cbc1c726ad25162c58573150103e64b8894514da03e40e38a6b0ba2177c5378a4713861a449b3494581f2071450685d10bbe29bc52389c30d22265c34283ab20a503e607c8a6d128a265e8eb8a20928b291c9ab8a6b128a29cc2bc9874928b03e49528a6c81f361dc4a289fb01f228348e78997144103e64fd80f9239e288207cd35714d603e43bec56d148d)) (q (ReplayFast.packedGroup 6 0x1dd4a1b92af109a253e3f98843245a4cfc0a385031f49252610a802507da005c1f892a5149a43dc0788f588efb15ac3be493789a2061a417c6f90df6597a10ac215105e294452a84cb121d20be4178a850982247a417c4bf105d08565128949129e085449b869b0d42279a49bd4a1126d253e52884b314a90856a50852905aa0fbc1f98913129e291c5288a5530fe293410a82410ad61ccc52488d5277e2234a6289f4929f28944a494a1129e24de49b8a79097e29f249bc4a70a520b5449b972d14d9253e34d84a7150925265308a65097e290a26bc1d709ad14a62948a8714ae12fc546492387e20fcc2b394970abd242e1f783f107e63ebc24a8faa8a532a3452b852912164c7c547490b8bc6174416a87470dea0fcc538974f07da273452b45298986248a26ac3f107e6438a16ac4d505aa242c2948a869217242c26a8954921713544a4890b150d252e0eb981a92930b5448dc7b30b3e4a2a485c4d507de0fc4b7f8a67094e295a47ec7b32245135626a89b905a9135e1f783f11465135626b88fd129e00a400f8025002e13544a048fd8a520b5247ac7a7129114a637883ed07e6167c29344d785aa0e148d9890889ab130425388f5144a250a1f5c3c107d51156082980685ab174401285df07da005c1f982d502da135405c82830a52168422a44d585aa1354b4884d711fa131c2658a3a91fb53f447e8a3b145a242a47ec3ed07de131448f80a10861135626b82d51236135447e898f144a12b44c948fd931e131c47e44d58ba200942ef83ed002e0fc426a80a301da1a547ac899092370b544a5891b147a135405189559246130452b494b8706244c9228d4505060a9a48dc4c51519135e528891b15090b5616a84d712962a124a8c6870171252e16a84d71236294249bc3ef07e61be437d89fc923712a45308a25105f130c48d44d7905e135a47cc3c526a120be2d093668d730fb41f889d089af02e414185d1004a177c00b84558d1e20ba16ac2d509ae0754192c5d10bbe0fb41f886952c963d6216ac455064a135c2c487a1046a16d4446883905aa0fc41f986b911f2244c4ed8a4d102a282c97689bc92530ed491548f9870a295a35cc1d50b620fb41f9854b0d72051cb6d47dd87de0fcc4fb93bf14b91ae62c487a1046a16d444787ef29be0ef405c4455864a135c16a8029003e009400b89410b121e8411a85b5111e1fbc0ea85b107da0fc41f9845511ea3f3406c8937102a252c2d581b92cf214ba22ac3ef07e21154b7f894288ab16243d082350b6a223c45e888d110a0fc41f984551296205449b83b52d86254226bc2d50d72135c49446b985aa1ae44bf81730fb91ae619285d1004a177c1c2891312121e6c4ae86b911f25efc4be83bf12ca0b9c4ad868f059a1a0c81446b9899625f226bc1731a350c964aa8a8f09ae0b54c3b823b0f4e15a42da88910fd60c940d1807109a9135e16a96ba864b0fbc1f9818102fe280a16ac2d5151e25542e880250bbe0e1435c42d585aa135c19247cb87de0fcc37c86fb12c1135e2b480b909ae174401285df0d73244c17186950172148e141866089af0ee48c5432587e6051c1f6852885ab1b3c27b84d7064a265c0b982d50a461ae47d183450f951ae64cb89748a47265c01285df0a4615bc53f894b070a244c48489e1079661ac0e28a13059a0b8c7c145239f460f2c8c5890885ab265c3d086cf004a177c16a83b30772244c48482e330d6071450989370e5e15bc11d8f870b6a0bc4b91888e85ab148c4cb85e30ba200942ef85d907e20fcc49889d5138e15bc7db8fb31f3e1ae416a83851f0e244c1714523932e1b3c19f85230f9525d62b7858514991f2e3d085e30ba2177c1f685d907e224c44e3823b0e5e15bc2da8fa91f663df4447947f117a11d43a84523932e174401285df07660ee4489890905c661ac0e2868f142615bc4e144d7804a177c29180b90506135c7bd8f9d06763e841dc82e912260b8c7c243258b620fc41f980b9064a1f2c1a08347214242642c48975076620544b24fb1a39e2422516c3ef07e212ccb7f8a2c93830fb41f789c0937305b44dc4fad8486081c7b0c225035928ce08384a294430b8c81a49cd951a1a0489e49c18892112c0538d4493731bc468d493da62e56b2480c029003e009400b894090eb475c484445588aa464a438c23303720792437c72f0f461d52434d389072120de06b931890670bbc7e5480f901e3f62417c0f1278519869c38fd88a9b0a0c05c80250bbe20ba26bc31f050602e42e880250bbe0c942a686610d2a135c417c205078a0b9481a4661850602e401285df0ede1dccb2182e5184915361418fd90ba2177c2a686950cc1203e81182eb1e8d198614180b92c964f0a2a6c32501721dbc3b9904d05ee421a26bc80f064b28cc14180250bbe0fb41f883f30cc23fb47f78ff108e604c435c854d242e135c43a8871106e21a4192941307120b947e546618cc20fcc84184f920f11986841987d07e641e401f85ff0cc1205ec1a8f5a90231a54865480f85063f6405c85d10bbe413417b9441210d1f2e1f683f107e63e9c2948fb11f6a3ee42a684f92a25198623987cb2975172614185c90cc2200e7ec82a3201119862e482a1063e007c2ec83ef07e20a749228a2112260f541c0906f20ca12544a19243295d179e2ff95c88b9328cc14184d507de) (q (ReplayFast.packedGroup 6 0x16a40758183030a43147b5803901ae034c3e387bf04261f6442990ad07fe038c2fd850e8103007c00b8c43005200944a089df14920b5407a8a5107f21df4192808107de224491f8fb087df310c07c8a0b038a0c9429486f905aa0fe4523887f126e57ac4fa4081882a007c00b8c43005200944a080a3022614a44ef8a490df20e4c16a80f514a20fe43be87a707e60fc407c8a0b102a10ac1f683ef12da16a447a90db218a3c6c44880590102231c2fd85f10e35105620a80f5064a135c51b441581ea310c5288a2b098e243a07ac3ef07e603d419287b32b86150a07ac325188617441f685d907de0fcc9528a49072603d45218549138228ac20a90bb096210e421d890f21ba16f47894549988625b416a8a470052007c0128017128205dc0a5890a81eb0c941fc8c43254a25b40dc8393149214a4014801f004a005c1f783f12dfe127452a890f01ea08c42648a2b138225040c094608727310c16a8393148d13561df93dc87f3310c07c83f107e6282c40a8a4c87ef134429b821924f90e4e1c99118864b310c16a8a470726178c2e882d50dea310c29483ef07e6296452686d107ee134452493bf13be0c944fa43f787e643c21c9cc4301f20fc41f9881514150b9e846887320e1084e07c8212842b1e4c3bd4213878e26ca0dfc1b90af60edcbfb40f987ee084c4a8821307ee0b9c16a821501f214a43ce81bf072617442ef83ed10210e4e4b88a6914d615e42e885df07e20e4c34a846b21d10e4e4b885d10bbe0e4c34a854c872725c45348a6b0af21cc423592cb110a23449f4887481f306fc16a821507ee14a43ce821305ce29b42c2895114da25c41c98909079603e42d389230f1a44b21c9d3e924ee48fa173c21307ee162c2f185d105aa06fc37a89fb05ce084c1fb85290da2178c2e882d5037e1bd40128017072629a407890e68727084c1fb85290da2178c2e882d5037e1bd42d784d521cd0b9e10983f70b16178c2e882d5037e1bd44fd82130bc6174416a81bf0dea15242d642138a520fdc2f185d105aa06fc37a83ef07e6084c1738a69148e29343688393277e56dc524439385aa291c1fb821305ce14a45348a4d13ea1bec1fc8a4913be0c961bf890085cf08544b6421385ce085429483f712f20b544b886d11ff21e74398832512b60eccb9c875504260e4a192c2150a520fdc4bc82d512e21564489832512b90b9e528865d132e0fdc2f185d105aa06fc37a83890a5200942ef8a47149a1df4368855912260b9c4ed9039059a26f232ec3f107e60b540df85a7292a1e3429483f7148e29442ac925d12111566398824130c50fe649b88872f9d0fde0df8a59037e08544c082d514e6178c2e886f507ee0fe42a4c6b909ab0804bca43f78ad2265c4a24325859a02e210ac1d50bc6174416a81bf0dea14a401483ed002e0fcc26a82150b5a15241da8325149a291c7df90f307ed15260df81d505aa08542d684d507f3178c2e882d50dea27ec5394215842a0fe4396854889ab13542c8858d14e5135652c858f148d0fe610a83f909aa1e4c2a4c3f107e6159c10f85bf07f30754012801707e20fcc3c6855f01e20fe226ac21509aa4d5c94481d50bc6174416a81bf0dea14a4012801701d61524c3c8915124e1b4487345498ad206dc16a81bf0a522964523890f0f3a0ed43688231268e035c05c44d587de0fcc112854909aa15a42ac87990d320c940df852905aa29645238a490f3a1b44b30432583aa06fc19245bd8142197226ac21f0b7608560ea81bf05aa00941f6801707e216bc49193570e5a1e3410f84d5042a5d3c0788f5c89ab0ea41d683df1211085629482d514a2296452382352e7106fe0df83f32266009400b80f1042a06fc39c903707f30e2400f801707e602e41418a3107623b4c9cb4215837e287411383f3226629d44bc896d07de0fc4253849d12dd06fe4a482150f660fbc1f881bf269a16f494589090446093c24e83f9269a0b5426a89150956296a26ac9090a52178c2e885df0bb21f741c2894709aa250a1fcc5290052007c0128017070a25020dfc3f914aa0fe410a92a512fa0fe42b4821512921ecc29487cb037d1f761f783f3277e277c49941bf92120eb43d481bf25122424bdb891e8f974a941f683f12c96253a1fcc569129214a416a83ef07e21e941fc87dd0f961a6434d849b14b51f7629482d507de0fcc41747cb948e0fbc1f88d5714b65bfc261891487f314a43d28569042a4a944a4873307de0fc41f983f912da1f2c3ee88a11aae210c4b791dd2f2e25ca3eec3ef07e21a6434d849b12dd0fe610a92a5129214a41f683f10fba244c484964b07f2253e7ac877523ad0fe63d28569037e1ccc014801f004a005c1f783f107e661fc4ed894f1086477499f8a4907f24efcbcb894113ea290c1179424929f1e941f783f330fe228437c86fb30ea29223eec5290f4a15a410a92a5129206fc39982d50bc600941f6801707e208cc1d687dd01d625547ac8775286e253c42692ac929f0eb439983ed07e6253a4aac2330ad200a400f8025002e243cad6893d109a052c421894107f24cfa3eec3ad0ad208544a487330052007c01280170fba4abc42687f3108648b499f814b07f225023eec3ef07e25bfc2b489490a52255406892f30fda221489b91dd06f21f724aac3ad0ad2252439982d50bc60fb41f883f31eb2) (ReplayFast.packedGroup 6 0xfac6498a170eb6211441c9395139d0d8648485e3060a242c48a89130372152c3ad823101ee099c13283eb19261794013869d0f5a4ab442688450fe60874411883923aa47e4499836113d60d8c0bf835f113a24d484d854f11fa13cc84b43618eb61a749568845104647e48ea88390f5a03dc9ca918506c226ba499c1b904621d6c07b826704ca0fac649856927ce28244f9836123092456485890912261d6c11885e3255a211441191d507d6099c1328c93122a284416689c4922b0facbe38304922727fc1bc8a8a92170fac18287b31216244c53d87390b2a1b9c3bd4913898621b42ca8a4a9217242c48485e307d60c143d981b912261eb426181570b6e08c4013801d004600542b4859f127a25040a58a449227044cb8f85e312263d5452949138a96178c089830507d600542cf925312265c7c52980d91ea211ac7a9490b8bc6044c130826512165c7c7ab89ce9217242448a81b7121524561f58305121e099c1328c93142e28440dc890a921f1ecc97a490b8462178c3ad92ad109a1fcc48a80f7043a242c48749158bc6044c182826104ca093cae6971f0ad23d5c9f389ba921f1d6c34e82310bc64ab4422882301ee0c2c133826507d6324c2f285d30bc2176c49a82cd1261242e3ad869d01ee2114411830b04ce09941f58c9302fe27ac16689ae9213044c133826507d6324c5028023002a03a448f89b48bc717642f183ad076226d22f1c26704ca0fac64985d9100e28122ecd1d706090e361c685e2860f28140db8966860b242c133826507d6324c3ad8263126626c44ac89cb036e08d42ec85e3200a0e341838305121e26bc48a89091369243e3ad8305060e0d843d7890e8bb3099c13283eb1926201c4da83eb04ce09841a685d90695245613382630f5e4e044268845043a245444e49339216099c13283eb19261d6c166896304c2008c00a892f076e0ba41778a05275603a4794492fadca1d62487d1b31369242e1f58023002a243c485930d11fe03a44ac82651e6a249e06c89ba9217243c133826507d6324c48589b4921f099c13283eb1926249c497890f140924be133826507d6324c0118015125e03a443a8f34924f099449383b1203924be98683ea924f249c1f5892f07564eac4b3492f84ca4072493c023002a03a448f897711ee13044b5492384c20994b3a8fce923f0ec43ac490f84ce09941f58c931217201c80e43eb92160faa1b1c8451046213407b823d23f20d8c10e48118f4656b497888f687d70fac1338263102224bc48782cf06ee26ba487c811125e0fac1c289d2902320441318261057e17942e985e10bb6028405388ff2d2e13244e743eb87d626d2408c983121e0fac130826313ae204480282a31fa124664a68a23047624e2408c8111369245637b96ae9227005c2f285d30bc2176c044490f9226243c4d7491387d626d41ba89829223099c13182ce9217174c2f0868f1215243e133826304ca0e841cf87932bcd0faebdf83ea921709841328c249213099c131836d06d61e3c480c22107b90fae8eb83eb04c2174c2f082650d1e309447f84cb139d23c61338263169921d64b180d712090b56bab97ed05a90fae54488751396099c13283bd076628541f5897690eb272c54488751505221e074875890eb174c2f086830d1e414a439c24d239920be4958b4d13091f1e130802304ca00545374361871a0d7c1b092148efb1e8cb65475b8eb61f1cb11877d105e247425a8a628efb1d6cb11877d150620be3be875b0f8e21cc417891890e71df43ad87c7099612dc52f486f920e24141d688f6905f12cc488481f89ea14aa408c3af1361201e4038959075a26c2403c3ab076e258a16ac26104ca0b523eec4a9098624423ecc6850d02275a3e3c1110d5656ea3bec75b2602098c132831504464f8a3adc5d30bc226b43ad89d913ca1a4434287c713c61df4b7282050fb227a4846858b275227723bec9ad0bc2174c348877c8fb31d6c1e896e48f9717842e9869104c20994bab90348f8f279425f89d88efb098413290348eb726b435cc26104ca1ae4612475984c209949cb46b98ba6178434846998e721dea32ec57d10dd178e133903a8bbf0db41b5878f2f99176637891cf23f65e3a1f7c1d107dd17461338265078e324a2e4c017020e0664387836f29de5c342dec0bf024916d63ad87830eb1169e166869d250a1aca2acc7930f1e0efcc3883a28a9b207c41f45499d4a3a2c25993788a53189c15d92128a4700f42fd91e08a1f005c37287932c66539226bc3a3073e19e44324415899612fc56843ff881606aa1fcc04701590fceb87907108d641720edc1db24750fc611a823304622bda1f7c26704ca1d141d343ed846608c448342838ace158439c85ae817306847814025898612a454e4017817243dc00b87130b920a0c01285df0a460b947ec908720820bdc1ca904c87c71954163439381ae0c961668f3485ab3b5c76f42138f2a1dea0c2c6b509fe201a0c1c3bb231503e63db963481eb06e4a4140e385960c22040c70706e100a63d085b4802f14a400b8081070a00a2040cc4301f2282a014c32512120f0cbb5401fa65657aa00bc415085603d41928c4301f214a416a8029003e00941f183ed002e0fc41f98a0b148e23c452883f9128220543be89df14920e4c37c8081121e08fc46a889110fe21e41f7853712da)))) (q (q (ReplayFast.packedGroup 6 0x374006883510261efc4008263050e0c1ca1391770b860c8c192835920010c9603983050376249447f875b0ba2241416682650ee240aa183c0730376249447f875b0ba22414166854e850f0984131826505f23f041ac9473050d08767938f3703c2051c01d812d14321efc79d8801168501d60398305037624941e888f70ba224140db83cd11fe0fac3ad82cd120e08cc133826304ca01d448183071ffe0d7410e430786b6087203ac073060a06ec49283d111ee174448281b7079a23fc1f589070466099c131836b02f20872039c1bb0eb60c141d48023002a0fbc1e685d107a203a4183807312b2258c16680752b5a211441191d512f501d618283d10f5a25ea039c07300ea273a039c07303760c141f783cd0ba20f44011801501d20c1c3e383250f960d7c42647cb860a0ea49568a1686bf1d6c07b87e111a601c4b47432581ae0c141f783d100460054074875b04ca0c92183c7c70eb603dc133826304ca0e341838967140a035c16683eb1e6e3cc410e835f02f20dac4f647c7847a08c44b343ef83761f2c4eb43eb8eb60b3418283a910522104185878725c90e361828949136906f61f58304837706ec48e87470eb60c142e985e104ca23fc34786830f8e40a41e282cd120906ee0dd84c3121906ee3a397ed2eae24da03ac7cb098626ea039c1bb00ea01cc4d541bb93061d6c182826704c6099447889850376255c1e28987059a3ff41ac901a837723c44c280751356260c47d83050eb6099c011826304ca00540ea80d701d20fbc1df8987059a3cdc1ac8f3080eb260c47d875b060a008c13280150ba20f444c380e90726255a039c8fb125608dc1c6801d002a02a44c1875b01ee23b418283a904c2095c13287f912ae0f2c1e28989130e1df4166884d108e3bd47e3821d103a045c0398075037a06ec17f800d10122d0a3fcc8fb046e0e344c1875b01ee0c1406b83ef077e1fe44c343ef83aa1d1c182898907a624e41f7899a94571d6c47d827d12052896248906094471c14392482f84ce098c417490d8f96273a3eec7dd121a298c2558a52943b5fb449b490d923a1f763ee890d096e290250ac7cb11fd27164d883ef1389284e166937525d928464ae81aa80d701aca7b4a0f8c9e19242f44a0b8afa4e32504c1d10e8a4f5427883a294071ed437883cd0ef525ce4b9820893ff033433d82e28bb359ac19389610bb127f612191e5040d27ee383967693ef043c01549f5847e5ce24f9d211053927a6073952c93cf035c79f49e5874e08ac187926a93c70394073895c87f3018c1fc49e1896e56824eec1c713b9277e8cc85cd24e246b43a080c3009a543c07691ab13bb166cbd4851b22611ff6305918c882f1ff420b49d9809227624edc7390ef1276605f96c68c8f1cbc2b7889d111a00a228bc517241519162c985bb04424dba2e0c6470b821912314c6292c4d005e00b984e93ab005cc2546db802e1b6a4e8c01726b1273600b8e009397005cbbc4089802e02224e3c0172f691cf600b873c9387005cbc641cf802e073a4e0c0172fb905f600b817c937f005c98849bd802e58ca4dcc0172d3126de00b969e9153005c45449b3802e5c924d7c0171dc926b600b94aa9333005c9674997802e568a3e4c0170f91264e00b96f29323005cb64498f802e53aa4c0c01729f525fe00b93c892fb005c9e74979802e46220adc01702b525de00b8d3492eb005c7b24973802e4cc24b8c017224925be00b8f66916f005c45b496d802e47120d9c017036525ae00b91a892cb005c8cf4961802e44e24aec0172269256e00b8b888d2f005c34b4955802e449a015c017005517a600b85e892a34534c0696d12dd9026e00b809b2b8a04924a7c26104c60a9a4a6c70530c20d1c3924949879a275a498c5e50ba617842ed89af11e224c24a3c0a328192516bb187e4928708a40b281ac81c3099c13180e0910f08d44434941846a26da437c3bd10dd19761dd865c92730eecb98493784c25fa2499c2a9289924be39c973a9247062cbb4491f83225f8a48ac3c72d15244e060936a88bf1a8c22f490b80a65792484c01706061d6c92447098e125882443c7a1265913962f284e490df037cb05417b84be05ea403ceb32b291f36b1c97928eb30f5459b46b98b1a3af22f1c22f237d01be087806e8bb31e4c1b943eb879626d2182c6b913760c141f592a5139612fc4e7454f84c209947e3438d84ce098c0bf8181130a531c4cc43639e6a0ba4794430586c60c14497895886c7099c13283eb19260c144b1875b04c2174c2f089592dca1a4477482cd12450d862ed8dd524310c161b0826704ca0fac6498023002a176418288ff10de221a182c3052dca0d8cb8989bf137612a44e7436387d65b942ec826704ca324c48f8a05100e1d621b0c30523ae1d6c48485e3046203dc1f5830504ce0994649826306c20d8c1c68a17036e242c3e688450a9d242e133826302f20daa1c6c2670eb608c407b83eb04ca324c3d692ad108a208c8ea838d0f9a06dcbe38a10871b1d6c34e826704c6531c0bc83730dee22741c6826704ca0fac6498a11141e16540c0922312690d8e133826306c2531c3ad89090bc608c407b83eb060a1ecc1328c9303720d8c34e87ad255a2134422821d02f20dcc37b889d0e66283c0c0928d12690d8e133826306c6153ead687a9059e2a2a1b1c26704ca) (q (ReplayFast.packedGroup 6 0x29c60d08fa094df08ac4b0975494db1b9c535c7b10ef129a60e4822a94cf0b642494a6580962f62249c30504ee124a531c29d137e25841154a61844e088c1054a5f8f261e343914a4394ba290c6164a5d87720edc6254a5b83fa07cc1154a5994b20ee41db8c6494b338f41de8c3294a7030452992d494af10dca2e4a55aa4a0edc1dc8bf694a7030449681f500d225da528c19b045521861218860949b26e44b64a4b8f621c92524c04d01d9291e026953694870ef47104a4184a2049251ec3db0f72195a51dc0412a6d28de6ba8b75070a361a518d43d0cad28b6b6c80ec945726fc1154a21826e00aa3a7c7490e9e415250ec05d2bfd285e19696d9005528564ae916e940b2b8c585837915e128067f09121212927b65668ac906f22b721cdc3c707361ef4a8349eb819608aa4ebc1cf0ac5274e3b19506938b075c4b649b1a75e197a256c4c5095926ae09d819a9337505c13548e191c23774bb6498781020dc43118656895b12b46e442ed9fb64094176908c92f717f4a8b49679c360de46db49638d2e150a4afca211b3d256e06580c722c125660eb83d292af12bc2568ed092931cf42b247db806a1f6ca4c4935839a24c60e4802a924f0ddc1c28dc4924b3c349d6469584ee1a52490d4cb0c165e6248ec59b12b5245e11192da921b063411549078d3a5dba482d2e71b31240e0ac8169121124061258105045523fe47f8901157632fcbc99856920313142578ac12f26334a47fccc119d62b0c256979319a905ee19383bf02f523ee16b81cd25de0c6247bc60b002d23ce3d992d887ff4ca41ff47f18b1e1fc2477c24f30c123b6484831c91d7089c8d5911d0d461282159c43d056650ca46ccb4d11a7267427848b9808a603a452c4a91aa121d62fd91de908319543f248358e620ed49ad4829905255a469c48299172560a409c46508c619dc2b14811a8423bba3fcd50d0de91fc63ce961e8fbb06dc39893468b47168c91147cf93721c92191cc6b06451f2e4ff92b28f8f4cdc8af47bf840203ba36ac06105764b0a32ed29d066917ae07e8eb48ba3132c66945c3973e2f5c1d78b928ad7112c31286588ab3173c32c454f8bf6328228dc6b706b2536445286d4892759442f4448f85f2123c49d43f78a3e50021f5d15f10a620b409686b729b217ec8af83eb10b20dfca1a43ef8c4a10a21f6c6270cb50fae8af803d29190e362f385ff25ba577a1afc38328710d7601d85ea86b70ddc6e04325803202b2191c32118b215bc62843218ae216247504307860e160c9d1430798a215ac62742d58bba173c34842a5801e51ba143c107258a1282139c7b30e7618a212bc595251508763cb87910d4e1a8c06a8724837b57b4144914304ea09dc48f897513a106ee46c884311ae21fc1fb41878dfe061a0bdc55915d20dbc3c689008263010499740fd8b62280207dc3452f85035637586dd0bd1034e085810f02b501d60d0940880e7146ca5e4015866a0cec973400d80ea003450a830504c2008c131801501a601cc1df83cb12c603a407e407381a6285403980d501a2036c50e40d581aa01d4006830504c2008c131801502620f1407480fb1e5104c6502893511e20dd44f540d581a6003450a80730542007400a819d00ee02a416a40d380ea1d6c50a80f700e61f7424983050752099c13288ef13ae26c44e283c5077e25643e389b5127215f40dc87a3102203d406c80d301aa24f44268847108622f495c927d0cba1f3c28186b5203605ec8e34075801a1d6c50a82610046098c132801500ea07540748393037601c403b893104fa04c20ddc2650eb6003450a8075004600540ea80e907260c14039838907a60a8400e8263037609f477980a90dfa0df44e941bb84ca1d6c0068a1500ea008c00a81d501d20e4c150801d04c2098c498819d01521fc203ac00d0eb60984131826500ea06ec1668ffd05463f1a0ddc1bd12b101d60068a1500ea1d6c130826500e201dc0dd827d054a49a449841bb84c2098c098c2731f8501d6006875b054200741318265002a04c47fe8ef3059a02a40ce8074826300343ad82a1003a0984132801504fa04c47e38eeb059a02a40ce893082630a8c00640dd8d3a4a3a039c073001a0a84182875b003a09841318265002a17441e8895912c60b347fe8fc704fa0a9406e895e80e7003418282610046098c00a81d5079a174407483ed00e606dc48289b101fb21d407d934480e70034150875b003a09841318265002a174403988ff120a0b347fe8fc714560a9406ec8f101523bd2039c747060a0f342e880730fc2008c0ea801501d200343ad826104c6099407b80dd0726249c79492cd1e6503763ad80f70046075400a80e9001a098413189b110ea4d1446982a51e6501ce01181d5002a03a4006826104c601cc06e934501ae03ee1518f3281bb0e341c0807586ea24c2039c84d10820c141d4875b11fe241c03a8904801b0c141d4875b037601cc49283cd0ba20f44483890511ee23fc11981b7001a21044268075a5224b92006c073037624942e8890504ce098c3f9888100ea003419081311206531c4788911122e23cc9bd892080eb01cc0dd892511fe1d6c2e88905059a099c132901a801b095c03981bb124a0c1447f83d111ee09941308267075223ac011801501d20f3448382330eb6174448282cd036e01d407e80fb043a) (ReplayFast.packedGroup 6 0xe145aa4ba197420e041c38e42a27b32c4676838516ad44e62b38517129122a6b3388a888f7420c7a3847b20dd376e7408bb9070a388269ad39d1a692f7e5ef83771bb531c67618c710b1631821adc35b1785372e1bb8dcaa26f38f45eb83771ba144d666e969d195d326e64d8b54a25b2e741ba8b80a24f0e041ba8b82a24b30e41be8c12a24740141559050a243162472d4dad9b5a2e9a651cca316b93b0e2c685911d85447699583a4a2330cb41cf5103865e0e8287dd0a9216a11d485249db8efe276c2d450f78d2e1512878c5b1276222fc2c0858318b1340669d8d1f06f2340246dc1d71dbd1f963f2954311b543a65b68d69070a349a873d5531a75437e19582cea027437c5b14887876a221a14cc12513aa5d4a14bc29920260a5a065c0cb08c5439607280e70055438e82d947f1fb134f669e8b62890f121c8414b5f87020dd45af4d0f876a343a870cc07077635c268ec3ad1a39437e5b983af16c143760ae816f005534f65b983bb16692fee69e83bb17f5436e785843f2165270e3c989c2a1af05a40ac802aa19b08944d58d7b06a5397e3828a509a17397c69583751a15432694b867ca18b4314695838116e143161c1838716c5430e528822b1af6576a85ecc7d16920ddc63c509ba136345a6f2d61b2ba919a63348b9b07062eda619cde5076230ca534c0412c5629a4015446ba03a411c802904908d6412a85dc305041a083c02189bea15b26fc6bd50a18ada161c5f7509987560edc61050718b0a42621b9c4f1210104fe4b0802b045604fc1b9506781fe55fa812c3f3117e402e805902520e2417423590669b5b32dc1bd8daca13f1e8493c4c9d96ae32c41bb8c9c993732bc1bb8c9a94a348a4528509d87a63a6e193924098bf0c1c74d8e910aee314a183cc5f060d426e3d4931c99cb33942bd8bf0a13316445f8427d997209f46be5097808e5e0a81ccf4f1fc20bac815446da0de11b484150379e823f4c175901ea06318049f04be797ea2f9c1bc8be8a05f04cc09e852c9f9f0f4c19383a69f53616cb5344cd88de13327abc055053535367ab8d4d05de0bd47e74ded8b96175c37a48679f5226ca03ac02f00e9133624a84cd10ce50b2334c3870702387a235c46b08af19a405d849508ae532213ec27d1b5d30ee4ae802b026606b260ecc1d197130ae33c82e0983b3844b2a8375300a36ba5eecded185630741d98c3a97432f745d050199e2a481280bc6ed2f11404e2e59448881705b420550018dd22d3a7ffc33706dd3fee88194dd23e1281e503906098570eac1dc8c2a9ff30cfcaa94d139a2637841d98e309bdb0edc1de83b11bd937ee6fd8e210766377a6fdc3b9075637ea7f8cf4b05f64242406c80d2e6d36ee84382f71fb120ce6dd8bb716fe0de45cd4363a72e0d8c17a88329fc7421421c905a9f9b23247e88f3f05f2414a6f7ce531afa3954708925b1bdd3f2e7c990852012422428d90409b77514c1bb83851b753f0680f8f4105e641827dfd4630001249ea1589272c262e72493c92725f917fe08e85fe9f735b64a684fb79d6a0dba7daceb524813ece114983a9f635b3c1e94f358082483426c8f349f3b53c47ce4faf86864f0a7cfcf9f057d032606482e493a743ec4e992189f57023c46d4fa9809206ba7d2d58b265517fe08d813312a90e662fd85ff07323fea76ec3a70e7e3b727d1c0c309453e7e31397549f3b0d0c0d74f87b0a21a42518c601146111ce23990e49f0b07fcb5a4f838182564ca02431186220afa7bec70f13253dae39f87431399270e33e89c29ecf05840154f658e7e0e9a7a9c7931ea529a64ae8a689eb71dc43048f55b0a21a3a0bec0e502f93d4e33e8eb49ea31a5c1154f3b8e8a561279bc703053d3cd6020956b0261066e00c819a9b3b458c76646c78d8e481a1cbc397074d362e8d785cb2d09303e1918c0f1b1616446ce4f3180d6109a793c24504113c7e11196190baa5d521cbc793072e0dba4f2c32713c91c8e06a87229e37056c0d54f1380d6108a786d0a708a537a61e28de89ddf429c9e14ee58e0e3bc276fc7b12ec9328e1bb8ca29b4f19b439f85e895eb0d1cbac4a85950a392a572caf516520de45724d359b4e34d47214a47948e4f0a76ec7430bd13b5e02595369da71ec4bad4da3805e502a493c92706fe368a059c205016511a69cc84689da338e45e983771b993af6306949c9d6b1c3438585e89d43469c75046778cee1e62750c4c116552f660268bd89c033f8c8654de98b9a539a062c0c5062d377633885e8833700840cd4dc99fca3dec2838ff09b8b182ca4e4dc186061d6c172869722d1355e06494c29aa31d8c3b687989a8b21942e691ae9a6b0dfc5d04d1b877a2e9a66ac2230452240c0d44cd383ae59b2650d8510d1e075c53d4c37986e0ec46f44c6b8486081a632c0330be25172628ce7d176a0dfc6dc4a7994f23c7a621c9b90e452e2606f80db155d2cde06b8c2c95ef3dbc76e8f5a95d70f641ed822325f52b8e57583b315f92b06388985e953b0484a964a8f874a1d0c2494a8d94da1e4c7784a8b8e7629b2544c0c109ae0b7a34acc9322821a52543d14d1eb12a166d6837f174d2a0e30693e094ff60b4bed4a7da9c2487a53dca4d0d1d29e60d08fba94e329c478546c98d920d9cc2885e894eb49342274283850616a2539c277132617a43c987970cf9))) (q (ReplayFast.packedGroup 6 0x2dc08e8041244a5d4c34991cd06d22862531cfc70d2504ee05b811b023a01040728a63060a00ac4df822b02760d3c45c834a94c702dc020811b01ca04741e28a63263a2304996c9d51313269c495838513114c7615388b9262f0cdc14a4a6384c6298c4ea85d505ca4832751c0b700823a8a988d0c5016d4c063788354a5fb1edca934f27838e166c79352fb98fe34ec31d8d38a4771824c28875d0d1d417682d8f930a0e420a76cd20d2a7d289691d8ed9199a18e4667448d891a3d04512905c9fa340d41ca8fcc8d1b3f442009046836718040d9868ca25b4f14110912c94974f0c8af41b3937206cc52546778ce619da520c1071481469e3b883629d0f469c7434ccb9dee33342628ccaa5eb131472752f3808e5fc2977c98f2f25469e8d38b19096a3a22972d7a7098212fc5614fd79d663f5a748ce91098a3a4a96ed4a5282a1a9c8ec52dbaeca27ca4b6c6e50e4d1b8e371896ca5b304dcba452cfaaa6269a966d49d12dd4b2e990944ea58b3f6449d905aa5872a6c5e284cb178511c63839850816f02dc2389295a10e4a462448f4699ff33fc4ff5285ac6e5352241c5d530924b1a238c483016e182c348866f08e149f60d987269897161c62552698f62310a893d1270d1948ae5fd8d1ea42b1ec43bd4b8b87020dd45c551278dce1ec43e750bdb0d24e627e3c1d730bd148e31584488907120c05b4295852a417c8498f970a46410a651cca31b593dde28583ea9ceb2d9c9e08c809c8f1c1c4bc4b5f96be42f205bc0b727ee391cc2e87270dda4fd2723cf01016e4fdc723908502265efc0b582512cfe0efcb5390a72b3a501a723d3f7210a46f402380a900c24024155924289bf461473a42a385462d649158cb28547566c72342958556400c8038f7f0a464042116d55d2d25077e2ea85cd0cb502de05b87910546077caa680b1085649a47bb41dfa50a53c405b92850c420a8c0ef86f30c063f1c32d41df9f8e197a05bc0b703be08b44d880b0845b02dc0ef94f1224d077e15181df01625bd4ba097bf2cfe05ac1289215077e5a9c02290351fc608b20efc2a30892018c7e38261008a02a4bdf93af2a2259fc1289215068a0cdc1a194ef028a554c9b080f30b965a6c26f8e94816f4a14a7882a324fa4a1432f80b12cfe044cab882950a524814c0d970b00c6077caa180af0dd6041c992804326c240d405b95bf21790a5632f808130e61b5414a92a727f6196a942d27d01620a8c7808727117259fc3938fe3045a48147e6833b2fc949f689394f1224e3c0493cc8b90e4d49de5e58e330702535267fd39922992d7e5af8cff06f62d8a935c355309a0d42934c04529e23a8ebbd80a89d0f2c5c74384b71d4532b66a484c51a8d08b66568d390d6208b292ecfdf06ba403a92ac529225e11228e3d1c716ce2ff4b77814b1f2d48564be8a40a3531e54366898e845b3f7c1169060a28f413417d8f46a24f0a8c7e34fe193fe40d27ebd5b91ca93f1e2158f77a7863f5a656d3c7242915662eb85589933089c18c4b5396a632641bb8cac9937162459f4c3f9936449c6d2837b173d1f1e61f9146816f51fc7948fe11f8e3ddc01c87c7016d2bd6b418af4a3030a9ca6a512d8102325e8968c96a06f3a4458884cb1d253ff6844905b0a0a420a151cffd05463f0e30082eb8cb61754a2742a39ffa18040ef93f724aa10ac32482eb1baa334c9d7979305461b9c3d8987b2eca53548c08bca85475c9c34793e10cde612496382a285d73ff4215860127ee5c9c92a800d0d2659dc4dc867123510a8e22b8fc3206e515c15182eb1e653ff692a95d90d2527864f08be485d70bac7fe52559e022afe8d9869293c33224647888718f5174655f9845157e27842e85249931e1282923c975063549167e89457208d490e6668abd0996332a91dccb91cb218ec72b4c4d98aa31342598c52a4570e1467849a58cd2269290dcfd1045a411a7c3c6090ece3e1a82cd4c306c5115e7e1822d20ae41648038457203d485e74a8cc90c763a4a90ad05f045a3f72906c06127de041447451f186da1c2c37a51e18a6214b42c984f4a3bf3f647a382f5209947360eb8d50a38f3524640863b1a954706a4e8362a357352456884cb1a8d0dce27b837298cb0884103442f885e319247bd1bf11ed01d62818074837715d40dd40f5846603d200bd1bf002d3c7e05e91aa93830c144e0430f861e3c7a190c5870641005636080148a47142c291436186c200324e8d30113a120861de882092df46fc4b751038e7e440a47dc2352381042608488fa84af1ecc12b4b4b8f4e2d2a1fcc44307f1471622297aea37f588c006493d846224f21fdc5fb07f546ae00c9776906f0edc41b50f38aee43ca4bcd66712f146a64078fd686bb18741ae519f86aa07d40f68130a3274194811906f08ae4022238cf4708e241ba241d05b09063d1a8c4ce2f1c621b447124ec3a1e23b0c6305185802248326ddcdbb209945de8708d2a9fa73f4c83082f91e8145be7bb8f9905f23c8a862c04128de02a27ebcfd9045a416a7ead0c52add3f0e7ea8fd71f86115c7e3435f86be36941be8e3aa18f1214863516992063eca8afd05b1fb2200c49d432580220c92896d181225944f68a98430a1c70dbcb33896097432e8489e4fb79f6e098c1b54e43a6c2438a657ccaf252a3d32657c489090641825aaccdd195e) (q (ReplayFast.packedGroup 6 0x18043248a7a850f29646ae8d250776300209dd49b228904a606f82fe817f089463240b7a28a4932047c4b909765eaa011c023017e5dcc047409b89725b02047c0230162023c6ea80b7004658ac03180bf27ee026a05fc023016202dc08e962b245202fc04787b91f4a0f7a05fc0b7004658ac047805f00c60104a5f970b0102481204dc041297e02fa047c08f013646f48538023016e58ac0318041297e04a204dc08f237a008c05b962b00c6197c3568041297e026a094c65f017f421483282a708663bda04dc65f210a3bdc51282a7244a37fa047c023016202dcb15811d2452017c031811b008252fcab8865f2c5e03c4bde93a5038e23acb0087cd011e532c3eb408f8cbe1ab41f98def2c29008e05f80b7088e01048d882870136023c132826300460c1426c813b02521c7c38e83e111523d6c3308b5e82534d848cb8911025104ee18281ff2f1d04a650f899506ea27e2047c0b706a602fc143808f0e3e02dc4d3864f088a1b7492483e1050e4f1493b408f850e04a404780b7134e02fc9e2809b0c92193c8d88445088e10ac02082ed1c0e5d4c07896b513960894060813b26c20c8c4de81d7138a3b7c72f43238b5e409209dc0410a5204ec36a42ed8252023c05b89a7017e46c402089bf02fa27548614129817e02dc8c2937123623cd48cf409b816e0d4c14386ed017e02dc22380410136008c18280f128aa555a04dc0b72622046c0478287013602fc8d88445088e0104817802b139643940609559093a4f14324864f0c6a10ac8cb8d9b08ca283c094892b0e0e2714c3d86f30d2619f2094c705276e271434985ab26060bb422b832323d2303c880812901ba38aa232c70921be24aa04dc0bf088e02dc02080610daa269c054902f0de6026a143c0b7050e0d4e08e90c485334c8430089d30eda1a3a143c0b7017e269c1a98d430ab24c842228447289e431414386030dea49249d5919926390a1e14c80b7218a023c05f9321134e111422380410bb22194990944f1a8610ac50c88c11312030c23280f12b660a1a50cc9d501e2030c4c449a7844e046c09845d9853202fc05b8d43264246c402092632ab254dc17280f1011e046c2ec93a5078a05f48664299817e02dc6a191b10082018429486d5053202a21a9c0b72622046c1a980bf1a8615649908445088e10aca2789a70c06491c9248865233226224d3c0b72622046c05f84451a86023c223902f13960d4c020802b01824c84a27842b13134c0c8c94353817e02dc6a191b10082018429490cf0daa02a43018299820a275409dc16b020a0a640789825044a0d94060879503ae3f3c1a640bf827602fc84b83530e4d120e078977129a90d76358908c817f02dc988811b023a04ec020848329c2591c09d80b7017e1c4c215985d235e3e4c804908506ba3f624c2cc9d2b2e12cc5a9492b81e2066cba94483827649e405b931101ca04ec08d80bf054e375421587272ae65354373981b264a1a4c3308dff22bd0d4e375835283f707ec0f8822a817f04ec05b804100c202a408e9197017d0d4e37697ac817f04ec05b804100c202a408d811d2ae647ac05f93ef241a484c04d95010baa5c5417281c9074602dc02083c5304902fe09d80612ae647ac96d87b1016e0104054811b06a61c9c22490a7023a098c4ea95cf005602fc06096d91f9e0d94435834a86a7046c08e8061008244bc3158353032255cc04d43538c56098cb6c822b2c1200aa09dc92b0276120c05b931102360474047909700820d4c18283cb2dc90d4e85391bd06a6543c24e918086a743941e589bf02ba5c54c008352925704ec1318483016e4c4408e808f07c24eac3c8892b016e046c84b84a1008227543499700925705ac9f74523ae2a4d8a241c0b72622046c047813b212e010424188c1214e0a9c291892b018637ca495d32d01e1148e99987fd0d2612749424483918202dc988811b0276425c131808f00822754a87849d0fae182c241869088db11b48c943698f2e3d4a09dc369016e3a8c047813b0a464fbc08d811d11824eac8de954d2f7e04cc3c88343054e24ac05b80410056272cbb88693134d148e08d811d12ee3b621b4cea302760da40b5954d2f7e1e3c19c852306d90bb61768f2a86d30da44a7898886d302dc751811b011e01044ea93371d4602dc020811d023604ec099808f00565b644ea81771396489434986f114320d341b48a63130928663ba898587e63c020aac03d02a9177e2538d5282773a8c05b813b02d64eac8de954d2f7e1e443498a19068a177c9f782a7130a030cbb889a7a606331a4c2c13b016e1e6ca3e492b934e24ac1bf89848bbf5efc19d816b077e50142ef98210891286605b8ea3027605ac9d5879b2a9a1e3c3c897bf077e501434991bd023a023c0208a9f186e09846c580211431362ea3e80b6953f25e4b6c9771153e0cdc6c54a9f86a20d948c04a19816e0474047804121ca00ac4e5975303364c0c50c852d210236fc54f837f1d2937fe6ff9086986f03c4ba980c303364c0c8e38e67143242042969216943314f4224413b9d46023c09d8a1926622302613cc27186e553a998c0b7023a01049a28305016e381c9985345860a48941aa834b065200acb6c83691f0f3e1c3494a199432230299fc62f1aa2511a50ccea3011e04ec50c9337816e381cb72933193964c769818f009433) (ReplayFast.packedGroup 6 0x40d45a948e3891a18640a681af2faa067c43cc6612cb518660a686191023099413881af25ae45fc02480c112b918660cf8539a5ca490a286c265009203044ae892c891b05340d797d5033a09348c381b107c2062c3da91290ab2197c215816d2f4a0f968048fd921123c0c02b93da84e3088c93d419f829a06bc138819f18010a163128f3084e309c40a681af23c6067c78b90a7067a05941a193dd050a49043c983a30dd2307c8264285829a067c78b81af06864f7485382710dd2238a138c14d035e067c600819f029a06bc13882631e2e429c1a4833d009e113c92788e702ca05640b683432482480c079802b0c5652243cb95010b5e12347fe95531d2909c60cf8f0d1afd067e0a681af2faa27520a6c28507ca261c4c18c8916b61c9c3768c8516921b9c64587ab0d9e1c4c4f08b5f1e1a10ac11d8c8f2bfa224443c887f0b02322c3d5845307ea14442868147029a06840cf84cf10223c748ac8271190e186c30c853893c31c9c3768c8504761b9c64795fd112221fc2c086cf307e59cc3dc8c7917ca1ca4c0e817f02961bdc64385112cc614e24c3c2851faa0a144c18c8d16b60a146448b4919161eac1f2955b02f631ec4c393ab02d6323c63b97e70e621a7464386f9113e21fc9ef841308a1261e1428b5293070f9478182b521090b4e16988fa87cb0f944c389831b161bccc3d8285143e2d7a1f2c9871306362c379987b07ca19fc142879b23661ee4b6a9765077e397c15489e0943f3b7c3494987a596260e4c18a1f1362291c85391b10c0e555432d86270c4a261c80c4a4793060a144ea8b5a943f260c142807d1e050aa678182a9201127e65af89bd1dbd02e605c8f9293070a1452390a7088227544c18c89168627e450f8c8293f3322c30289f8948f0a1452391b102462e82523c44b050a27546448a47157e4ebcb408b5f010261cc315934f19052afe4ea8b42948f0a1455f8a46974332bc7888ad096b731fc64484c519152afe7ea844b0c5605ac55f8b5399122d0e55c84cb19152afe9c2838716da2dbc2658a92948f1a2452349f9acb227e2523c2850907322c159d5b519110a1614282b30e4e1b9c3498f03210a0ad44ca908685670a141598d8b0de60f948118a47214e27547ec880f05d20134826869307a2120a523c60120b6291c13092252faa35347a38f9308560bbc05c8eaf2099291e82d89d51fb20ba4826868f085650cc8b88ffc87cb362c379860104ca0f92159cf030566429c4ea93c32a0a3f64843842b0882419402c8a470226536a159c2b327865f541f542b3a0b6421c14291b113aa3f646dd8661056609940609457071a10ac78a84f703be1894a73886501aa0f14ad486f3009253445a9981a881f09942074801aa0e17a21f2cd4d0ce20bb2159c3a90d0a122c4ca8ceb23160f3465942859e060acc85389d5050a0e6c84283e5100224ce6e2880e9003182c8538fd90be6532c774842b293a594c3488113254e17547ab917a87cb0acc85389d5210e3d544ca91b31e010e6e30290ce850b429c7ec9009050a4b2c842861d28522004418936d06ae2afc4604285a012429c7ec8031210e3d4c33093c3168617e41cd804d10024214418828506063e0a159cf0320b60f942bf91ef210a0ad44998b5b05661a4c3b887751ff924ce82689331e8e477c17792030c1a408c008804f27c2530c7c991b30e7602e40ec88c12cd62cca499d04d244a3f6417490230d26605ca4e91b30c122a04460457fa0b63c0c843857f1eb624cc84286e9056a3d54a2b8b5b9fb20d141a195531f2602e45ad49338cbe46c421589d51fb23d54a2b457fa10e3c0c8268dbb05f63d1c8d88def210a554c15a8f55199d0f967bd8f672012416c78190850dd217c44998f3507ca13dc34982d5236623045d0899d123e15fc903908320f250dc9dc4f7ba5963d9e78190090552416c84385f71ea63d547ad839b210a1ba479a4f5ba7860d0c1f54f558d0a26548d982a28737015c154865f236210ac7ec866122f603041cd811329a13d4e843904d1b760bc417d90231e8e35148d78aeb0b9a230443b94e69e6b24cc4454ea38d563a8a774d333299613dc21580ef22ae452a523cfd9148e4e1a1f5cf931e8e416c8438caf05f641341a2833721124d841f590409d5f0d1419b908924b24102751c1110639397e31391fc9be7595c7804b9987720eac5cc4a0f9d6a0db235ac3bf02d65012207c71f0dda1b7420791552a0e19d406a440f8c0a099433c936b141e004420744058d6a10126f7c611235d362e301871d0e3e1b9c7aa4d4d8cbe077c893439ba642539c1df95a90736350e301865897c71a0c5f14d258cea19e48aa4c0198021c9a663ca6d0f2659da632d5871c593186113831c986f18ac2254c0f82665902600c3491e2d2d4eb5981770036391c14e4a9fa81e14aa505c6830f3e282a53dc04f01e5287e10e9792943305d47b349f99912320c265979315712756c428f0293a7263c8ec49c581de3f324d3c63921091a3e0ef86010d1e196c3118d50932b55e4a95493184a21ee41ee492b9f9a40c41b148eb931e126a3ebc3a107460b5c4984709a3fe3b3a37ac4bf0b0a39fa35cd10303a51766261972a8b572bcc25b8e2288cb1ae4630445789523aba219cc03036e345a1efc68502510d4e28190ee86473fbc7bd85031fed0bfe7748d4c85db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67e059814d1baa193c0cf8fcd14f60faa0cfc0b3029a606407740b3829a067c0598299091e06c40d7824f09060bac2dd448386863c5ca5a83470dd2554c66141b1816606c4241848f05320f960a691bd07c9123e14c80b30362114c241d0a712650a660598299033d06c60a6978501d357c407740b3833e02cc0d78343278602cc0a6824f0362062c138819f035e0d0c4bb8660816702cc777857e816702cc0a691bd033e197c0748661214e0f92074c0c101d201348a98de901e103a60a691bd0cbe0f92059c19f016603a481a90a71eb503a60598eef08a602cc0a691bd01d25f7c67f8df281d302cc0a691bd168902ce05980e91e1a1982074c14d237a46c4460848f0c0a03a42dc84832209123e0a691bd016623040cf814d237a112c31280e90b7e14443c7833930420db2074c2530a1902ce0a691bd033e099406080e908a6114402688c112c202cc129928923861e3c3158fa88167030405940e98182053429f804d091e02ce05994ff01d114fe060814d237a112c312848f29a223042868511a36216fc2dc86590f660814301926a8a1b0924077448f84a6049c8e193212c31123666086831989120e2d0859f0a42147c93542a98a7e51aa0cfc19f035e120c15481692406477a154c2a9033e09c48f1814d049e24348eb8305091a429c78690008907067c13891e3029a093c48691d70552120c24794cb2001123e0cf82a909060c1413891e3029a093c48691d7091a429c8004483829a0c14786848d2f0a1a4c2d180ee8553067c0d783052faa4b2c246419f833e048c0a6819f2f0a0aa21f2c6e913490bae3d98692855305340cf82a923ae0bac4d286e9214e0f9497093e502e60d521f2c14d033e0aa417591d7134a1ba48538bd918490bae0a6819f0552475c94484510f1e5a048e1862b06e22302154c2532642048c09391c3259646c4b0c8c24833f05340cf92a50d2605340cf82eb2646475c15442eb829a067c9528693029a0f948eb82eb1b750f9696591b123ae3094460953700920d2c193932129cd067e0a691d7033e03bc17591de85530aa47e6419f833e053496591d7121e271407782a99e02429c7fd949b1eb108b6a839218833f1a4c0a691d7033e08b415482eba14e1ba478689a4845b067c0a691d705d63c5c1f290a709064d8411644839e2e429c0a691d70a62164c0778ffb29365fba1f2cf17214e37bc1f542a9984a4d0c7e6419f829a475c0cf82ea845b2964826419f81de24ac30390cf05510536116814d0e4e1b9c247414d87ca120c0cf8c8d0a1a31f4644814d035e051c8f18be502da32142c18b4b111e225c3f7884f245a31ec9788379191e57ac63c44838d1e14442478619090608b40a68271033e1dd43b892d726661742347c14d0a22120c13892d710224134912902305d23f62288c483091e14443b887750c3208b40a6819f035e52f42e8d5531ffa3372288c14d035e0594241822d033e05340d7868f031a17441a48609068214447db468f845a067c2e8848f0c321434241814d033e06bc8f1875d0ede0d041d19083209a574c5f38583076e30ca30cd63f0299144633880ef06c514360a6824d262a123e3498483829a06bc0b2822d029a06bc2478727068e0534247822d035e1c9c1a4819f060a120c246cc25091a3f32247c14d035e123c1168271033e498428683472aa5123e116819f029a06bc8f193dd091e14446468b53045a05340d786190692554a30cc14d033e21e2288d3dd1ff630940688349067a05b4aa9839f19da337465a8bf5194e160c0db9326891f05349ee8305045a067c0d781471022123430c8c89191a2f94ae891ff2aa61b3c1a4816d190a160c2889085210e3d1c7818fd9087a123a30ccfcd06921746aa9850d99da2b142658cf0891b09c40d7850d0182092c43343e5acf60532176d147210d0bae52a904c845b0534116860107ca0bb4b0182ea85db0534246822d07ca09c40cf81af0ba2003425a97d516a60d8c1a386f3093e19bc176868e8ba3003430080ef0486219cb29977087cb0534138819f07ca174225ac6010ce24f844dc87b10e4a48eca8386da87cb08b4300848d029a06bcbea819d096a58a449191290d22077c335866d085645541f244b5845a18040a681af04e2067c8f180ef048621840b381b12666062c1f79653089612d2116c14d035e5f54138819f0c3208b496b88e6845b260c246814d04e206bc8f18049130e580c8bf824b045a063c49682851f4603c24c3c14d035e059407745d1a5ae17424c1c14d04e249844c1492d83fe0c144f14619891a05340d797d504e2478c132861910221434496911f0486059c0b181b11366062c0669129130e2784116828509452786215864f24de3d645254987829a20444c1c19f0ba124b60a682711022123430c819f125a172c2e6864f045a174425084270842547a496c14d035e09c4408850d091a1bf413297d5033e174449689ff0cf64d5435589b90c4e29345a98fcd213a42f2496c14d035e067c246881104e214342e8892d045a196c31284a2925b24b4220849c925b3d6492148e384ca349406a4619829a06bcbea8271033e478c0c7886122fe4d0c9e18b52896b0124ac794cb093e558455d8cbb096a32fa246d2cb0c3212340a681af2faa067c4718879a2fe063443c48e38c3205340d797d5033e238c88f80ef11cf) (ReplayFast.packedGroup 6 0x3a842ec4c3f844e088c1034c1b92120c62595ce1d1cfe0eec6234b1f9cfe39ec2598e648bb3176458f84a91655228634e88a093ef042c4fb4c13a9ea443c72b4c118206056a109c79104253006b8a97fa97eb428467246338f2218ca10ac78f04292f9e0fc81aa97cb188cc2f40cf819e1a5a5efc9650ef52f6658684c31cfd2e9e7428e9d096e2c525d0cba10b1e16346684ba197ee162c5f54465860e119462f457398be15cc2c68c668ac3071c2b04b99860a440c1cf897518c12e3666c8cdb097e332245fcec3117d2e2e007978090c7218cb9b46b98d7213d223bcf2d1fca11dc7f64905920a503a5c4cf2f0b523d0a5b9c3271d361e4c1d04b6d81de05bc0fa8a2c96b70efc92b4b55802600849fd80f296a71cf42b34b49858a01524b3c9671cf10d7e1af9134968f4264b8d8c2e968b44941c1837518352c5e58b80d718a52d0e87898671d4d2cde1bc8c1095fb1e9c38d4aef90ca3092571cd272ea235a255fc45b0b512aee127913e957325943bc4ab39b5e38441bc8e5894f7155460f8f3e94b33cfc08b8efa94ab3ad4964431d99aa0c72525d6d925a9205679d89ff102915562aa8f5e9257292c4958b3894970edc68d4a478e3217bc03a46c780261b1a50fcd97059a38124fcca43245515565c4855493e7373c1bb8e3a93c70dfc1c28da493c32c6c57983851535271659b8af0930f2dccb248d2c921f243c549498396ce258669083771a050d6e1ad8e2a926738845dc83771b7924b65ef8e449247248c5b6492b87722d1a491cd2706ee341a487d4591599239ea258b648e9341548298749209d238ea2b8f28912f3e647c082f31e45225615f805490f30b1c02a4861add6386a408cb0b070a2a623acc0d70e071d646098b3906fe30e2380c3bd076e2a121fec1a107f91a3e5668add070a2a4a327cbf901b22b3230ccae307721862324c34f2e2a266230ccafd07562bba2f9cd132a6917460af81ed00d600aa2d1c4e3226115fe461871a8a7f1dd495a451197322e9c1d98b8c81d75b6407544ff96aa22545cf83871c7506ce85b90a509fe42aa0a6c34d28760d52059c06d11510206302979080ab053404080b303661c9c02a96ab0a1b1dbc3494055816606cc0a692fd237a01545af41b3810203a47e140b381d2020432f80b3035e14343059182833f013c90140e9810201540a6819f01d206cc97e91bd16be06bca5a96aa81d305340cf8dd5001a020407487b700aa06cc39395730e525b8c3818f0d1e2e523c3498c810ede3d0a0d9c14d033e375402a8649036606bc92895992faa1a246458ab9098632020d9c14d033e375404091bd0c02003402a86932ca627e20cfc081029a067c0d792cb0d2623f4a5e8452833f01540d990a7033e3c5c28844b590d6554a0d9c19f08a502060d980810a7e1c9c2bf80550102053429f91bd096914fe04081b3214e3c5c02a8c8d2aa614fc2bfc86b035d14fe04081b3214e3c5c02a8511991a554c5a483e590d602e20d9c08100aa06cc1f281af0dd214346008c7e8a1b0f9413891e3029a093c48691bd20010f960a691bd00aa0f9425ad2fd16bd103e685965a873718f46b641b388a6020602a814d0366020485386050cb6189c344865f18fe322c6ea84c9157102060d9814d0cbe1edc0ef91bd1baa4a342df800d044255840404361aa82322a0d9c055029a06cc1b08dd52f16055ca0c80b916ce2dbc2618a9286c305340d991bd214e01541cd8689191a31f47ea837923c609c4127890d18f106ce0a6819f02ae05348de819f1baa003432487b700aa2d7c73a870727a2035433b9302833f05348de80550166478c0d78271049e494448697d5031644a4344965a816705348de8fd500ab02cc0a687b7033e1ca439380550366182c8538dd501d200344dc867122920d8a0cfc0550366429c0a680b31baa03a4006819f2f1506ce02a814d01661edc0d992fd0e4e1ca43048361081e46f437484b514f606bc90244b5a37a3c5c4c689b90ce20d8c8b896ab2409103e0a680b300aa06cc39387b70d264a943b7928b01dd0d8630480e91e1a1a4ca4e91a6836701540a681b30c020d846a641b3829a02cc02a8dd5001a03a40d981af2d565f540cfc4b5033d06ce0a680b300aa03a46ea800d0c9246f430087b70366463c349949d08e2103cbea86e726c257cc61f440f86c61dd47a18c96833f45c41b140e99baa03a202ac0b300aa067c393840f27ca3bba207c0b3029a055c0cf86e9029a02cc0cf92fd00aa46f490243eb8a4210220cfc19f029a055c059419f80aa0534059819f214e1814a828fcd206a103c9e887030cb50a666d68b8b1945067e0a691bd00aa02cc6ea93c52ac2003411081df01034814383808127a2189c06a4055829a02cc3db928d033e053405987270f6e3c3478b91bd23d64bf421587131b760a641f593c72b2e1b9c1a38ca322de1a0c92e8f071fbe27cc2f9805527b10fae6ea9411250e03ba14cc453033f02cc0a68157016605340cf91bd0532429c1a191b7068a004c9e893610e021c1438391e1187d0a660cf8299206a02cc327814d1baa4f14bc5822307d6110493a8cff0172595c24e848f978a120e54d84b717750fae8de8649195e325c38388e327a10a66059814d1baa03bcaa49286836306c406f80db156506c662780d71621067e059814d1baa60640cf90a71389)) (q (ReplayFast.packedGroup 6 0x3236b6280a32ee614940b68351281a173c2e596bd01424fdc125985d253a06b49098189054e0cd47e89553191931d687083b9076e31d23a0c7332715157e9ea91f505ca1d042af4dc7895e371a04dc09b1ded35366228e1b037e39ba5efc693287e2f7a672c69305aa5274672499b991a589463f49479a9a266a452cf2b0bbf22942ef8d66920302849f79213241a24042ea80c88a4b183c2928947035d266eb369447133531a62d88c6929813a1683094331fbd2b9e37d8ae69ccb08a40a289f6986f1b5461b447f88fe4182722cf590be537ce54390349bdf300c6b583b51a2d016e02d86b7082d37a694d8fdc9bbb3f64a2b905a9b9f1ecc2db8c838ede320a6e0c0ef03fa28b26d6c65508a535fe14493549a9b50fc16a96530e223542685c41b11d5238e4718f4099ff3ff4677d05b28663f62653cefd022e3d02641c77500a12ce6007801b083d2a465488b38979f2f3c52a4c7b8f2e0c62319c78f0c651d463ce8750989f487ca5e834a97f741c45fb858719dd2f3e3648fb497130fbc2254b85b0520d523eacb852d19150e20e9248818f031c92440cf819e150a042c7d500120212488c6550e4d1c8e4888722924b249415244659d6611925c3d41b18f50c861908c82968f46fc92341bda37e06f22d1c59b0b452ca63d191ca8ceb0f0ca49430f844e0c3a189c675062528861338a20951f09946ee4a7384c229ca53ac73d227129be6e082e2882f0f9c20b4945928a4fe24e1c79713851c8e3838722942f099c50b4a6784c629ba52eca67151d1b2613386c88ff3180c3fc49e194ba2fea444c43b1111266ea6692a10f7a4fc23ebc32f0fad0cc6475849d066227da4a4ca75058d23b632685e88e0325242e7920a8d33367c34ac7010e05107e20f8c868b7f0f6cc2183d8819f089411480ce88930c6c062822724110c1e01b899a802f511ca668016841b34d454a84cb11c105de4df820c82bf0a2447640e982e2057c015405180a21a4c4c680e925963712074c693287e0b540069691014e06bc0b48159297a03a42298601231e2f3a074c0a70f66488c9ff87611afd0146a1f82d50d2600340748177259633fc3058051297a1a446538c4e82ef1a4c8d980e9287e0034224860d067a56f413a949d0cde1a542df80ef0d3252f45c596b302ee5c145a98b29060e27840778f63124d0c1e5c485a9060e2d1c8584b29882a27846cf469981d2112430695bd0cde09d4a1f82d50d2600346538161179d16fe30695bd0cde09d434982d5001a4a940ae8bce889303a4a1f8693001a11240778b290f6658dc2df8d4d043e1a645c380431b5a114a5c3d6b32d06382482c46998d262ca434c80e9089258dcb598f2f0f660034a1f8d4d01de0a842158b86989f05843378bcf996a1762594c44901de2f3a224c0e90d264a940b7817302ba52f46278415165250fc16a8693069a053492583c9293a1804224845300c625c4b5b4b298d2608540b994bd02de5afc1a68b2909e244cca4f958f23ea0d8a627c0e90d264a941008bcfa3be105252ccb4722192786306949d2b7a45048eb8693254a03bc48f9221189e3a645a38a5913c12ca63498d0b2d7e06649758b6d06c52be606c8ad295c319c4af192ea8d9751c407783c9066904ee09d8ea2882b10548d5449995c22be2074c35509325c9c0744499a87e003434983550c1a25941a7827509324a943d9972f0d3249bc6cc90810d9653c405c8b9f179e2cfc5ea8bbd16d61ea40df46cbaaa63a5476284c3165112661aa84990c1a1a4433782d5001a371422088eb0bb1126634991b30bb20d546e294f105aa183413a86910cde50fc006869312ca594c1a7844b093e32d422f86cb04461264a38832925b24ef45c489269b8b554c9b94dad8c0247026bfc453119e26049f84d4d8c1649d45ef46998f66165434c4d1bb07227fa189c3132c31105668d841509822b6a68dcad90986359a685c2891339242648489750631340e04f8093005533fe224845300c642ba637cc6f0af63b22672cd63066915ae2b5845280df0254147819500dd334611f961c98d3161c2b68c68998b369c1d24cc1831a26b675a89ac997f3c947b985031ed1320eb6f8c828b5716ac26184ab1d7516ae75584b71d19120e2d58e2c804b00942414cbb893e127435384268d971b2c0a18cb48c573e4c84485092105043e8a2862b021d32d64fb8b2f931e127a591cb23098612ac75c4b23965e12a45914ca78f662594b974b07a9ea2c1a651c24f0355034e069849e9293529c0e38948931b1ecc946494f929e263264bc96f062a089c7b24b218026571a252c4bb094a12f45904c8f8bb2321e4fb84a096a7073c5a94c8593ee272c24e4c7b801a51b44e54c4f9ec6121c2ca8f2e814b0294051802288471ecc94541118222508a210c52718f613d2088d281189d0436210810d0222108a199c96f0666304a627cc4f2e12172cad745d183ea1742641cea70af63b2a63eceeb022e3ca263dd7210a6131e624f85d89827242418a4b079826442c26184bf160d31de0b790ac98cf093c3d99742944b093c78d427d84fa28948064c61a56216fa05bc0b70899201e83d84f9a0f213e482d4573806600f47704465900e3f5c25f9576860f0c1c2b9846498bf0764799410f893a126c087902c9293482ca5385d71291313e940970912de3e6c18a45d99d0e) (q (ReplayFast.packedGroup 6 0x9c0f582bd014a5e4c8e2873f09d64faa39fc6510c9647644e68deb0cde1c7e81a8c1c8db7009c38e871f0db64764b71867713991b6e013821c89bb022c01182bd03d615043258651126e255422f89cd1c961b6c06a808b0046255422f89b9275e023404c80a5020e0494122967f2a22022c52683d3065e1cfc76e8351019a2bd426e8cba949b3f3460e46db8116008c4aa845f149a1b6c3794e4b88be513a49bc5e10d2232bc49b4a41860a0ea406e875a8a8302940f5808b00460aec2a0935508c915060528d3f289e4fdc0f5808b00460aec04682bd0a8211943308107011627fc7258cbb1eb229044ce89268a83029460e81eb9baa07aa277c7a30ead07ae277983d020207ac0458023237a0aec04682bd0132029469f85410056247c080953f0116513c4af44ef9baa3acc05297d727ee030c69f944f1cca4c0c2774eb38116008c04c84ed01e107ae045802305763acc0f5981a9d673acc05288651baa34fa759c0a51baa197c2a08eb1004234fc12991d105c53ac604c897d12aa0304c1e4e658cbe34fc15e8eb1237a4fdc045928909da1e4494c91d91cca550cb854eb184a660f48e896192069399698195aa9c9b02949694645804601522ddc59309b619142dd87932bf509be04891e2806f00dc13748d391a62412724ce5715fe12dc7264d379a722b3c2658d3698cb004c00d80ac9363089c732499597ba41320f1c23101b2078a453cc650d0e26c21b0c99506c1020e04188a729211e9e3d38e4898731314161474d984e1d34161467985c60b7c33c9114983b307461c8d2e9c97041c9aa8c6e9c931eac6b64e1584a64b4a6f1c605081911e623c90be9a1f1a4433789d2998b022c5da84bf176532b662a84c518a531d6b78840c98df03049924c69876e38ca620ce1b076e311261dce15076e310261ccd39097e34da534d44727c229a2618cc751c960ef461c4c1d983a32b2611ce1d188e39c449c8e7e86a70d4c87e4c1d897212ec6b34b7d9d2e35047128e931b12521c6fe4ac1a77656224d8c6851c91266e289926e92ff5b7499f829e929f496c5bb47cb8f963cea472ced51d5a1a0c75447d3ac9e34a23bccc6918dd1d3ebd485a50d251d3625986439336190c61183ab1861190e1d883b71bc5174e52c82c3097e309a2dec74d0e9e4252248d08d0e96423a246d0831e8e1244843424b9a1e34b20d5c02f11c900d61f380590fa500b601680351dc503862fa85ed2125028eaa8864281431e443ca8778812f0b54a1f8ac081170284082824b2d8a025c04583030eb6028c2de8c3a8147174c050d6c501c20694051848d0142331404b824b169e25fc4be894e81c31234b6286d50146028432f9805198a03849f9824b035a06240c791c5035626c47e18c1c969f0624c2048ff9d62129c760448d84965b14045848d020a025c181875b1876028c47f81a5129f3c7c09248ff891a174e12596c50116041404b83030eb630ec050929d020a3b64092984705ae539a246d6c50146025c070824b091a056447f8b7d0ba625f44bf85bd8b7a458247fcfe3091a5b1404b80a101463acc8b081590496253c2de897e891b5b1405180e126523f8cb6280a104964a749f781ad031e062411480a3012e022c0708ec311fe4a749f781ad031e062475c837328b62d3c8fd9443054e12340ee437386e60d42761c8b901e61c9c2e7946b21023ae665e8e6b06fa36ca47fcdd52ae6049424588fe969f4a745a74eb3849608a40d68159129e25f2757c6b11edd3a8e3d987789aaf3f346ab83629cdf172c8d74ccb8d5a3d6472745eb8bd64de204dc09b199534562788350998b176c2e9865a98f73e7c1644c5b9b7e3a541bc8e2487330e647f34bff84c601b40154b558b12305a59bd63b2abe263a534c3051989266e6918bff075a3452417c3b707562cda0d5c24b1cdd0386125899b03560634b6c963f0116025c05080a30236038432f882f04c200ac534971516aa0dbc63d8ea081c306340708c3a905f266cb1f811b0356063412596d9012e022c1258c3b04c602841ab824b033a148c153882f12fd149662d8c6c84fb311c62284bf187906ae4cd81ab04fa022c182824b0a4a056c0d296d88a4b09f40d580a10146149432f92571f863aba480c95d035914964cd81ab0236028c0508097011609f4182824b0a4a0304534895d120114960b68525035602847f1920d04fa5efc0518eaf2e4e3a8c1538ef692032404a854c11a1fe304486985f521a130462f685ef21a906ae13e83051336092cb40926103565b646084e8d9052414a35acf1527f21ba2246c48d18fd09f60b68e8d27561a4c12598611d1a266c0d7954d0f221bf48de80a3014226c40458525035a3f8c0c4848b0d6a05ac90688ff04c2272c981827c91ff044c15388fe9d1b149474681af1d5f266c05180a10116149412581ad0312063c2458c1d0bb6174c32d970b129d307605180a1011625fc4e580c1241a4c0cb858c1d2555122ea0a92dd0bb6272a239c48b08e53a9e69f88649d4723f43494ea186d60dbc317926c9337092c9be439b93364becb12839a9d1b14fc3494e878a1e29aa646cfe908c923a63c9878d24751496b6280a32ee61494b6280a301424fdc3938c8d0236025c045824b1d0e05b494e81ad12ba030447482a72aa6330c67884bb199d3a1e3938263054e4b3a737d67f0359) (ReplayFast.packedGroup 6 0x5dc42ec4565afb6151c0d798190116003412181ad013e0624ab9929d0a7215941fc8c8e8acb1c9c1a29255054d151e0d7808b1f660034c0c84450a8a1762236c04d2b1d10860458a3a862704349cc40cf80960d5204bc49b06261272039c7d9019e01cc05280970686252a04bc0cf012e0f44703806d05aa101cab287fd252601cc8e6881f014a14ac29d8450812f01cc04b41378c16114a067c073014a252cb1b807300da029499587d70c1a5a1c1639681042a0c14045943f05aa249468791ed067a02e45e5407380e61ed43d8878d0f1e01b421582d5231e31dc15087d9019e1104298852713b21594210853d026e0ae467f413781160dc41f98926819f01b4039878f0f1a1ed43b687b30c02527463b87d9014a10ac22584072a62463ca27943f060a612499596810aca151c49280cf057e0a7c1b791bb0a5604dc87285d32099033e300949d231e0ae42364073814a048c9d58c770caa01cc0679289011622de69a84bf11c101ce03680730c02527416a944f0bc2343c8c79851116e1c3ca1f93ad085210ac23648b780da0f445ef40cf8c02594c0398c7730360294036944f0bc22f7c336918f2512022c15f93ab068609d41e395650aca02e45b38bc317822e744a78b9080e70b5430082630c4e17a433789d3116e26043cc806d0ef64a241e683d1078e033c03987070c87022c6eb40738c02189c13185e9014a01cc2f5c65500a901ce917866f04c61804045894706a261240ba897f284600649d6896300e63d0c49340cf8c4e180419c86c9153d01b603687610ed628cc90887750b4a029402a944f0c02594c05282b9024661249d6829f0d920d32036c06d012f0294229406d85aa16942cf87750ed60f744b68a33060a182c20387fd293a274c04b806d1356190c63985ea812f28cc3b5860b0d226144b29949d0ffa144c290840712da1dd43b09211060a169406780970d920d3a067c70f12c6033ca8096b89467371c3ba859f014a022c9868c7707c6540c1639653231e28cc6ebcbcb1c660e142f54dc798ee167c6e380a505aa0b1c48887750ed60f7418280a5011618048c789d31bae0cf4b40836b01fb2f2c7198d35070a03f26ebc0a5057d371e3ba8c770b3259a4220852d0c02594c1a791bb0a76617a321cc270c8612a452c45eb8bd6152263bc0a500a90f7612883dc94a331dcb2344f3ae2a5fec49a8a50839f073c27949ab926a47da457c29d0bae5d1238ac9ab06a1169e34187a50d3a0ecc39888af0e2a169a457c7310f4a4fb445788d10d661c643a94db1a9123ad26d3c19b2bdd150637385411519325e55c8a8c96072c0c72784ab1cb9266e3ba834c8d8f266c28986c698c308243138688980f184ca0648758a1621d21f6c2b907d930160ec89189807018c22180aa97fb009c22293b297f310ecc1740af8e0e5392056c0ad011602ba5ccd16906352e2602b8888966b4cd49994af9811619121d3cda7151e1b241d34af593ee127a55cc3050f62192c3288ab894ef1e3c53b4541860a1502536c305137a29b2400c7690ebe5b8c4004119847a0462575cdfd07563892555ce931c9e2a0e2648b1094d72bcc2648e2c949b0b0401142098542008c78b40cba35a032c10449af843604540f3497195f235021cec14d069a0cb41ce8970913f0d8c44f496f808606b23bcc779298125a6356883292970b2402a46d7807a17ec36b489f841e076c48c46e3af5a1022224c9af113d0cce13186e2818b5c9c02a404f8c1a013cb2980c4809f18340278337078e2a0c64b404f8666013c30691bf12962e641a793e10dbe25d4224494b866609d40228aeb009e18344a5896910ee0cfc197896f27c20e7490a88c092d325a419792cc92d32e641a7876f27c1252e48b91e52ca22d1a199c60d293a0cca3ebc60d237e4894025869312d2605c33880c10e760f1c3eb894b01d91f5e145828d0fae17a24b4c04b0c1a25a4a389653183526ee45c8054936b1a048434919980a246459a808b13751c8e7b58722923326d448c4a4180463c0a4daca41136a2aaa520cdd50e56301c1c28bf8936b26d460240f98e0e03e244fc41b23b64c4c25044d18df21cbc268937b10fe227a4ddcaab136b130c5fe49af88361e4463049379222015248ccc0317fa12fc60248998cde5fe2434c08b011a008a3ecc08b1132008c091473f8116008c093471d9712114a36dc97d024d157604580228a8b08742504541937a29aa275c86925e1009e0458023014a02642a08651081a009a26ec08b2f5512b6694808b2fb234220f5c08b2c2e55f41bb81eb095a36c20f5c08b2c2e0ddc6eb8dc71b6d02260528464804f009c05281eb08c9009e04580230a82194404c810709ba0474044871d09d60084013813d21ee471436e924889d7150426e808b004613ac4aa821d2ee113ae2a080890116008c32893af03d60af431a86e7011624642f082650d2219844da89cf13761f6452040898116008c2a093af014a192c26e84eb0e7e0264046811d0db600ac2f086510de661ecbc991d9238a614c39287b1011225142ae919081130c142f285e104ca151411283a7126e08148988088926f0f4c182473f84ce255436dc6f32ee113ae0458023020e023426e811d004204f42a080990ca2009c275979327d64712275c797135e46a226ec08b0046150426e86db0de6022c011854109ba)))) (q (q (ReplayFast.packedGroup 6 0x50c510812b0236041c8408f151726360416f8df1059a407480f90291f020ec42fb815487df2ab4130804b12fa050c080810314420cfc08d8107020a08a4111822708560fbc2e191b10c0e195448f8a17066e0b7c1ec8b7b21022eac41797a916fa46b49818c5a96fb16742cb845716f920be94b846b186620bc6144bab955a012c19f810102062884130897d02860fbc08d85c30c0e08a41118a17066e2dec1ec810505be10ac0838b938a5e5d4c2cd85a5235a4c0c689846a96f7040408d8107011602e4937957b27522f2a2e1c2c722550fbe556811b07de0b1c78643ef955a0984025897d028604040818a21067e046c08381050452088c04583ef088202e487b936125b2285c19b8b7914ee0b7c5c985c326092ab608d8055057e1984114830f155a0dbc3c797e504460f8408392890c852ab6082866102020b7c193830e952311043f245fda34a4ab2042c5fd010917c6378807286030c045568a90887b024404e802a8147015c01985f10c3a10f40514b7583420d641c58b7a96b304b40a7454f8342153a59dc9f709392bee0458b5890eb10ec92c48538d6e21d46f3885324b220b41bf94d8815302940544af5a1261adc82144378c1a4632041c43700b2020a234d1f513fe5ecc234488b8876222a575c10704a61cfa54bc4950cca105a53fc0a5015929ce0178a5694272d945ba8bab17722cec5098b8e861b1a7418649aba3060d524bdc97b008a01524bdc9bb0116093c07991b730ba37124a2c5d71b420a72042c03b12f64ff40428808925716942ce8d98924b0c144d541378c0204da036c76f00d9107e4788cc0803b007420f48ff8caa29fa154c22105511b263d986c88cff160433f48ed808e300a469c1c92231090612085b11b36022c66846498c920d5235cc27514e505060a086b88663099c19848b1808232122e8c0490ba105f6122817c8c8f1e84323486380d6251220fc00f083d05de1828176855308a4154478b925634f2394c86322b91c7626184ab1cc11bee12985932b991b2639c8afa8d671edc39492fd1e6d19fe11d80288cdb1e7437d878a8a4b57bc171446181de40d2063c467018e118222bc8ff097e115a253c525097e129c62e44258ca623b2180c22f046208cc54b42fd8d264eac17e8301004e1c9ca4e943f04ca1094336821f044e265c39f44258c1a0294b5e8027011619c417091f52986451400c9571084a57b44b4466da93a183416a943f0d260c0401382fd0116008c5268099011a57ac1e3839d053d0c06338944f293a18344a542fd8c12527206ec6010cda195406e87710e3a0bf418085e185423772180d3f708825e8470642fd8eea1dc41d486012ca6527431a867f04d20ae490f8343062e3e547498d411b123a5434e87a505fa1acc16688b11bfa20741e481b10601037638e866d0caa513c2f086012ca652748c782a10c6a19fcbb580510d92450462788d30572013c49280dc91a75dac1a5924514b24a940b7815d15ea1762364c66d0caa1c7402887670ede5dac3009653293a50fc16a86350cfe0cfc1a0889f01de1b2c1e4933b0d92037433686550e3a01443b78601293a513c8c78925067e234c15f8447088a13e480549258ede0a848a08c4f124a29644c88ddd0ede0d24506836b124d24969229047209e0d242838f8a81bb38947498d411b122c44575823d01b91c7633693ab1766487c15c808b0caa513c2f082d50c02343c0528927133a5a049958123124a1c725d9c0a50cda0a8409193331bb919b6300944f2596594c33687b11dbe1804b29949d1cbe513c33686012ca65274965918f0f321c1402a91c523252cd665c83831cb115be72d856f1ca52c7e16a918f13024762555c8e1098a34d2521c305148626ac60f4a07940e10e47334957963e255c75d84c51d6d2a7e5d98a9909962ed250fce1b099638724bfc43f1e0525de4bb87ad0f463aaa4bbce2d0f3e38c24aec3551213435c9b24749a6aa18c49cc43ed8c0e0fb2270c4e1138d1b369d4977f263649ba227c0c3001a01045c3844f12ba296a327c64f0b221614622464f989639ea2dec0ef1e7d14f630096e70cae2f94a23444f954a507402e805f14b50fce32780d9075a2b2a0b3c1672fb50eae397856f213d07b68b186c91339066eb038ecd06d904c607781ed067a0d0c09884d7151208041a483f32eba05cc90f91f31ffa12447028e3d1aba0eac50f413183da07d40b2813104ee05740b98201067a0d0c1a4800d009226dc115897f0b7a25dc01582b9056e0a2460d890903361c9c3cb87950d9a487c29e8ffd0dd2554c2278e6a826304c402a43f38fae0d0c10083490092563c3a48727166a05cc0288ffd07e62aaa3a4c34303da0cf454480492b1e48943068b3504020d24a7882b90d260854b3b80510cae55841f98625232516f60ae81f503da01244db897f12ee304a248c7490b7a124252ac61915bd287e80e904720aa413c2828a1e832b06541b54a3b8b9609dc14d4a339ba20ddc71e49d98a22404a4bfd1072d525f844e84963885644f235ac42b0d69253e7ed8f4905f242324a3c29114a9207e045893311ce1a0caee478181161e023dac1050e7d108612193c4840f06bc2108fac8193539c06482068ba7090c045800d18d64ef468191e48acb0d840ee8e848a8f022c0068243035a06bc04f895d0a8e55ccc0c85651f5a) (ReplayFast.packedGroup 6 0x370212fd5530e4e0a848ba802327ba448c7d68c29064e103c7f88f930556317c5a2425d854245d401181ab04b64f74891804501e61734901808b052a04c40d281a702ca1c9caa9852518523fec649917684b70d0c98b41b1854245d4011808b221106ae15088b922e906a612189c0812f4e644ff809682c30ae486741558c0a1894220865a828b009c09141439a6e572c56d412f86ee08e46da8db3025e213444995091b6e4a946de857521821a1c6d7412f86ee08e40ce83d527022ca46db92a51265040e04881a8820315f439781b90466213442387f3108622f443881e7256e1544277812f0d061f6a065cbf30177035c64540838eea5daa03ac1b112e22462033c04b000a041c033861300ea49bc9d488a480eb012cb564067809604042e18229066e019c8d882b906d60014081811b020e022c03a88411b3d01d60458f151b3e0f8c4734067823621e40338261009625f408d8107020a044c03a4067866e0984025897d000a040c08d8107020a040411482230116247c75082911c8e25e47be878f08521ba41f0844d2ac5016e6ea85ae80b30984025897d02ba5ab201ac45720f900160898105020e046c5568261009625f402d806700ea0014c15924c800b044c082810702362ab4130804b12fa016c0338075020208a411183291d425154150822902260414083811b155a0984025897d00b6019c03a813906525f941ab8345044e001401a8f050c363bfa01ac113006a424c7cb9069208600bca6c843500b259c201ac08b0c3641ac8368f8f0d62068438c8be0800b04e401a86630106097c2e2903f2086001477c40838176020c7838eff1e123be4070946507ce226a05dd09121262bd47cb906920860384a6c83e70ffd020e04180e10bde4252041c43f000a41ac7c786b103423efa002c005212a3e640d0871903550016358864114ae228c017882d1f7a00147c4403590ca04ac01a4075868a04e409582290446089c14b830f2eaa508c15085d50c2e0d0c19b8035828a00d47838f051dfe3c2477c8ef501c2199c1f3946504be226a01ac0350dd2304403a80cb01063e347cc80bb1f1d032e84a906d20c602ee02c8888810700bc05d90570e32020a05dc50b0a9d01d68498f972086214c82f4035a332325403a90731f2e41a481380bb005e10d412e803480eb01d4358911106ba42547cc906b0a12368a03ac075212a3e6483585ef14e501d621f80e10c823efc45181a10f823e44a2f8f8e80cf2ab402d813904c2012c4be81030236041c08281010446022c08980cb07b2019c8298efb203a41448898075087e569ca119049089a13344ef904a82730ae48d84075a0a2444c15a804b04c228ec194897922c60da4386842913be4124217904680cf088c556805b07b20414130804b12fa032c081811b020e04041148a3b11a603cc15c80670522456c4c98f7d0d721e3c21489df0dd211345218dfb232a46b2033c05b155a012c082810304460f64130897d019628ec07982b911a6046c113942302720d240338a8d17ba60044b1844d1bf5019e5568139069201d40828261009625f402d80cb04460f64469811b0116019c78390291f3241140d0838b144e2e5a09cc075155a012c130897d01160d3c0ae81612d6901d602d8aad00960414081822307b209844be80cb147603cc15c811b02020cfc5108143065204e403382f101c21c4c77a902b204201d47c041399e0e424484a907f148e3e62065c22715120ca4187405b955a012c02d980f02360b1c111834507b209844be891f02aa089c1148349028a04140809833073e022c065886304b604e466380b90a21096e8028efb1f1640ec82481a106b210d45bf40cb84462ab4025805b068a0f64130897d123e603c1508105044e05540809833069204ac08d81070116044c21583e311c204e482990051df6032c3428057209646e44ef90468273088c556804b00b60d141ec826112fa247c082822702aa0404c19839f0692046c04580671e0e41148078f9916ea40a2065c3e9200a3bec7c5901d04b6015c017807f01761f0a033c08b11c21a14493405b82aa2ab4025811b020e088c033842b2aea03cc15082c702722a44065849500b641ba24ad06d20ee404430f90a280b7016c2fa849480b7016c24ad06b208a403c24a861f86b21ca202dc6650fca3bfc77c8ef3092a187c12f805a8fcb405480490650c3e096c54b86b72081032e0258261020e088c4ef950f24e20d0c102891d019504e608d806702aa2ab4130804b12fa247caba80f3058e0f8c32681390895170e3cd80f087df0fbc4f18b8306f22e7a1f7c9f317a904e65568261009625f4081811b020e022c2148139306e02e49b08b83173e0de45ea4139955a0984025897d020a04041148223044e0d0c0ae813930664a5c4e14067955a046c033827700a9019e556806704c2012c4be891f02aa046c0838105011603cc16383ef0cae4ebc2e187e51e2a20bc1a78ab902ba2f74509881f20a520be08d8657155a041c1118343011602e49e296168fcb5dcc55645c3955a012c1308105044e135c7c18edc87df2ab4bb981050baa219408d8aad00ce041c8cc8f151311019e08d81070446019a0aacaad0236041c11183ef02aa019e3f28067058e39ba0aacaad07de5dcc08281010452088c0818aad00960cfc50b82df066e0f641f7826112fa)) (q (ReplayFast.packedGroup 6 0x22c94e81af2fb648c4a7889bb01e60f820b1c243128659ec18a849302c6090c0d6822508c631ac8de8311092a52940c685970b425c5c1ca92a501165c2c5819081068a108455994751a025c646f94463862a124cb3d84630486058c0d681890116003401591bd06221254a52844f01820c541028395254a4afc3c686932a624c0cb8585f31d19118e8de8315062259ec24a94a50b2e0e54008809d0082118cc0c970b1ec62cd47084495848659ec18a849302c606b40c685970b420c44b8b8395254a022c8de9819257e32ec3c8844f09425054a238ded210232bc62d4493811600340078019031607e450a4163811600340b181a505290f8e045800d013a024414a4395acf64ea49944315848616e2188c16511dd0b5e2679746850f063c121829512de4682064c1652fb5005e00b80c9171a005c0648cdb050e32f425d8cc8850f005c06485511921032600b8c77019104fe0918693025f0014093411f805613a44eb40c98192047c7608e6909723a4a08fc08b09fe03241c08bd1098a2eb2064c017011603246c98d81004638542578d8e8193094c3da401789fe1d6c2a780c907aa022c00b85c30c820fbc1dc86e7226d005e00b812f023e094c16b412f8b860f5404583ef0dba1bac373849507c5005e08283d501160294013808d013250042e1864107de005c36e87b7303e1bac373825307c651ac0868a511b4e2d1c4ba84cd051a0adc279867b05b20d2c5a983d30d5a04bc5d64017814a0b5ca00810507aa022c8e8813f07de0a1c36e86eb0dce03941f18b47002e186c266867b26050b5e045824522a20a1e1ea857507de4e0437386168193153c27f83d5011603240a285c3062103263ad84ff0a9e124c06482870c3e0c54144828d26560a8416b8665250245149a7865d05fa543c1ca9053208e3bec240843b14ba4912332c3d503d51976995808b269e15d49c08e090c2f213430b97f285af022c143831505120b5a18ac105062a29941b444938eb613fc2a7861f092619269aa808889270474082808b050e0264b23861f056e124ca8086ab0111124e2498954827f0414144981b2ab21e5c09f461f850e0f548e18099004e0414c1e808b1c0e6094758954726760fba30dc08b177a0ddc2e18dbe85af0f5448883ee850f04140458245050e0b5c05294032a46039cb008289051605f487289bf1af65c541a8921f0272252216bc287020a0b5c18a96012d5253e417e91f52a46009c9948cca85af0b5c122810501160a24145953b23a20adc0fd81ff02fa1c52249d71506a10c4639383ee85af0a1c12281050116170c16b828b0c920394a9190bb056e0d340a686c514c63f3432042d7848a3ce2143c105038a0a1c14583c502121972143c3c5020a0c5416b981b0d4a1aa43ca81c5048a0e8cb8a895509260c42064c3d50752187cc0d861b0d521a9414380c9038a124c1b440c987aa0a1c1228105062a0bf4c0d86a507525804b5491f50192548c85d80a53012391230fc3a9020a0a24145861f048a192407291d08c93091486e86488cbb091486e89e9069e5c54015461f8116187c1db86419a0a0ddc5b5461f81162cfc1bb8c168c370414c0d831505fa02821b4c10530360da418a413f811a026409f461787aa185c1bb8b551465185e64d8bd68aeb372c5e8454f8a9e15d46ea8d908aeb364c25f8d888a9f36540458b79070a13fe27f854f1baa15d22f7c6830b8b1a4c843457589fe153c9d78e370aea38e227fc4ff02d6364c1288cf70f3646f49d583d9181a36446cb83bf0d06221c6b944ff8e26022c5cf8d7909fe170c1bf8da48b8704141449143037a606c18a8b47004e181c18844ff811613fa2bac4bf1c49154605291c28a9f38ec0b58d948a5b4844b6985e912ea19f2288cd9f0eb22a52217c28d085d13d648c823304622b32277d36f09b658c224ac49505920cfc060834514ca19e4a9d8ed6899b0994171828d01a9125602a8265092a349432580d4892b1fe4bd2860328ea015424a84cd0182539cb288d31043e089c0e48c0f170a26647d596a2899b0154bd286bb0d7a51d4060834529ce0b8c1888d31077e1e643de964501dd1256060808b01de090c13280ed0082219a22bc31f0d9e051c1a744359a72035c623442fadd22d1a214c1db1ff624621f4cbdd07d1092e4ca891904964132027c2b7009d103e0b28fac87d32464125cd1d04950f9e78092c92555016ea70805a87c725d495343e18e4e554c6788ccf09862b121cfc5cd0c0e18045778fcc871717fc2ae43698d5648f4188802705810ca61188233173a022c579430f8dbe1bbc2f442ab8caa607214ac2431455097e26484af161d0976127929c84b71c149b741b18bea1f9a0d5cdeb0e9227fa079c2a701e64d5412e81b101e60a848ba8023035655cc5cc41ab83560a8485391750542008c4bd9175008a0a8401180f304b62d3c609425b84b6448c8ba80450542008c0798093052a097c045800d1202556416b89c12d990a56045800d034a069c0ac90d72bde304a12fc2a122ea008c9ee90a704b5097607982a122ea008c9468791173103ce15090a7054245d412e833d004606ac12d93dd2246011407985cf0e4e554c12f8c2904862d3c32e425f854206ac8ba8045240603cc12d825d067a097c6a293610e4e008c9ee85cf01160cb419392e706be14c429684f5031e) (q (ReplayFast.packedGroup 6 0x103a1f2c3e51232139c29643e5985e315c24a8b3d18aa13fc2d884cb195a09f455883e507022faa2a7c45314fa3c5a1f2c0a50caa24441f284528a8f3dac8f544a389463152296d1b318b113fe62b8c5302ae2cf48de8c2f0702315c6298dd518a6315c5f58c551562132461e865502ae2cf48de8c2f25fa0ddc60a44f387060de45f593ff182913be3cf88b311ae5f4a273cc550d061d1c2e244a7879a475a217cc5501162ac48de842e892b315c62a81570929128e04584cb15611256045847f956210be2658c52881f30f462a808b09922ac21ffc21f1ec10f8ea78805487a33d8ca5a847a8793008c0ab865e873b0cec48240b3803202ca1cdc05d09450dc61028b8485cf2b741738ac886bf00d407743358062353a18dc73d0ac6139c4e342ed9eb256aa14dc24f12190a5653a94a884f34f0c962422d81824dc2109c4a71899081e1b382be83fb46448ec41c381160e72076d065210e4024842880d28c9033e908829a817f0c0c3ad897480fb4d3ca17403583fa03b406786e70386008c01a894b0eba1d9c1164035819e0f4407686e70386008c05f86f10dde07f401a8f03220a008c6dd856b00f9070e05f80cf0dbe0f440fe8035048605941a581c304260f2410386ca8427059412183d1260e283453088f9243a5b64ba2804112f201841b841c387a2059412180bf019e00d43b78a0d243a010451640bf819e1bc437383d103fa03b48e7829504860594635925f041e355c3b7820f18d6070c05f82430ba609e41ff839b0e42084a14ac0ed0c89084e6408d4b070634820fec0ed1376033a076c0cf006a473c076876f0ee207f41a4820f00960c6c37386f12b1e4ccc60c82130ede4ccc207880707dd084e378876f2f7654f4a4f41fd86be033c07687710ede07f41078363068203b406786090ee21d743b38035001a590c57082130f321b7c4ba42138ce218243cb86bb085e2a3a0fec0cf03fa03b401a92a50092563c5b68f8704521e5c63c41fd819e03b430487710ede00d49528a612ca6226463c41f3a43a283453083e281db0d7c0fe80ed07a24c1c06786e7066a07cc01a91cf254a084c19f8c25041a4cf4b5f9404842703b4983833503e6033c01a91cf254a590c106933d06de50145068349184907f607683d1019e00d495293a103f903b6067877301da0bb41af40ed8426033c37786e70ed20cd401a9471054a50443af877305424a94bb8899901da010414a94ed05925834981842b1bb90cd60678035001a0cd4109440fa8e21afa1ceca4d16910cd636f86ef131d07ce1e881f313210c6e1a2899083e705940f980cf0ee6090c05f8c3f081d07ce01a87bf063607cca7881ae83e700d43df82430792033c3b4875f0636541c30181f328e200341ce86c10d960cd42f4953705b2010463d439d819e1dcc1a5431b86360104596431b806a1efc12183c9019e07cca0882a50ebe1da4006953701da28b406180bd031e0c6c30886df0a5a0b1c0538cbb1e263f8c24a9192863700d4a9b80cf0ee64a9461282c9014e050a101c20308fe4232101c481218d033e18d839d0402080c1af82ed06360d7c1ce82010406033c8268f4723be0bbc19e8ae120450e7618d85a5073a487c1e8834f12561d1c0ea908920f2416c36b8f92892b4c0cac78cae873b0f441aa431baeba00d495283d1160e085400680511de226f490a4213806a4a942ec40cf892a033c1e8975d04260c6c13b87d7223613ba18dc0cf092a0f441098215267a5d744c88035001a0d541a689b702ba05bc925831b06324854146828b073a43742e780512a6659f224ac495006a4a948a285d889df527418c44958b3a53b494089508287050c69b84c70992359a207c3e317cd017e02f9364879344fc0c680411b81033e06783d1081e19121afc035254a10520fecfcd0829033e1e880cf03f90a56612841483fb07f40b2864483fb0a541e88035239e0d3c1aa92252eba2094a588ed703fa24ac90f83c9092a30043d8908106bd12561e88355244a5d7401a82291b810a561e88035001a0a5411382230452125427780bd07a2080486e821500ca22a2277cdc1041512561e880ce852b0f4414a80cf8092033a14ac035001a1254322818d05291336bb88464892b00d4152449380aa07c632a894a806b09149528473006a041c39f8127280628d40f84479947212fc51441f1892607c4102808d020e0394073824512aa25ac09e8cbb229e11e2249c08d020e03940738245060a17fc3e4896b2f5232ec2ce8479a3221f342ea9414806b4a94122847301ce02244528127265600141e8830512fa0574c37874f0ede494c01a834f12564202239c123024a041c04442e786fe2a4a14ec29d05cd118e0fd83d28843367408843e1801a24221cac6032ca650fc474915528cd0c562dd878f0f1a13ba188c7b714450a9e8e482b70ab900e601c85f7291509e6b7e97ff060a5e94301827910010a762398479219506b60b2929c83131a4c7c394e482c705940b18243035a0624be58314831306b40b1854704864a7418892a50d2610ac0c58189031e4ea40d797db1bda516c04f829d2fd615946a182a686e70d8484343158486022c9078093013e28b40d441ad82c6151c121929d06224ea40d781ad11de5f6c5a7835506a2024c04f8229078a0cd445785cf0ab2554c153926f06e63372188c1630486) (ReplayFast.packedGroup 6 0x3bc20684072c6e2c1a206d4bd1622487c1b187750ee218aa203c4470d26182ca4e84072c6e176430d939304d21032223c60b0d26248405281230be24412206c60b081a49bc56890231fb25a4454d861701de3d1c177904d06860d1405c8911088e554c58d467d8aba03ba170c6712a3a0b82199c33329c919ae1c2871b17921b445de462587ae4ab438445ff92b6435a02fc1a500bd056e4fb802b13d6127a069c0a5001a2ce4054815b01a512c6bc9808884bf392412f8e8909622c6226cc019001e1364ac6459d806a0f9229ec6f1243d145e33d8a6e8a23265c7a8447f8dce325a238c7a90f4a34a2235cd21159a130c6944431a75249ba1cdc063073510162158404883f0294a064405aee655821b3cf1f0bfd088630381ed8c4a195a056c7fb104e0c2a054c0a9015907ae022922100c20adc53f4185807e06120adc95b02b505063c7822106dd02be049809f1269014606c80db1231013e01a805100261dd43b5876f010603bc0278601146211fca4e8a23015e4714a7883632e16239a057c76b009e28c43b78a2305aa02bc28b86010e261dd423f8013006a03bcab085551e9e3d0476d8817080a3d12057c04f0ede18043ba847f0106014400988cd057a02e4ab095a71752130c54c404f802600d4077808300a202bc466977304ea07aca998b21009e0adc0558063028220cc288974a8283233498597730c1a1dd43b7834f00260144182876b1c1e310cbad8ce52ff619bc0e8814121021ab423586a5160d07ae05788cd2ee6004c01a80ef010601440f540af802600d4077808300a21dbca5a80af03d75764419851115ed02be9b280630e4e25a2028c0130eea1dbc0f581ed0c0218342d580af00a20d9a0f6c08303d600d400987750ed61dbc348866b0ce26144337847101de07b4028853d0baa11fc21894151ec61ab4ad54367aa660c14526828f12b907ae0f585510eea004c18287610ede00d420f859d28ce0b04164828f2d7a03bc33e836730be2ba44ae835520ea256c1b195531ec6352a33ec76f133516763b587610ede1bccbb2441f8ede107c05782b93009107e0f58013083e167c583441f83d6154430686572ee600d43ba887300260c143b5876f083e617c5e781ed0ce219bc077843130b2608c022809111b22d345a9833d0b52420403a8f3f2e961a92218c2c706ce3b348a0843114f5107e306866b083d07ae00987750ede014432a80ae816f113405b94228387309c61c8c1e833f4e4473e401383861dac01a8013251216a2009c1c30ec21dd43b5876f033e1c9c51186f32eca009c01a82fd0b2a4b9c00941c38eea4c34141876f033e1c9c3b587610de65d94182859f0cfa07aa0cfd31f033e19bc14185dd0b9a1dd418289d308c9067e3ba930d0ede1a44300860d263e3f1c0cf834d06ce070a141c0a50eea4c343b78937026e594c052813705d61dd4182985f033e1c2c6878642833f022c45b8926802750fc16a85a901160c140a6860d0d2219bc00982750b3a0a0a009c19f24060d3c00997fa8d4b167c95291d7187634ca343c24107e230d233ecb1f160d19e66d78db9097e36da333c08b198a2ea2332c95502365c522adc55b28cd197615d80228cb3354434946419d7e06e441b46219d8213047494573807e15ca01dc03d00763bb222cc81908b10c562c983148abf1ec4497455babea197a2abca6b1c21119e23385570ab6157c46f461f897a12ec598461b8ffa480424d435d86ba422a2fbd32b048a082c2a9c067024d03767a180dc85070a0c2a98b5285d70bac2fb87272f0a373c3494617806a1a4a2fbc5f70d25184661891768c1358dc34945f78f661dbc2db45d3814e478a175c2eb0b6e0bac9448693254a03bc8c7842b0b7614342cf893701ba111c7b145bb99061a4a2d5c6012fe902060b680808acb4fdc02a44ab8c0a44142559505009a16ac22396812ea6094c128856500aa195432145ab89561594a8293a9006a1a4c2238245024e0014452459dae0a1672255c605095644122cec4f1069d15d61f28483174e24e42d58b1c895715942ec93a901dd00962478025179a12ac55145658aca0034a828441009a11b4a388b3a8acb541422086052dfe5e4c93887950f9a15944ee950e8acb041ca8284412f261884302844727321bcc32c938303ae10ac0268f830aca098419b932b2d023b742314565adfe49c43e6932b2d1e138493a8e0c82a700bc1ac81a1025a054c2b287e28ad71f442b2c831105a51cc9b64563abde306a2acc6fd00450d7e1af86928aa3022c00685cb0baa251a296c3c71515045e3498e8c806f46f42ec4007822e17e401b917d1012001c8b944ff87d20734b2885e905ba4bda279cd5516d20e1469141ed933a0a440f644e786864132251d86516ba0e1465b44958faa327223fd773135510be0c095f8832b266430a4177851e06520b8c24526120c14872820f02e205da207c7470d262d9c34183e5081e2a6c0779164881f0f945ce840f25e22134449842f247e2f0a217cb670d060f941948b9d077a103c8608bc125e2211c45e85b50e8e1a4c129908d0b262ef436893c5178d103e2b485892f7a2f0a1f2c3e5081e30bc24a8c1518aa10bc59e838717d64d240bd8c0b184224642d38c592756129c23f442f881e10bc6174495881e30bc1f2837f085e2cf2207c3e5070a2cf42518c5309e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e40c184b9098a07d474e41838306394c0fac5710b39060e25f856d1ce105e60bc84bf0b0a12e473f41798b6215bc26291e882eb014456e80df156d05064728d4a81db33c40768ced0282330c26484af158a2bac66b4141999e03b46768cf1098612a45628cd7014a3852057c0af23c504de39c8599140503b667884bf199d01b60768bc300da04dc9da8141173a2f240c183e4826f03b49618245026d050607692c304a204de0768bc3178a1314a568e4d175103b603680ed0d262a6c01283e517922f145b380ef22cd03b6395802500da2f242078bc4804b00943cd8b9c804b03b45d48bc500da2f243cf83d516ce04dc54d877d096e21245dd88c7089260649d48bbf178e1be4012866a826f01b45b38693049203b45d4812f814a0406097812281db46f40368bc9178a2d9c34180ed177a1e7c5ce840f077260645e386d10c7213bc463871b0f0a1e248e9875281eb03bc7a640ed978a132454d872b173a03b49d483e481db2f142648a9b04a613dc0368bc925e20eec0808bc10b2616e2036cbc500da2ea407680f50992246c54d40f580da2ea45e284c5178503b65b380f5173a2ef409b8bc500da2ea498f84c9153501b6076931f16ce03d45ce8bc501da4a941f29515109a1fcc42488c710fe0edc194806d178e1eb454d80d7091e1124b1b8bbf177a1be4012871b028220dc0f482190a0614da0a0c50909f6078410c853681db2f145e1817900da2f1c01a83e517862d9c07a8b9d178a5454426889316962ef41db88f523162f042b494ad0e722d9c07a8b9d178a00d41f29515109221fc0368bc701da24fc0eb934b302a2ce4bc9845d177e104c50c8535099e14aa076cb6701ea2e743788bbd01da04de5e192350b3903b695283e516ce03d45ce8bc52a2a212446386e7178e1b3c3d680ed177e1be438d8025263e2a6a076c0f5254a0f943738bc7173a2d9c1bc8b81076e1ecc94497c901d904566bf892681eb0f3498691d7258501b601a86e7022a3754052893f00da0b5420381371a1d01b608a8dd500da2e4449f83c701e904560368b910e760f943d88bc515361b9c96182eb0d921ddc33a8bc10ad22e745b381b90f5a20da036c115006a1b9c1f28bc300da2ef42c18bc516ce0ec42658a9b2756462c5ce406d822a2f0c0a0810f00da14c49e981750f2e24dc48880d3080d01b65e2806d02f3132c54d41418abe2f04399893f022a03d41c48bc5079a2d9c5ce821716ee4d3c5e541158f6224fc17586e7022a167c2878776822b0bac37386c917820f946ea8a9b036e2f145de8577094e2e743d6883716cd03d63d88e8713b503b61f28a9b16ce03bc4f3402582262d9c26486b125862ea401283e501de035c1758f4c804b044c96186b1173a2d9cc0c92a5178e1a4c5e480250772521c5c883c520a500965e2863b16a2044c0128b771afe1c4c49340598966016407680f5160e17649b9955310d63ecc0d797db088614e49cc84a12cca03ca07ac0ed00b212ccbb080f5243e103402392f3265249bcaa98443014e172c7548b1b199e12dc0798e8b27324b1a07ac0ed131a5d840b183e5237a016425985210a3e164c5d295531d3e05e458d8e2f1d5a03d408a893881db016408784b303ea008c47682a102820adc19091bd124e0d5c076432183ea008c0a082b705420164476810f09664b0c9b9837f01d9050602c81f511da011c00684b3149a01840a0832106ba554c7548b1b096e3a2c458946d0d9a5e8c95f435da37a0344023860f28225fac21885b72f8a58dc94c8791093615d2190c061001a176411bd4711161050602c81f511da011c00684b3028217649b995530c1e21acbf897eb0a321b84924820f067626c20a0c05903ea29348de827b0046043c25989272bda0504aa98ea9178e38bc6c6869d06422c6c11b85fd23f10c864648d4a8283011c43597f1041e16e42db833b028107d62068059021e12cc90f81f50642554c9b98bc72c6e02e4756852106861242190c05310d65fc425a41f5a43e184c0298059096604c405c8bc72586554c8de84312c6e0d145ce83e517920eec8264059821e022c2a78123265610341309773243e184c22880592aa621aca08834501725ef42fb904d2f7e2f2c5e283e514ca296420e84e106ba47dc19040598a9e048c206977308a2184c90f82612656022c08784b31d522f1c05c927500b20154bde835d024e0b1c2a481f50c6213843bc454f89660294a06860f2aa6396475484c5095e3a94745928909da5c4c3c8929923b112d61a2820e881b12cc20684b505923c5c667440d835e0b2478b840c896712cc2a786550ac9153ea70854f2f163754c2a87b7303e4f14c0c872723d655ccc2e95d90dc616b400689b90d8e087cbf58567001e116cc18454f89665384c2e86e3220a110c2f881230a9e14e22f8c4b329c26174371844314fa0b22289cb43117d12ce2598de324fe003c2f8978b1baa4f14289851f04465a2437993f90942097a2f8c4b32a0a051458344b3a02e1c9a206c0b916a1083e0ed820f07c9043e087811309661a4c01a83e502261a4c01a80ef081912ce30584090c122c1a206c2eb13e210521fcc3f900a9101e5e28bbb09662f0a0aac0a52d79043e203860b214e1a4ca4e87fd088e00d456880ef157a0d8c3ba876d0b6e1764087861b02aa03ca203c60b0d26527401a844715a2) (ReplayFast.packedGroup 6 0x96c0cc8d6d1232352401a8d6f062a162c2c28d5b279a359a18ac143123200d46b789cf033235b45b7838119160ddc68482d71a320ebc39887a304720f5c42388bd0eaa1b3c383918b27a2359a16bc3c510ee0c9cb358291222e1d0c39141999232050c5b78385086102be69480af2315050e0a18d6702c62464045805195b603bc0288f4682ff093c4794137826e2dbc0458adb02fe359c0b189190332356c47e83151ade359416b8d2900a224e216bc17f055746f46b3419982fe359c09b8b6f03324d342b487bb01162b6c0b189190462093c8fd96b123ae35bc4778d19075225340a38731125235b43fa87f0833304dc5b7819902ae35b20cccd29033204dc5b78163123235bc978884d0fe6211441c8847117a0e441bc845c833304dc4c68b6e82ff04dc5b781438b62022c20a4137826e10c40cc817f183a050c32a82ab0ab217ac0a142ab8caa322c1c08d28828705fc0a1425bace634a20bfd1bd02fd068e2bc908282ff34a40bf8199870a35b20bfd819026f05fc694813706ee342209bc1371ade24640bf8d2925e221344218199055635b416b825b03450b5e09b8d6f123205fc69492f1108e22f44228839109a1fcc6ad960707210aae0bf84508347456416b8d6482ff46f409b8d6f1ace24640bf8d5b034635b42f1888d1072115c1ba916283471c1437687b90e4905fe48c81371ade1624117867f0296224444787eb0fde24a468c8919029608bc0bd83bf1a1205fc1bf81a306f635b44988c8b0f722b6c03c82ab1a7104de09b86e70f62288a22ed6071a11115e1bf8d08826f04dc6b38d6d094e11461c28d28826f35b448c81370b06052c5a5888f0fde0e14694837f1a1205ec9d58d1915b606dc0f18d48826f356c1bf8d0908a2223444283851a5205ec09b8d191aca06dc39985712e65114647a93391ac90e4648c8d6f0b1e34a43d187d3046634641e9873112520e4422b875486eb0c7c19383911a31050e20a80a508a2106c45240af9a52309c3e98143015e57ac684837706ea0de45b78c8b1ada029c3738936815f273c1128467015e2dba0a1cd290b62050c112845d16de119e1c283771ada61cc6844143abd612b40a1445d8b62022c0a144318f3634a2028c05101ae352220ed0f118e2144a15bcbe117c62dc20a0ced5028107865608d5d0d023502039c073006a026e349837280e715a40398bfb01364d3404581e1056e2fdc2bd8ce90df6128c07642b780e615a45fd809b269a022c0f085790b222fbc59986fb01da0e145f4409b813601cc5fd85690b225e2c2b480ed269a5d8425141e180e62e845f6859119bd026e55484c317e501ce22e841d086215a45fa858d19b24b9409b808b16ae08bc6758cb11912584495780df1092213443f87f300e606d40f081470de2075c04d80ed08ce14aa04dc7390f625d9424a407399d64abc424887f01162d5c39c914f08ce03b415b821100e6026a233c4cf09b64dec670445d883a2fc4218c7b30ad216da20ec587097e2fca14dd1e304e20a6a069c04301a5104eae092b885a7162416980d73005103e7918f4f0a163d02206c1631a4e38ac7208685006a1712203c45108c90fce07983a7aaa603b21aec09f035d0d66380856084df5d54137829e866b12cc74a42fb85f63012194c07f025a0d642b54321a0be3e3483190070a3640f2156c16301dd062e6a48ad1099234ba051c2ad0145040e0c58102863712f438e4191814a06420c1c5cb03050ade372855e8167003c059403f807e0cd20b0c22f0651007630381608037006c00e42a98d860aa2142c263074d09f60ea83f28433013436640738ee201ca0fac3051b61066e193819a832f08c44d7419180c6122a0c1c5d70a8505e630f8bd881d30c9c1b540878e3240e2035c5b102f2060c045806b010e1ce4074866704fa161c9d5971106ee56ac46d867881d305e40438739032e16c42b480e914065c42074c4b90306022c2628bc5010e05e4074817186ee370a074c7390972022c2628bc5070a236c754408780d6021c26284b92df5021e03585b104fa1bd4890406b8306021c0cb85b108ca041c0bc8569038e091415b845d00d65e4c3ca85a3043221a409340878b62293c23c406b82f216c423285690306041c15b845d038e57dc122819700d603a439c91330b46021c2ed821881d316c4232856902f2060c08382b7032e09140e3806b02e211740c88a4f01d20c6c10c8f272276109c1428c750b46138c48994470a5e30741a28a06832315a42d8846502f2060c08382b7032e16cc0fa86f503210ade24f87952579064672b8245038e01ac20984652bee117422d8497063608647668e510b460644396867908ce1a7c37f8d7d110222820faca3f0b0a28a20cbc18302f216c4232856903ea071c1228035032e5e4c8ec845d056e0c845278a3f145e162c5144321848a01ac2b4986d020e0c6c213946b050a511c27c90871fc639b210cd0e504310c6eafb8107032605f410c42b78bae173c2f2831b1e61065e2d8856902f2060c0fa8035038e0914c3684652bee041c3ca86a722624af4043813d08ba065c2f294cd0406086487288691e2a396c2c08e4e843309144b9979a832f09142328107027a57dc043946b032e09142328107183a1a4c04b873f133219820fac5b103ea161c25c827c83eb0f944f7858325e9060e2d88b0682f3)) (q (ReplayFast.packedGroup 6 0x41c12981251c2a0104beb895501e20f1446940a99d2202a43958b10807b00f405e8cc900da032c8de80dc819701b466480cb01bb0e0471240cb807a4ebc81b40bd82ae022c81b40a989923a4a01ece95199202f401e928d199202a474a403d9d2a332405e87bb007902f681b808b01530e1c036403d888e389200ac08b0559002ea9082c880133f8c3939553033e2c2a001c03d0fd22d64820800301d60152001c15101d600f43f4814f02560024005800309ee037440587df028e0fd419f81d10d7e00546e4947b017a01042ae80a905ee0ba487a9033302e563c95940bd9eda0bd4054c33b2161005619f8515002a02a41fa947b1e5a11dc97c40a98676477a00ad45b04ce010400a8061015200ac0c780bd14b619f200ad45b0196145435f854b067e1b0413382011fda3f147f9861d045a0774bba899d002908b629987050a7650dc7f584fd1fea106423a8458819715740208267019508062ae804128b6099c2f380f301972ff49ae839d03ba032c11682a914b507762ae8041261e137a0e8c151067e1fa4001850101ba202c0a38fef03a21b0427b83f521d60774a1b8d8b299e43b20e8d47b05ee0cec85541518fd2000c0a3926681d700f43f48b590006202c15085e71fb20fd40a3815126c103762838002813f0e540fe835f072a1934286809f0caa51140fe800d0856510c187866f01b9027e1ca81fd001a143432686030d261dc418786f10ce2441490f97a1113d02560138095039e027c07582bd0caa194c07792a5275253fc100837081d7008c04a809f01d602ec9fb802702c62e1c98181d081d70104013862700c20aec0548163049e566407541d1a37a07441f383911e0107468de81572259027e0e781d10046027c04a824f0126009c0068237169e00aa11bc095039e0744011928d0f221e3c0ab824f013e46f405d93f7046e008401186270daa56642b14237995e0f9a0e8c1cf085602ec9fb82a1057a32bc6ee41cf812a009c0e780ef054a058c55241cf839e53c405d93f7004e0744a998caf046e1aac12f4237adae096a0e8c095039e1e4494641cfa9e202ec9fb8027039e54cca9781d106ea08da12dd0350315074601381cf29e202ec9fb81d1046f40d4657818a83a319749aa80272a6653c417182df04b634fc69293652b51073e04a94f10176009c9fb8163049e03bc0e881cf046e062c7f09035169e0dd4013800d0792127c085843c846f0c5c9aa837483a314a4b1e97c0839f009c04a816301de073c05dc09501760bac34987b3251a05fe02785b6817702541758fc2812b009c2ec8b07088a02ec04a817f039f4fdc65740bb801a0deca2740958176009c2ec8b07088a00340118095046d02ee01380bb160d05fe0138b0702fe02ee05380bb0a7105fe01394f527ee008c15082bd1bb9032e11382231f664cba05dc02705424fdc2ec8b07088a4e6461b82a107c6200a039c0730c8902ce2c780d72c1d01ce0398bf302c6119a039c457158601cc1b08cea80e7032c65280b319c6073c07686f900e6336c0ea91bd1682327c0c680bb19ce26a40a38ba4817707440e791bd01da32cc3d481d501962d046528457158608c40398cdb02fe33cc2c780bb0fb907460e780ed00e6336c3688cf302fe073c076807319b646f464f81d501962d041278ca50166338c37c8ce71352051c94e40cb8196122c67540cb819633cc0598ce3039e03b40398cdb049e46f465983bb193e43cc0c68e9b01d2339c3c9862f03a22792065c1d508ae2b0c1e391fb1966014406583b70b79073e0398cdb02ae33ac0e78b5b08f1073e652807319b6055c67584571586268c4cf81cf19e647ec23c41cf846223ec8d182d2816711740ab845d237a093c0c780731342327c477935d1b421c3cbf39159016605a448181ce88bb123c67991fb196601cc66d845d19d5123e67584571586267c11889a311f6223c3f782d3194a122e26a807319b611e622e8cb280e701cc233c4570a710d862608ccc80e701cc1b08bf3254a026a1b0d637237a32cc22b8ac304621a4c1b0908d0b3e164c6668cf319ce0eec209893908fa4e9a22ed2351915115e57d819d0c8901ce0398ccc8827104c978445198123c12223ccc907063a52218cb212a660034055899313ee018cbce439bab4a0fbc0458ae50986316a1c8c78f251900960b1802486f717342ee866f11d50dd6543825e862b163c3ee42ab8556131c2648bda85572a8c2628aa08507516c68a425b93fe5b5c1cd41cf845604f40e742158e4e03b20fec1fd014a111c2294213914a31a410941fd814a17ac349828308464eac0eb918f23b2190a0f1c62328cd066673e83851c3905ae10a801314ed050e0fe812280a306640ea813700a102be6a48199015e16340a18b6f029608bc6b683851a5205ac6b388d5111e0dfc3f78d0902f634640db892903c635bc9d58ada82d735b40a1964d16dd02be0a18b6f026e02bc6b683851a5246f420a40af9ab606640ea8d4902862dbc0b58d2906ee3424376870727a2359c2c380ae82d704dc56d8d4909820aaa09bc19903aa352412d8d670b0e02bc18a93af033207546a48587015e050c5b7822f026e35846b687a70df223541bf8387111a3424645816b275605ecbb38cfb1ade34646a986a127d90c5660e825b84b637546b6425b82862dbc1c2872b1a51066648c81991ada) (q (ReplayFast.packedGroup 6 0x37e4a438d3a83d3041c73e8681013a26942e18bb70472581c19381772ac632ec1dc89ff274e3cec7394197a90e37e208cc071176e56ac261819880e3022c03882a9161501c604e80af0f52058c0458071161a2abc57f83bb25e208cc2c88847117a2c2434087570b6a1e1c38c928e80e3058c08c80710ad25d8208cc3e50986311a038c16313f208f43d4816301160f5c42687f30fc2065c2aa81e90232051c03842a99cb2130c73e40af815e0aa498f881085534a943d9808b1b562c2c557859515fe1ea458281bf159d02be95287b31c6a0aa46d585690b2a02bc2618e5307ca06e441b8d2e815f38d46238e571ce206fc05742a9ab56130cb7c40eb822603aa04ec8330116281404e8ab30986344212dc833011628140b1825b12cd0a962ca83c71411096e2608ab2813b3874419808b140a130c559403d813a00f44fc8925183d043e349825b021e2c1a133c2ab153d043e349825b0c161ff413385d9021e1a4422f861b149211044b685bb08f5099e349825b0c161764937921f0c36011c22082c907f1096e175963725810966a8290da84af0414091983d054e19220e7c1cf057d08de8aa8d42828b3d640a28e11046e09560358e54846f3d640a2808b1baa56aa035c06b231505160a28fe2845b1aac22a420f9c82022cb948ece840343ec92241ed811607b449140a3a1223c1c80780a320c107b604584dd0d0624b20f0d091056a3c1a0eec7ad08e234aa0e9c0130d250506302951a824b4cac8cd8c7a80a7009c15f40378c264fdc029826130460774092846d026205041a2833f2822413490f85190dc21bc40e99787006e17642db93a90c6613fc9b841d393622cba0a0c613024a441409281dd27ee0984bb982a514fa03bca3884432aa64ea4458939a824b050409281dd27ee1c9caa98b2300b105060a087fd067e0d241a281410c26074cbc3851f2e6a11a421441d38282184c02984108283184c9fb81dd024a503402c965705d61762092c61300a609840928a1d243e5e1c24d849d11d60cc408586e109c9049690f86133046077485393f700a61ff40e991bd29c24ea4b1b8c0708865cfc02c81252fe2554c0a081751e990496092815111c1074e3fe861330464d544ff93f703ba53849b9841503a60d147fd41dd8c26107a0e9d8130e3245b20e8c99714cd067e7ae820e82a32a542618926800f13dc8408605220a32fc9f98323000e0be41a9916e800f420427b842b088218148828cbf033e054487e80071e41054612c917902a1067e7738fbb000f0abc00341518a06436478c82af2861053e39383f2825f3194941832503a504ae28e84f1069904962db85b90f1e5c7201dc03b1ef103e6a7491f0810b4d343b991d680b7130c0024017810a01cc07c8ec506fa03e4762808500e6005c1c38bd2802f373402d8ec7002e2c9c0cf8c63024a356c06b81d1033e318c0bd8e03036e016c76383b501f23b1400b8b270462079c3f7888f11aa46f476041259b9a03e4762805b1d8e1e740cf8c63002e2c9c71c83bb25e221343f9812b024a4c640f4821b028e4aa4097807180e22aea092c19f18c6005c092412b833e0744631405b8256016c4c68ec0825702140398bd30702053c71c40f9800a03e4760801709822c9a07cc157010a01cc5e98381237a38e2042c085025e05440ee812b01f23b420eec12f04aa02120a8c08502ae04ba042c017164e18840428bd31d8a46f41c28e38810b04bc04292e31c7102160a8819f18c602140e8c591000902160a88017164e01443be8847117a207442687f31d8a06740cf8c63077a1e743a380d7054207a40cb92a9000a2b0441084bd010a16d20a8cec500a23b1c0a891fb1c721ea409781d12445054676391b302a238e20e8c19f18c6005c59385690b2a19020cfc017164e18840a78e3902c62f4cc0c83851d8904ae00b812b164d0546762838517a5053e8de812f802e1884593405b802e2c9c2608004802f356c00b8245029e07f40974017829e07f40458bd300a2005c71c8ed107020e140398ec50caa3754772805b083a2b04846401780a2318c0a781fd000a005c9d58ec7158216441de81511c060efc8eb85af2171063e166929f2bd206dc1d8878326fd053e0a780510d262b04843415187660b34976854d0251053e7348005263e12e47604125824a2c9a095ce69097a0012092c0d90009040e9a0884481d70c6c12f407581de4d8403a8f4681bb55f43e383bb12ad032e3418a78817b181422081ec81531cdc39a89cd14bd00f60b28243020627f404e89c0800b02a4727803d000a40dc0658e25017a195497e81571b7e0ddc03640bd8196001481b80a91c9e00f474a80bd00da4ffc62d40cb800a46f481b40bd870a3892002cd41007a02a472781fd019600149c18e25011601b405e83851d29032e05487d91c9d02f601e80a91c9e02942598dac81533a4c54180a91c4a3a4405e8d412b020ee49528e96817b02f410d80a91c4a022c03682391d264ab44228839109a1fcc2578e83002e0c0c7488253007a29146a080cb254a095c21181d707ca3a3c2b491d9272a079c4ff8dfd01a2358c4cb8fe8819702a4712808b00da08e474992ad109622d400b869d03c21a4cbaf863908720cd483040bd948a00f47488e93095e3a0c00b869d01523894045806d04724ab4422882306160b2c6a082cd1bfa) (ReplayFast.packedGroup 6 0x234aa6879123b2272c09e977107161994bdf80ff014a022c0f58345086e4224840832118a2444435b815521223e5c0acc4811eed05561fd8719097e39e20a0c0a5026f022c555803c81ff05040ac813701fe00dc0aa93c30116014426290e88283094c07f91d1028205640238037014a022cbde928909da5af43c7878d015e41341e983f702be0ce41f597fd21c617344af415f811649acad490351b3d05668de825101fe11ca09bc0ff014a00f4094c251237a11ca07fc0a5025200f4094802701fe12ec02c4129804e157495d808b006e29340528869023646f4aa680890f225e4c8ec81291d9903fe09b80270aba4aec0458037149a03fc02388e12bda0a44330811b023a157406081d128090506052891b265104a60be950e8007000c42e40ff83fa532a07dc243035903d68228f3d05e6406a065c34722dd02be1d483e90f162ba434a88ba80e3022c58383d500e102b63a383d500a20ef40568b0901162ed46ea88291cae08bc0439368815b07543a38113086a1a4c41480f4810f021c3ce91bd1c3d021e8de8e2081031cc43f84061864e0f1c1a5403d807a01840f48e1c80c3022c0f48af10986384201ec15f013a26943348a372ac65be434e81590102376c01a803d010e07a41ab8b9b185a08bc6ef82cd036e018418f838f107a20fc43f882706124bfc13d8729133a4f7c70b4061859a458c0bb8e170302018470980ad01ee2bc40eb97931d9a109c316836c80c303fcaeb88270ff500f60408ddb134a01840af809d064e245470483c72d7e05dc1708225039a0724983803d03290206b7c815f2ac605643d28a370d3a018404e87470b4e1a0c0f48b9b1bbe581c193966b1c2e30b44fc86f90302020470c872f0afa499446e4081aac6056437c88151e76133c165853710fa207409495aa80c3057c04e87930e5a1e540308a370102581c193873b03360dbc1b68ddb045209ec0ac879d03d2385c37c90670942384a040ca372ac61cb404e80af010e03ec0cc83850d3a1e946ef82cd0b4e376c39c8e1925a220fc41d882711ba241c37c827b133a385a030c08102be1e4c04e8e9b1856063404580612482032c474833b1849032e0af8793013a3a6c045818d00c200f461580cb0cc103ee70f8e7d1b0e085c6fc40cb8f260d543ca8658815f2e6c5da8217171d0186057809d007a003403089a52ac609dc4d680fb068a0cfc7d0836b054e3bec0d081e9173502be057800d00c2269404e8277135a34fc0af80cb006a05040acc1e91c3d050607785552acd032e69f9563146e376caa98e1f032e39f2057c00d00c2269404e8277135a34fc2ea82752ac600f48ad832701d21d0c1b78177054e02bc3c78797126a57ac1428ddb02822edc0658e7c828320a487c40fb84ea0ea404383270e860d3c0bb80af926a03ea030c03d013a0184057904d010e3a6c19380e90f260a9c8f283a2815f027401e83371ffe458c1b587971d9a0a9c48b8abb09424422043cc1f006a37ea030c03d013a0aa469d855104ee195c7fc836b054e06ba01ec09d02be00f419e834906860dac1b783ed00c204c4043816521ce07a470f89c52acd021e0578b9480c31e4c153808b02d628dcab18ddb265602bc1d18e1f1c3a169c6ef403d807a2694ab1808700c20b242ad866080c300f44d2808700c2057c0918ea70591021e030803d2ac62694013808704ca0bf41b393c71f9a02bc1a38e1f0e322802043c027134a4aec1b380af06c637a470f8347010d018601e9563134a027403093652a660a3ca79817700ba03a416081e30672542c612406182be00f4ab189a505920afc0058d3f0282156c1cf80610a4a3ee481a4061aac6088c0fb846113fe294c176403d807a093c08c403d80c2057c0458165013a292c01e82c91a7e156c2929035010307a468f403d82ca022c5258551054205a40ac88f1087a02442ff95ef037a073c60f803d05760204a338b4d067208020e7cd871a7631246fc8393161506f6478832716e624d41cb403d8122554c1a3803d20990186045865f037a3c5c079832500c20f820dec1e91951057e0af805502be26940458325013a06f414983e104ba057c4d2808b03d2287c57841bd82be269404e92c90f2e2e620afc2d3012a0b4c69f809d06060aac0af82ad10c206f404e828905a634fc0af82ad06060aac43081cf10ed0ab6144818d2a8a3354074879705ca4e7a0afc09d0512170c181815f05590abe13b833d141d06f604e830302be06f499d8d3f05c9073e04e8289123e0c0c0af82af039e0b4e0de809c855f266419b817682bf02743ad815f2286170c1449533055e540c05f42af813a0a24008891f13a1057e144891f031a55141278797055e0044af7815e855f55143cb8289031a03a45a6891f087a2aec18e833d05ca34fc16242ab8556027414485b10b860ab69aa9108855707a46ba42a9ac5a31fa0f4c071015e04660458b06815f01c443080af070a4dda057c0710cce2a7c038c07102320e145da8071015e04640f483851532130cad541e9870a2ee44d2809d0b862ed451b869d03d22e3cb038327175e558c3c086f907720aa44a9966b0f1a4afa154c7a9070a0f5c9478845108e1c6444e88bd0b6a1cbc2b487cb176107a61c28bb5013a26942e18a37290e558a08cc071134a02bc04e8e8102322c2c2e18e7d146e56ac2548e6303d2)))) (q (q (ReplayFast.packedGroup 6 0x5be41bf8db9079605ec8eb8d391bee4d7c73b407fa37a3872000c0b700025dac69c807f188e39fc1de80ad1cee1e8405b80a3000239c49e584352f7e2c2205bc3a9014639c403f8c47037202b47e480011cee395c076802304a2323406894d7020a39f437280d880ff02b408c8001048e0f640568e77176a08ec00080a31ce20ea41e78e7f10520eaa000c0ad160e395c05180ad1c3a00046238e770f5e03f47384001804602b473b80a31ce209142328c8d0f9a039c0728d39000207040e28bff1bee04ec92d8d84800302b401182451472323407280a308ca1f342e880012f520ea403f4001815a02dc73f80011c3a01fc1dc8d38800303b40458bb5004602dc27b81232f7e000405c89d50a4233ba076c0ad160d02de05680b71612395c2d28c470ad239dc37880d8816f02b405b40d98046036470e919d1b0a4c3469c83c3031e37da06cc08b07aa462c1d483ad2b4e37dc0b596be815b395c06c80ad1c3a38d40518e7101da311c07ec1bf00a103b69528e7f0b42028c73881a31cad02b60518e71015a16849528e7f1cae1a4c4148579211902b60518e71188e02b4b528e7e81b3028c73893cd188e5e2c2b4859f1cae39fc06c80ad1c390366119893908260eec23e90c08147028c06c96371cfd036607680a301b24f34b7b965d1c3903660768bb501b2015c70e40ed8146164cb55959100e301c470e40d9ab22028e05180b7a4e639da051cb0901b2387405b8e7f1236028a06cd3ab04a2008c09f8d38816f2c240458bb500ae09140e3859b02e6082c1d4977f00fd028e2cc87392756387405183a9042207a2051d3ab1c3a01fe0358e7680cf311c73e8067002e02b4ac88e7080cf311c69c879d0da2052c4378e5680af08e43d1874707aa2cac1eb884d0fe6224c623805700fe005c03388fb1ced01fe2c7960e80cf015c1ea87471846164cbc5819880af03446238e5701b2009c584402fab1e0a72009c01300fe008c0918345005e4eac1a1833701fe03f402580350116044c03390a713161ba49029297016e03cc02b80a280cf004c03f802302460d1401793ab00ce4cacb40822b04a60d0c19b81d701fe0f1c025803504c209dc07682c681ff008c09191b1027212ac150810c81fb004c011812300ce4cacb40822b04a600bc1a2807f06860cdc1e380ff235e0a8407e81390956043608b80571f323c1c8228a7910ea418202bc117004617d40868f8d1efe015c771410d8046044c0868efd200e0ca481e410d822e17d401181110902015c7bb8ef881fb008c09180ff235e012c13082c703ae4eac01a8023024603b604580ed269e1c9c07e40ed8116508ca0f979301da03f207fd3ab0116181c13b8ed3118103b605490c924d1038626680f080ff00bc009802302464cacb4080350096019c1158253066e075c8b1836b02724a5c8ec924d0046101a017c02302460006009810d068a019c011968108c60e240fd8343066e01fc09382532656044c130811b01da0a8413b8001005e26b45329810800342447cc8f07208a425453c812d087e609cb378000805f008c04580e103da1c9c3818d9f11c2114488886b10d063e5c8498a85005e48d43f340ed80465a0404590a70dd203b40f0811d2fca44bc07f411d80461ba404582a31faa1ac43418f972126417c25186d881db008cb40808b00e60474bf28fd501da43e434184a2823b022c14b90bd1309046e01196810116044c16380f306d60a648538b5f2b2e262c34180a280ff008c8d8813909560a8408b807f0bf6044402b8ee31e0e056477c41119efe403c0ac900280af10ec08980570222380442f407f8046044c81e8efd200e3e3409698272cde01fa08bc023212a3c2480890630223044c5c4410d8026008c1288553004d041673b8c47128239fa009c69300261834669918d23b1004e009842303fa119207fc44d240903361db80df254502960b594e48133022c74c8051004612a425f84f31c2a43a2046d0dd14325ad2044c0232ac1009e0918023811a008c2ae80ff014a009c04484b1146a2cda046c0ff0046029401398530312033404680992a8e022460e91d91f9a3fec12b89fe813302340668305004e008c0529853031203fc0448c1d0dba1bac7fd81ab13a502360668305004e0294011810530a615749d7808d013203fc08e8089183a3bc459b91d92ee2272c33280f1021a070426b8fe31bf6045a066c02700460294c298189020a157404c80ff0116033408e811b2aca4aec1158089166e5dc41c580f10d2e0ac41028ecd100e080c526813d000903361d48027014a008c0829853275e03fc0458145022203340f583452a2259fc68d8a5f29ca0224afb8fb0822302940138023195e0416a06860f0e4d03361d48023014a614c2ae93af011a026407f802709660514b50811104ca27fc066936b2946526c8a6802b020a1d241b483132a9613a40c981cb271e0ccc2d7811e8223029438f80ff9baa008e07f8111004646f4052803c821b041c052934f0a220432088c0271fc5008e0458023022212c43c880ff004e1ab4052954d007904460448107014a04440a0803d04a204a42e48ecd0a4606420a0c02701fe3f8a088c02701fe3f8c088413d868a14ba088c0990112041c05280270116050412881292f7e55343c891d92ee204f45268ecd0a2e044209ec089020e094401392bb0252) (q (ReplayFast.packedGroup 6 0x1c598404d800e2c62025c00715d9009e0038af28047001c568401f800e2c72009c00716290036006800780be001c0118465020e54e4009808b003e01c402f8d9b000e5c4460e846515f2008c25f84bb0d0a1eb46208c451a9a0f5c06680df109a211442382690fe6208c40e83df05964a046c1869d10364a3c6fa863525ce0b1413d830d0436079c1e3864e8027007c02f8071000e000425c8013004e083c04492e12a0a5382013c0232aaa022c02f801f000e000425c8071041e61cc04740138046048c00f805f00e2001cb888c1d000212e463683b700262564070804d0111004e003802304b20222003c01f00e207f401380070026012c04b808d14ca03c406197710f2a54c40298c27216a11bc8544053803e009c003804b011a2994009809701e25dc43ca95310186014c03581fd00e2017c25f82c321f602f48894053804e001c025806b00e2017c043824501e2030cb7f8642800f008c0138007011a025cb7f950f0895001e0298097020e060c013801f011a381c03581fd00e22be402f808b08360264b5a828300ba194c22082030b5e16a44b281d70c2a5ee422d8425061e0cac00383ee81332be401182c909ee10ac57c82a1088233ba04bc07100be01ac321408d848a021e0fe801f15f2017c01181012806177a035caf900461954164802315f2195453e8dac80a7008c13082631129007e038806b0116007c0098af90046048cb4782c900a60a24046810718de2c7c04386611d31021e0118af9003e004c16480710752017c25986550112021a046c07115f2017c055864280e3017c011825127561a4cb40932b020253bc452406b803e004c57c802300d60944092406b8116007c00983a915f2017c011892706b607c40359710803f008c04597bf003e091401a807100da1a4c080896080e3022c00f803515f25efc182802300da01c454e80e701ca264c3c9966b0be629c2038c245004605bc0ae86da803f025c051801f2d7e2be4a7980a503fa15040eb97bf060a017c011808b0c8601b452c8f0b0342009c7d097710119007e04b81d7014a07f4051805f03ea05ac98386f1003e2afc8ec401f812e028cbdf802300e2007c04c40a58146025cbdf805f0046413400f81c28147025cbdf805f014602b409b86e7014902b60fe809701465efc0458a8d124d028e57c97bf0116028c32a892681472be4bdf830500be04dc373847f0f621944325816b1941025e04b904c80e32be402f8071014602ae32a846481475efc02f864280e3008c57c97bf00be0b2432180232d02022cbf2833d00e1025ebdf805f04262be4bdf83e90116025c05180af0f2e476434c822d064e27fc1d040a3af7e0fa401187950e861d140a1409795f25efc1f483050a8e2be401180970ca2567a04bd7bf07d202ac04b80a323b2008c0d5911c8157008c2ee9651065e087c8cd951c81470c1457c8795092e1a8c355955f2a3a0cbc4e9409795f25efc1f483050116028cbc980970f2e1e5488180af2abe4bba051c0a32f7e017c011844b01b9028ebdf83e900be084c01196ff2f26025ca87879502420e9204cc05f0e99017602e8af8810f0954b88405faf7a094c01181d30202094c9e291bd0131017601182c8808b1a1400240098046017c05882bd008a02ac03180370d5a2c84006805d0146321c2188791010e0024106834507b5028e02e802300be02c415e80450156018c01b86ad2212021e8de803c80bb008c02f80b1057a01140558063006e1ab402e800d2bb21c9c2a2834522124134b6a981913f1017ea788045054e017cc07814e80bf017c03f904d27ba011413b80a3015a02ccaec80871852309c4d38c1e810f008c006804500be01fc153904d012209dc05183ff27ba021c05680b31f6653e470489252ca20cb44ff843d05ba17a41398cb5221102ce9ee83ff07d229a48438f9305f63d1a056c023008a017c03f80ef014702447d98023001a058c0f981a9050e44242278cba810f021c4fc95d90079021e01b86ac80ff0a9c19b834500be00dca788073a6c23f2a02fc343069253c415380f300be554c10a405f82ca4f74048904d057a1c9caa981a70046017c1f0833d2bde18446498c2880e329c40364067a82212aa02bc14b0b39000651c8001002e019c0438bb5014639fc0288057188e59cc70e95a704720ee41c0807305ae37dc3988e571052162c974405780e2075403f80a31cfe021c02b8bb48147028c043806713f6569a051c4a700e1021e038815700cd01c673b8001002e04640388c47010e387491a8050810f39dc08c8087236639fa043c0670f722ed4000801700e2311c0a58583047619fc44787ef125237dc1df83dd161234e41de80b280e3019cb398001002e00d473f8581176a019c51c8e1d2b4e0e048c58073075e0b5c6fb406780e2019cb7c407180e2019e0518c47015a019c5da808b161210d411891d707520f5473e8001002e47ecb588e7f010e37dc368831480cf02b48eb80a300ce0f3473f40ad8146311c73e8001002e39dc0568bb502960dfc6dc817b1bee06dc91383b100a102b600080171cfa028c6238e7723f639fc368883509aa37da051c0a31cfe473c056809c8147000400b8e7d0146058c73b808b1612160405b83a913ea462c3988e1d078237da05bc0a3015a4f7412d40ad81f6028e73e8001002e2ed401a8e7f0da2) (ReplayFast.packedGroup 6 0x19dc2ea949b243e0d2400e871111de0316a4d8ffb195e3a6200ec01d2b860daa00ec01d1ff62464028908722261ac452c80c51e95030e01a8e3e81771ac44bf800080cf019c087908680cf02ec033929128220272033c0bb0912019c7a340bb890a420a04ec08b2aa61c9c087908700b2033423780cf20dd022e087908725220162040c19911c901fe06e853080f7010c0d74077827603f405183af0155018e3d6893c8087010c0b6815702c603ec14d840b119e46f435a809c8087093c021806322c22d3c08f808a80c74a3409a81a50086093c3c8808b0242018c0ad404781e601dc036815701e601dc036898d017603cc04085931c5213dc71880111c2238bc0378cab0c7e01dc036816301862964013807b07ca093c716865f141642cc78e807f025e011cb7740bb81e601dc036806f1956004470896ab1c5e18fc05d4081800a049471380111c2238bc37c806f195618fc0618de101e601dc036816307ca38c48c4879d2bc20202061c0d31c52030c71640d380ee01b409280f301a623f415240d381e601dc036816307ca050401340c38022384401380f300ee01b40b183e5018601d409c40c3802238440378cab0c7a02ee32f9084803702f49e1401181e601dc036928d0f1e02ec718816307ca030c7178011000a049471386f9231201bc6558e2d0c7625dc38d88c5117a02046f08e9b25550046061806f255603cc03b806d02464a343c8806f049e063400880d32539004694687910036093c08d8ca30022042c09940c380ee01b40ab80f2817701dc036898d01e501de013806f195601dc0ce8a4080df03cc01292a507ca0494713813d00de060405d8883033a05840138123124e35fc6bb81a3036a06dcaf58de0817704f471781251c4e01bc07980250df24dec26780bb2f3e38a42179637000902ee0798025043e02ec42880048177087c0928e2700de04f471780f3004a1be421788f31c5101be0798025131a01b2012c16b02b203cc0aa83e5004a04f409285b1081a38b47178e310f3a389c37c815d000a02ec7148597038e04540af97d12646062409880c30256249c0a1806f1025057e71883a9078a34846f088a70e624fb4ad8411581e616c42068e2d027a1a6c34e8e23022a35da05dc79d0df210bc05d81bb2dc221ec357857e82bb4ea4079415981e605541f2813d275246220a0cd210d2605020aac69303aa009c6908141817a229c8b2413d827a384432a8e2d1a4203cc049802730320f9405e80d71d5e3dc209ec0271c5a01d471885ef1a4104e67188a0b1a4104960b580f30892048a079c1251c5503ae373891080eb1b9c393803501d603ccb1b86e70f62288c03a80950d6a03ee00780191716093c07240f38856001a075c42b2bb21814204842b2bb203cc9fb80eb2c7e0652079c6052c6e1022075c42b01d61b9c3d8987b01f65d9425e84c902e20642054cfc1112e142cc09404f81e61b9c3d88c97015201ac049877b02ae013a079c6e70f62576407981df198e18040af4081876a020208cc16906b903feb9e81a681e7024c53640ed82ca03fa06fc617017903661d48154819f0864a8740c581be04e205dc79d09a10176076824100ba05ca045c13d031e022c000409385d601aa041c17507ca352c06b808880d701ac34986f100d6043c041800702ba14c4293943f05aa033408395530c0203648c7849f0282089c0ac4083810601ac00389110dca1a4a041c69301061bc40354083810602ec02a4083818a01ac00387270d260e9c78b80f30412024c0b68fb3260225143b687630a7e484447b80ce80d7043c0038693287e00d405e806b1ec6121c337918f03260572035c06b0d2600d405e812707ca3d1c08c8583210648d4041812480d7005c00284bf098601aa0d3c2c100120b1a0d1c0f70fed04ce099815a8337093405391a080bb08f402e403fa54a02f201dc573007e00ea045c0eb027a12a40454199806a02f2003c007160d065e00382e6805f001c017410f800e043a006c00d055d06560038266825f001c0974193801a49f20a8c00702a106460038a6a831f001c2524075800e01d20c5c0072a5d02a600680a8831300341ac4183801a0c3a0bec007031505e6003956c82eb001c0ba415b801a056a0bbc00708d505ce003868682d7001c2ab415f801a1f3a0aec0070b750566006829482ab003427f414f800e13d20a2c0070601050e00690dc82830034685413f801a1092063c00d018d04f6003825e8263001c098413b800e295209cc00704f904de00387be825b001c5734129800e5462093c0070829049600384988247001c2414121801a321a08fc00d13ed04760038178823700345124119800e2c5a08bc0070d1d044e00389ec8223001c487410d800e4d0a083c0070bb1041600385388203001c76b40ff801a285207ec0070c31035600680d481f7003410e40f1800e54da077c00d142103b600383f081cf00344dc40e5801a26ca070c00d13250376003954881b300344c040d1800e4e12066c00726e502f600380ee816f001c551402b801a00aa059c00715a502c60038ade815f001c56c40ad800e2a4a055c007159902960038adc8147001c5654099801a17a204bc007158d023e0038aa6811b001c567408b800e2c02044c0071635021e0038b1280e3001c56b406b800e2c9202fc00715a901760038ab480a7))) (q (ReplayFast.packedGroup 6 0x4e026800300b2066c030891902ce379439887ab0d3a00a411f80450166018c36893ed002500a63d5869d005222349f684cb00c704b4052406180b21eac34e819b046a16241da81b72fb6051c0f287ed0996034409693ec80b3029c8c34043814e461c0cd80430006345a021c05900c2018c6838dd91ba6010a031c0f70e621e7c34e842b000635a44e48d5f1ba658143368881104e5a4418691d51ab20a0413f82d10da252dc34f81870c6e134c25b841680c3000c0574059800635aa02bc05725c6009a02bd2e300d9013602b8005009a005c001803f136a33d202bc003010901360018cfc809702542f54023802a000c033802300ce000c8de93f7009659ecc0c8e9880974fdc05e8f10803f1a0400f4047a012054c82040459ad208fc05240438d3a1e7c398882b26a5010697389ff2f6100fe03580050d2500e624f88a4806f1e6c05e400b8b9e002a016c4cb1ad500ae0368027802e130c00180ac803b04c40ff834c8027230c4688afd0d621d42004c0270011001600280030026024c0be40138006014400284bb012600b2002c86d2f8e001400e86e70ee6263495280bd0b3e15a48eb801300063a647ac853d10d601846cf40138dce02f4b2b802a800b2634952886d0b3e15a4be380371d460ea41e383cd00720014001805102ee12ec261802d015a0e1448880a4800b4a940a283e5000a01bc0158311122200fc020804d010e012c00992ad2b824772020c07501ae00045d19480807f008c03a8d2e807302f400192951ce900de4c692a510da167c2b497c70eca1cec02791bd017a4a54015c005005601b2016c00102fa130c046402b87ca052c0238a59070a3aa40448e0b00c5009ea7880218126006e001970700a1005e0018050802b049c001c01500361a4c00180171b75000e001802109ee009c0158da9013900ae00194d30041009e00a8003004213dc7c280dd20b9008600180dd0042000c8438179008a020c2984021802a00841a380b9011e0054010803f0c8a0a8400b8cee8043000c02080f1006d00560018015004e010401684d9004200ac0608037802e1982010c02101da381a013c027035d00b600b802d1f9a02f40138017005a3f3461280c1006e090c0b180ef0232001a01bc017005a30947e680c1031500b60018015802a01aa013c01702ca009c016803701be0d8a01bc165021a000a016c0171f9a0434612402782f2000a00bc0170262000a00bc02700fa005a013c0170126002200bc003004e0d14041908726c200b400d803729e202e403f8016806f00b400d8003004e0d140418337210e554c3938073056e07ac05c402d8006009c1a290871f3a1c9caa98080804f4134001908705e20404811400380060244001802700364f0c633806a804f009c0018fcd00d6024c04b804306a9009e00191df278652e44074003806e53c40018349035e3d1c02b8f928007000c1a180a8800700dca7881af01723d1c05490891f2600b405b8027085a416c657936100b2000c2014037815200e40048037068a10ac19b905b2aa64224820952906863e4a01ccf47015202dc84390850bda3c0c05d842b056a0d1404e95532112416c6578f750072171c42c8855115a1f142e086830da502ee054834506861c9c04e9553035e02e43748bb6816f024c1a1800900fb06bc03e40a99e8e451c826908705de3af481140978036024634993c280af26ec0a3801b013e53c484380b900ae036c036408f80ce01b203ec01b0d25016600d80d70b8a015e0478683016d009e033806d00b202547d780b8802f2f5c34180168037015c013921f0035009e02b80270122421c0cc807d1f9a253c7e980450a0a141c0658a0080fb009c048807d06920d0c3bf407d8122009c0cc848d00ae421c03e809723ea067c02283451f29025e04891b3004e00d41e3873b260e14b40ed8ae90e0501f67fd8345066e01f2041c4ab013901f644b80f51f823ddcc094057ac6e02440138a1b078e1bc401a80bd091a01b402b807d020d015e81a8343066e015a022c045002d015e44b981301ea06847bb91b5006e3f02013c027012200d405e8107252a01b402b8fcd206a0f1c03e4057806a02f494a83e5020e421c8d9804701061dcc1e38343066e01f407a88973026052402b81b08107013c1c280cc804f024401a859f0b2a02f494a806d07ca006c013804f23ae011c1db838501063cfa013c00500da00d41f2814b012e02f40488773068602a420782cb01ae0f341e3804d004e012c3a080128037024401a801a812f00d405e8091243e3f348b7877328320272048c06b0f66024c0bf8644803306bc0b480e4801f003c00c809101c9014e08192ac803f047472d4011806a004408e801f002200d408e80530992396a029c0350022014c00084bd1d550046c0c965d006a025c0338010812f6064b2e8035012e0046756801102c60e140364097806a1a4c6ff408580a2025c2658cf8807f0214374810f085600fa042c42b2ac2019c30284050966548201fd0870176421200ec0c30b2a1d7c3b486ef0dbe00740c18629018d007601f80850b2a526c952875f0ed21dcc3b786e70baa19cc33b801d067e0d0417f80511232421c35880c51f2e444c0ec8f4a818b025411b928d040e054200ec7690dbe00fc042859529364a942cf87730ede1b9c649801d0c2a21ac94680c4803b) (q (ReplayFast.packedGroup 6 0x3e47c984f7008d0036804800100123c0c1509089001a3e4c05c9267004e0ff2006c00100123c0c0198003068604c4006904d1e8e198c3a58856806f00f400080230012088478a40318042000c0288037000a00e404f9087007600c44c3403b80020ae419f82ce80731edc02580030de661ecbb288e70222000c2648050806f00840258006806b000c08b806300a100c634089828043008401894e10e4e0004001800912160d2437480b916c900c60018051007a132408b402f813a1ba2012c303004900b65cc804c80570c0c3594029a2d2013200eca5d0099005e96f804c80270b6c0264011851a0132000c0011fb1002e18c804c8003007c008800104d2002c00b809f06a200a4009801d017900a6005806b000a000413480170c024f8400d809308420afa009c00b00d600041348017013e18041a8806127a2039c33783d1002e006c0118f150051002e009800b005600b40248137005d00b6015800b195d00ae015842b008900ae005802984d21782009d087003606bc00981a1004e006c0d78013034201b2009c5f900620a84001826b1012216c00984811115004e0058fa68023006c78140018022004c00080830051004e1a0801280530004011808a8027006c00940118002002e011801680030004150801e8003010c01580030002015c00d8269057e0a34145828900160d043608603035e02fc04c8011290a503c01491bd07b216fc111867b007100a613480030036367c24993eb0d6a239a005c00104d2006c15f8289051a015c005806b000a53342d580110299002e02b826906aa000400d82bf0516000c1cc826d1012216c005810902865a547a3905b17f23c0a005c00304d200ac02b80510002006c15f828905160534a0786c500164f74b1f967b23ce1ad4016804b0736044c0d983e9000a132c014402d9a66307c0d9400b800209a400d82bf0512015c0a6802d0b7e5b5401b800b23ea10ac38b402d800209a400d82bf0512503c02b814d000600ac016804b1b3d00b600d80033016239c389804f209a276403b807900ba3c3a015c01b04d2252a00bc01b04d20b22008c32f013202fc16c8c9925ed000600d80550002015c00d8269006a00ac1a0802d0022092400b8c7b038a07bc0a694cd0921005e000802d04920044015801702de0d04134801b057e0b2400182a103aa081c070836527a202d4b6c8061007e421c2158052805b0004015826900360b2415f8627054201ac0169423053e3c54032806922d607e42468278805b000402b91f30056005c0b2834104d2006c01a8003150200b4826806300ed00b649b80068057006c0d780b900550006000801f80360152009c1af00b100060018057003609a415082c9057e189c00083410d82180c01696d52ed628f4bd28013085613dc200801e805b006c000834104d20b240d782bf000600b4a1180b91e2a367c0258b64805b000c1508269003600041a0803b04d6201445582c9057e189c36086030132198c0d7809f063e0c9c48c9087017217e45b1802716c213ac345400184d2006c16482bf0c4e0a840018057008206749ee802d284609bc127806b004a3c5401e8d1f0002486c02789e0805b067400d82a100060a6c016404180ae09a400d82c90006017c02d80370081016e02b805f2ed646f40bd800300b6413202fc05704d20d5400d82c9057e189c001805f053e2e2c27b8d9f04d2006c15f82c92846015c15080030096013c78a89f90d19017e02b82691502017c00b8067000a092a033c003022e018e26590e880c3006c13480930ab5017e02b804f049501068eb96d5003609a40cb80411839017600d8f21030a3c6202dc0510252132c6f7405786720cec02b4059803609a402186891e2e318430190cf0096196a02bc057003606bc02a82a100b202e40134059a6c20e3200fd2371e1d00060008007210e001400f4057803606bc02b8f0f246e009a02bc00304d2390a01fc00304d2421c340830711c5006e04a803f0035014e340817c808b000c0be404381360014082404180460a8421580510986329c49d8c7c805347ec0278d271ad200a41c18c88805306741508029005b009460e402985122b8a012c003002e009400282b3004a03acb488029002e000c0128005006a2464026869d005a063402084cb015602940599233169648e41d4888d0146208c0748b7304f6038a020c04d0006005c002803500d6421c02e869d015e349c6b480f70082010c02286f70f0a5afc21982c300a6345a022c003000a35a400b81dd00d65c0c38d4043800a017446188cb1046213c8fc862504f6538c16140419b4200146ac80a7006a24643a3842b0e324214011813f0cc6174c781905b2bd600cc28288572135009602080c9004900b608984cb15c5009601480030082005c01280b1005a000c69680a7049e4ffc2e98c7b1a1a23fc1bc8d70804b00a400180170082010c05584c30049010e01480031232013400b80412d22010c2c7814f014e4bc41dd884d108a1fcc41197db028e079410d830d04f6139c44a404380b602ca020c09306e500a602b8105002647ec015401380561bf400b80570026000c05784c31a8d004e00980290006013434e84cb014a066c02f86f90192246411a86472d220efc02080708027013402b8043002600a600184cb0161004e02680570086004c00184cb0145) (ReplayFast.packedGroup 3 0xa91bd003e00340018023000e00141278163001e006c46780190d6a002401e86530c9a03640008f9d2099002600d8003001a001c025807a800f000c006819d054201ac000800904ee0ae47ce81af23c659ec1388349000e1934012801d005a005c05080d92099000e00680030042093c00d894b035e00641a4800b013a554c01784531a75002e127800f01fe1c9c015957300520044005801301a90086001800d0036252c0d783490e4e554c068400d800600c40108d9f006a001401b842b0ca6024c84380230542000482d800905723c0c0068349067e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36568 : (runProg 6 (evenMask 217) (s36568,get4 s36568 0) p36568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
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
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h86 h88 h90 h92 h102 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92) u108 108)
  have good : Claims4 f s36568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7305,(R u1 Z3 1)⟩,⟨Z715,Z4464,Z715,Z715⟩,⟨Z1736,(R Z5081 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2568 113),(R Z5679 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z163,Z3722,(R (R Z7556 u24 24) u88 88),Z163⟩,⟨Z935,Z4708,Z935,Z935⟩,⟨(R u40 Z1936 40),(R (R Z5199 u86 86) u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2767,Z5788,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),(R Z3988 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1102 u24 24),Z4860,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2145,(R Z5342 u86 86),Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 Z1411 28),(R Z4982 u102 102),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2360,Z5466,Z2360,Z2360⟩,⟨Z3229,(R (R Z7068 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R (R Z7405 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z4528,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5129 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z5716,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z184,Z3774,(R (R Z7623 u44 44) u108 108),Z184⟩,⟨Z970,Z4747,Z970,Z970⟩,⟨(R (R Z2028 u104 104) u111 111),Z5245,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z2826 63),(R Z5810 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4042,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1247,(R Z4880 u120 120),Z1247,Z1247⟩,⟨Z2180,(R (R Z5364 u86 86) u102 102),Z2180,Z2180⟩,⟨(R Z3118 u108 108),(R (R Z6877 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4242 u120 120),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1495 u95 95),Z5008,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2387,Z5598,Z2387,Z2387⟩,⟨(R u63 Z3267 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u65 Z62 65)⟩,⟨(R u15 Z768 15),(R Z4590 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1847,Z5150,Z1847,Z1847⟩,⟨Z2670,(R Z5747 u120 120),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7744,(R u65 Z226 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4780,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u40 Z2045 40),(R Z5274 u120 120),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2947 113),(R Z5847 u120 120),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4917,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5383 u86 86) u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3164 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4284 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R Z5024 u102 102),Z1529,Z1529⟩,⟨(R u49 Z2509 49),(R Z5621 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7173,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R (R Z7529 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4636,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),Z5174,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u120 120),(R Z5765 u120 120),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z270,Z3882,(R (R Z7803 u44 44) u108 108),Z270⟩,⟨(R Z1071 u86 86),Z4827,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2115,Z5299,Z2115,Z2115⟩,⟨(R u90 Z3001 90),Z6731,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4140,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1356,(R Z4940 u86 86),Z1356,Z1356⟩,⟨(R Z2343 u111 111),(R (R Z5405 u86 86) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3211,(R (R Z7004 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z692,Z4352,Z692,Z692⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R Z5054 u120 120),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2536 113),(R Z5654 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7214 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u1 Z9 1)⟩,⟨Z719,(R Z4478 u102 102),Z719,Z719⟩,⟨(R Z1759 u102 102),Z5092,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2572 113),(R Z5699 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z167,Z3739,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z167⟩,⟨Z948,Z4718,Z948,Z948⟩,⟨(R u40 Z1940 40),(R Z5204 u86 86),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2776,(R (R Z5793 u102 102) u120 120),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z340 79),Z4008,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4865 u120 120),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2155,(R (R Z5349 u86 86) u120 120),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4210,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,Z4989,Z1447,Z1447⟩,⟨Z2364,(R Z5474 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R (R Z7409 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R Z4554 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z5720 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z188,Z3810,(R (R Z7707 u44 44) u108 108),Z188⟩,⟨(R u28 Z978 28),Z4751,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u40 Z2033 40),Z5258,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2850 127),(R (R Z5814 u102 102) u120 120),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4052,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4887,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2184 u108 108),(R (R Z5370 u86 86) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6903 u24 24) u88 88),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z612 u92 92),Z4248,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1500,(R Z5012 u102 102),Z1500,Z1500⟩,⟨(R Z2396 u102 102),(R Z5605 u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3271 63),Z7133,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7513 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z4600 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5155,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,(R Z5751 u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R (R Z7760 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4786 u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u40 Z2049 40),(R Z5278 u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2956 113),Z5864,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,⟨(R u90 Z1334 90),(R Z4921 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2241 u111 111),(R (R (R Z5387 u86 86) u102 102) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3194,(R (R Z6955 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4297 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R Z5028 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2524 49),(R Z5629 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z7191,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7536 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z864,Z4652,Z864,Z864⟩,⟨Z1923,Z5185,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z5771 u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3886,Z7813,(R Z294 u86 86)⟩,⟨Z1081,Z4836,Z1081,Z1081⟩,⟨Z2122,Z5306,Z2122,Z2122⟩,⟨Z3005,Z6749,Z3005,Z3005⟩⟩,⟨⟨(R u90 Z499 90),Z4152,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1383,(R Z4944 u86 86),Z1383,Z1383⟩,⟨Z2348,(R Z5413 u86 86),Z2348,Z2348⟩,⟨Z3215,(R (R Z7022 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z696,Z4366,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5660 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7256,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R (R Z7319 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z723,Z4494,Z723,Z723⟩,⟨(R Z1763 u102 102),Z5115,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2576 113),(R Z5708 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z175,Z3760,(R (R Z7564 u24 24) u88 88),Z175⟩,⟨Z952,Z4733,Z952,Z952⟩,⟨Z1944,Z5215,Z1944,Z1944⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z5798 u102 102),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,(R Z4869 u102 102),Z1168,Z1168⟩,⟨(R Z2162 u44 44),(R Z5353 u86 86),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3068,Z6845,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),(R Z4993 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2368,Z5490,Z2368,Z2368⟩,⟨(R u127 Z3250 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R (R Z7456 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z4564,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5140,Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z5724 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z192,Z3827,(R (R Z7723 u44 44) u108 108),Z192⟩,⟨(R u28 Z985 28),(R Z4759 u102 102),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u40 Z2037 40),Z5264,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2871 40),(R Z5820 u120 120),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4060 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),(R Z4902 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2188 u108 108),(R Z5374 u86 86),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),Z6917,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4266 u86 86),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1508,Z5016,Z1508,Z1508⟩,⟨Z2454,Z5609,Z2454,Z2454⟩,⟨(R u127 Z3291 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z7519 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z792 79),(R Z4608 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5160 u102 102),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2688,(R Z5755 u102 102),Z2688,Z2688⟩⟩,⟨⟨Z247,Z3873,Z7766,Z247⟩,⟨Z1038,(R (R Z4790 u86 86) u102 102),Z1038,Z1038⟩,⟨Z2084,(R Z5284 u102 102),Z2084,Z2084⟩,⟨Z2977,(R Z5870 u120 120),Z2977,Z2977⟩⟩,⟨⟨(R Z482 u26 26),(R Z4112 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4928 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R Z2318 u47 47),(R Z5393 u86 86),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3198,Z6982,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4304 u86 86) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1545 90),Z5038,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2528 113),Z5637,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R Z7204 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3701,(R (R Z7542 u24 24) u88 88),Z141⟩,⟨(R Z888 u26 26),Z4668,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 Z1928 40),Z5189,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2733 113),(R Z5780 u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z3938 u102 102),(R (R Z7836 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1085,Z4849,Z1085,Z1085⟩,⟨Z2133,(R Z5310 u120 120),Z2133,Z2133⟩,⟨(R u90 Z3010 90),Z6762,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4950 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2352,(R Z5417 u86 86),Z2352,Z2352⟩,⟨Z3221,(R (R Z7029 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z705,Z4432,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5069,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z5665,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R (R Z7283 u44 44) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7389 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z731 15),Z4516,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z5123,Z1789,Z1789⟩,⟨(R u49 Z2596 49),Z5712,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z179,Z3765,(R (R Z7583 u44 44) u108 108),Z179⟩,⟨Z965,Z4741,Z965,Z965⟩,⟨Z2016,Z5239,Z2016,Z2016⟩,⟨Z2806,(R (R Z5804 u102 102) u120 120),Z2806,Z2806⟩⟩,⟨⟨(R Z374 u24 24),Z4034,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4873 u102 102) u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2170,(R (R Z5360 u86 86) u120 120),Z2170,Z2170⟩,⟨(R u28 Z3086 28),(R (R Z6869 u44 44) u108 108),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4230,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z5001,Z1481,Z1481⟩,⟨Z2380,(R Z5503 u120 120),Z2380,Z2380⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7093 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7485,(R u1 Z42 1)⟩,⟨(R u15 Z764 15),(R Z4578 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1830 40),Z5146,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2664,(R Z5735 u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z3832,Z7728,(R u1 Z201 1)⟩,⟨Z1000,(R Z4768 u86 86),Z1000,Z1000⟩,⟨(R u40 Z2041 40),(R Z5268 u102 102),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u49 Z2932 49),(R Z5835 u120 120),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),Z4910,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5379 u86 86) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3153 127),Z6935,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4276 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,Z5020,Z1515,Z1515⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R Z5614 u120 120),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨(R u127 Z3297 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R Z7523 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,(R Z5164 u102 102),Z1896,Z1896⟩,⟨(R Z2695 u120 120),(R Z5759 u102 102),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z262,Z3878,(R (R Z7782 u44 44) u108 108),Z262⟩,⟨Z1064,(R Z4795 u86 86),Z1064,Z1064⟩,⟨Z2109,Z5294,Z2109,Z2109⟩,⟨(R Z2991 u26 26),Z6716,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4126 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u28 Z1343 28),(R Z4934 u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2331,(R Z5399 u86 86),Z2331,Z2331⟩,⟨Z3202,Z6993,Z3202,Z3202⟩⟩,⟨⟨Z688,(R Z4334 u102 102),Z688,Z688⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z5047,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2532 113),Z5648,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z159⟩,⟨(R Z913 u86 86),Z4696,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1932,(R Z5195 u86 86),Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z5784,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R (R Z7846 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1095,(R Z4856 u120 120),Z1095,Z1095⟩,⟨Z2141,(R Z5323 u86 86),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨(R u28 Z1401 28),Z4959,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2356,Z5457,Z2356,Z2356⟩,⟨Z3225,Z7043,Z3225,Z3225⟩⟩,⟨⟨Z710,Z4442,Z710,Z710⟩,⟨Z1727,(R Z5077 u86 86),Z1727,Z1727⟩,⟨(R u49 Z2548 49),Z5670,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z7288,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R Z7307 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z716,Z4468,Z716,Z716⟩,⟨Z1737,(R Z5084 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2569 113),(R Z5690 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z164,Z3724,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z164⟩,⟨Z939,(R Z4710 u120 120),Z939,Z939⟩,⟨(R u40 Z1937 40),(R Z5200 u86 86),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2768,(R Z5789 u102 102),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,Z4861,Z1129,Z1129⟩,⟨Z2146,(R (R Z5343 u86 86) u102 102),Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4190 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u28 Z1412 28),Z4984,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2361,Z5469,Z2361,Z2361⟩,⟨(R u63 Z3232 63),Z7071,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z744 79),Z4538,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5130,Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R Z5717 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z185,Z3793,(R (R Z7626 u44 44) u108 108),Z185⟩,⟨(R u28 Z972 28),(R Z4748 u120 120),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2029 u111 111),Z5246,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2846 127),(R (R Z5811 u102 102) u120 120),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4044,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z4881,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2181,(R Z5365 u86 86),Z2181,Z2181⟩,⟨(R Z3119 u92 92),(R (R Z6887 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4243 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1496 u95 95),(R Z5009 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2390,(R Z5599 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z7124,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7498 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z785 79),(R Z4592 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1848,Z5152,Z1848,Z1848⟩,⟨Z2671,Z5748,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R (R Z7754 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R Z1019 u88 88),(R Z4781 u120 120),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u40 Z2046 40),Z5275,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2952 113),Z5849,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1331 90),(R Z4918 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5384 u86 86) u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3165 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4288 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R Z5025 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2511 49),(R (R Z5622 u102 102) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z7174 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R (R Z7530 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4638 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5175 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z5766,Z2700,Z2700⟩⟩,⟨⟨Z272,Z3883,Z7804,Z272⟩,⟨(R Z1072 u86 86),Z4828,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2116,(R Z5300 u120 120),Z2116,Z2116⟩,⟨Z3002,(R (R Z6734 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,⟨Z1361,(R Z4941 u86 86),Z1361,Z1361⟩,⟨(R Z2344 u111 111),(R Z5408 u86 86),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3212,(R (R Z7011 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z693,Z4354,Z693,Z693⟩,⟨Z1659,Z5056,Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z5655,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7246,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R (R Z7316 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z720,(R Z4480 u102 102),Z720,Z720⟩,⟨(R Z1760 u102 102),(R Z5093 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2573 113),Z5700,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z172,Z3756,(R (R Z7561 u24 24) u88 88),Z172⟩,⟨Z949,(R Z4722 u120 120),Z949,Z949⟩,⟨Z1941,(R (R Z5205 u86 86) u120 120),Z1941,Z1941⟩,⟨Z2778,(R Z5794 u102 102),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z341 79),Z4012,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4866,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2156,(R Z5350 u86 86),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4212,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z4990,Z1452,Z1452⟩,⟨Z2365,(R Z5477 u102 102),Z2365,Z2365⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7084 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,(R (R Z7410 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4556 u102 102),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R Z5721 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z189,Z3813,(R (R Z7718 u44 44) u108 108),Z189⟩,⟨(R u28 Z979 28),(R Z4752 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u40 Z2034 40),(R Z5259 u102 102),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2852 127),(R (R Z5815 u102 102) u120 120),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,⟨(R u90 Z1265 90),(R Z4898 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2185 u108 108),(R Z5371 u86 86),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6906,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4250,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1502,Z5013,Z1502,Z1502⟩,⟨(R Z2398 u102 102),Z5606,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z7139,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R Z7514 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R Z4602 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5156,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2682,Z5752,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R (R Z7761 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1023,(R Z4787 u86 86),Z1023,Z1023⟩,⟨(R u40 Z2050 40),(R Z5281 u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2958 113),Z5865,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,⟨(R (R u90 Z1335 90) u92 92),Z4924,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2295,(R (R Z5388 u86 86) u102 102),Z2295,Z2295⟩,⟨Z3195,(R (R Z6956 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4298 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z5032,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2525 113),Z5634,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z7197 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7537 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z885 u26 26),Z4656,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z1925 40),Z5186,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2727 113),Z5772,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3895,(R (R Z7833 u44 44) u108 108),(R Z295 u102 102)⟩,⟨Z1082,Z4838,Z1082,Z1082⟩,⟨Z2125,(R Z5307 u120 120),Z2125,Z2125⟩,⟨(R u90 Z3006 90),(R (R Z6750 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z500,(R Z4154 u102 102),Z500,Z500⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4945 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2349,(R Z5414 u86 86),Z2349,Z2349⟩,⟨Z3217,Z7023,Z3217,Z3217⟩⟩,⟨⟨Z697,Z4422,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z5661,Z2541,Z2541⟩,⟨Z3434,(R (R Z7260 u44 44) u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7357 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),Z4496,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R u113 Z2577 113),Z5709,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z176,Z3762,(R (R Z7565 u24 24) u88 88),Z176⟩,⟨Z960,(R Z4735 u86 86),Z960,Z960⟩,⟨Z1977,Z5236,Z1977,Z1977⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z5799 u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨Z1171,(R Z4870 u102 102),Z1171,Z1171⟩,⟨Z2167,(R (R Z5354 u86 86) u102 102),Z2167,Z2167⟩,⟨Z3071,Z6850,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4224,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),Z4995,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2375,(R Z5491 u120 120),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R (R Z7479 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),Z4568,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1824 40),Z5141,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2645,Z5728,Z2645,Z2645⟩⟩,⟨⟨Z193,Z3828,(R (R Z7724 u44 44) u108 108),Z193⟩,⟨Z986,Z4761,Z986,Z986⟩,⟨(R u40 Z2038 40),(R Z5265 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2881 u24 24),(R Z5832 u120 120),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z4904,Z1280,Z1280⟩,⟨Z2189,(R Z5375 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4268 u86 86),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1509,Z5017,Z1509,Z1509⟩,⟨(R u40 Z2468 40),Z5610,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3293 127),Z7148,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R (R Z7520 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u79 Z793 79),(R (R Z4610 u102 102) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5161 u102 102),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2689,(R Z5756 u102 102),Z2689,Z2689⟩⟩,⟨⟨Z249,Z3874,Z7767,Z249⟩,⟨Z1046,(R Z4792 u86 86),Z1046,Z1046⟩,⟨Z2086,Z5288,Z2086,Z2086⟩,⟨(R Z2987 u26 26),Z5871,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4116,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1339 90),Z4929,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2319 u47 47),(R (R Z5394 u86 86) u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3199,Z6984,Z3199,Z3199⟩⟩,⟨⟨Z669,(R Z4306 u86 86),Z669,Z669⟩,⟨(R Z1550 u86 86),(R Z5039 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),Z5639,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7205 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3703,(R (R Z7543 u24 24) u88 88),Z146⟩,⟨(R Z889 u26 26),Z4672,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1929,(R Z5190 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z5781,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3974,Z7839,(R (R Z299 u86 86) u102 102)⟩,⟨Z1086,(R Z4850 u102 102),Z1086,Z1086⟩,⟨Z2134,(R Z5311 u120 120),Z2134,Z2134⟩,⟨(R u90 Z3011 90),(R (R Z6765 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4168,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1393 u95 95),(R Z4951 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2353,Z5447,Z2353,Z2353⟩,⟨Z3222,(R (R Z7030 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z706,(R Z4434 u102 102),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5070 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z5667,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R (R Z7284 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R (R Z7398 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z732 15),(R Z4520 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z5125,Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z5713,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z180,Z3767,Z7584,Z180⟩,⟨Z966,(R Z4742 u102 102),Z966,Z966⟩,⟨(R (R Z2024 u104 104) u111 111),Z5240,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z2814 63),(R Z5807 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z4036,Z380,Z380⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4874 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2171,(R Z5361 u86 86),Z2171,Z2171⟩,⟨(R Z3092 u44 44),Z6870,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z562,Z4234,Z562,Z562⟩,⟨Z1482,Z5002,Z1482,Z1482⟩,⟨Z2381,Z5504,Z2381,Z2381⟩,⟨Z3264,(R (R Z7094 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7490 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z765 15),(R Z4580 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1831 40),Z5147,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2665,Z5736,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7735,(R u1 Z213 1)⟩,⟨Z1006,Z4774,Z1006,Z1006⟩,⟨(R u40 Z2042 40),Z5269,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2940 113),(R Z5836 u120 120),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),Z4911,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2229,(R Z5380 u86 86),Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6944,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4278 u86 86) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,(R Z5021 u102 102),Z1516,Z1516⟩,⟨(R (R Z2503 u108 108) u111 111),Z5615,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨(R u127 Z3300 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4624,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5168,Z1911,Z1911⟩,⟨(R Z2696 u120 120),(R Z5760 u102 102),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z263,Z3879,Z7783,Z263⟩,⟨Z1065,(R (R Z4796 u86 86) u120 120),Z1065,Z1065⟩,⟨Z2110,(R Z5295 u120 120),Z2110,Z2110⟩,⟨Z2992,(R (R Z6717 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z489,(R Z4128 u86 86),Z489,Z489⟩,⟨(R u28 Z1344 28),Z4935,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2338,(R (R Z5400 u86 86) u120 120),Z2338,Z2338⟩,⟨Z3203,(R (R Z6996 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z689,(R Z4336 u102 102),Z689,Z689⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),(R Z5051 u120 120),(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2533 113),Z5649,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R (R Z7211 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z160,Z3716,(R (R Z7553 u24 24) u88 88),Z160⟩,⟨Z917,(R Z4698 u120 120),Z917,Z917⟩,⟨Z1933,(R Z5196 u86 86),Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z5785,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3982,(R (R Z7847 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z1096,Z4857,Z1096,Z1096⟩,⟨Z2142,(R (R Z5324 u86 86) u120 120),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4178 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 Z1402 28),Z4979,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2357,Z5460,Z2357,Z2357⟩,⟨Z3226,(R (R Z7048 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z711,Z4444,Z711,Z711⟩,⟨Z1733,(R Z5078 u86 86),Z1733,Z1733⟩,⟨(R u49 Z2549 49),Z5671,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z7292,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R (R Z7309 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z717,Z4470,Z717,Z717⟩,⟨Z1752,(R (R Z5085 u86 86) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2570 113),Z5692,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z165,Z3733,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z165⟩,⟨Z940,(R Z4712 u120 120),Z940,Z940⟩,⟨(R u40 Z1938 40),(R Z5201 u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2769,(R Z5791 u102 102),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z334 79),Z4002,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1141,Z4863,Z1141,Z1141⟩,⟨Z2153,(R Z5345 u86 86),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4202,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u28 Z1413 28),Z4987,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2362,(R Z5470 u120 120),Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7407 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R Z4544 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,Z5134,Z1814,Z1814⟩,⟨(R u113 Z2623 113),(R Z5718 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z186,Z3794,(R (R Z7692 u44 44) u108 108),Z186⟩,⟨Z973,Z4749,Z973,Z973⟩,⟨(R u40 Z2031 40),(R Z5255 u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z2847 127),(R Z5812 u102 102),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4046,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z4885,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,(R Z5366 u86 86),Z2182,Z2182⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6896 u44 44) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z593,(R Z4244 u120 120),Z593,Z593⟩,⟨(R Z1497 u95 95),Z5010,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2393,Z5601,Z2393,Z2393⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7499 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z786 79),(R Z4594 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,Z5153,Z1854,Z1854⟩,⟨Z2672,Z5749,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z232 65),Z3859,Z7755,(R u65 Z232 65)⟩,⟨(R Z1020 u92 92),Z4782,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u40 Z2047 40),Z5276,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2953 113),(R Z5850 u120 120),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,⟨(R u90 Z1332 90),Z4919,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z5385 u86 86) u102 102),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4294 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),(R (R Z5026 u102 102) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2513 49),(R Z5623 u102 102),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3320,(R (R Z7183 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4640 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),Z5177,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),Z5767,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3884,(R (R Z7810 u44 44) u108 108),Z275⟩,⟨(R Z1074 u86 86),Z4831,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2119,Z5303,Z2119,Z2119⟩,⟨Z3003,Z6738,Z3003,Z3003⟩⟩,⟨⟨(R u90 Z497 90),Z4144,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1381,(R Z4942 u86 86),Z1381,Z1381⟩,⟨(R Z2345 u111 111),(R (R Z5409 u86 86) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3213,Z7012,Z3213,Z3213⟩⟩,⟨⟨Z694,(R Z4358 u120 120),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5057 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z5656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7252 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7317 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z721,Z4488,Z721,Z721⟩,⟨(R Z1761 u102 102),Z5095,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2574 113),(R Z5702 u120 120),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z173,Z3758,(R (R Z7562 u24 24) u88 88),Z173⟩,⟨Z950,(R Z4724 u120 120),Z950,Z950⟩,⟨Z1942,(R Z5206 u86 86),Z1942,Z1942⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z5795 u102 102),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4014 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4867,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2157 u44 44),(R Z5351 u86 86),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3062 127),Z6839,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4214,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,Z4991,Z1465,Z1465⟩,⟨Z2366,(R Z5479 u102 102),Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z7442,(R u1 Z36 1)⟩,⟨Z758,Z4560,Z758,Z758⟩,⟨(R u40 Z1819 40),Z5138,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2634 113),(R (R Z5722 u102 102) u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z190,Z3823,Z7719,Z190⟩,⟨Z980,Z4757,Z980,Z980⟩,⟨(R u40 Z2035 40),Z5260,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2855 u120 120),(R Z5816 u102 102),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z4899,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2186 u108 108),(R Z5372 u86 86),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,(R (R Z6912 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4254 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1503,Z5014,Z1503,Z1503⟩,⟨(R Z2399 u102 102),Z5607,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3273 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R u79 Z790 79),(R Z4604 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1867 u104 104),(R Z5157 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2683,(R Z5753 u102 102),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7762 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1025,(R Z4788 u86 86),Z1025,Z1025⟩,⟨(R u40 Z2053 40),(R (R Z5282 u102 102) u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2961,(R Z5867 u120 120),Z2961,Z2961⟩⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,⟨(R (R u90 Z1336 90) u92 92),Z4926,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2300,(R (R Z5389 u86 86) u102 102),Z2300,Z2300⟩,⟨Z3196,(R (R Z6957 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4300 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),(R Z5033 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2526 113),(R Z5635 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7198,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R (R Z7538 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z886 u26 26),Z4660,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u40 Z1926 40),(R Z5187 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2731 113),Z5773,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3907,(R (R Z7834 u44 44) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1083,(R Z4840 u102 102),Z1083,Z1083⟩,⟨Z2130,Z5308,Z2130,Z2130⟩,⟨(R u90 Z3007 90),Z6754,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4156 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4948 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2350,(R (R Z5415 u86 86) u120 120),Z2350,Z2350⟩,⟨Z3218,(R (R Z7027 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z702,Z4426,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),Z5662,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R (R Z7267 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7365 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z727 15),Z4498,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z5118 u102 102),Z1770,Z1770⟩,⟨Z2593,Z5710,Z2593,Z2593⟩⟩,⟨⟨Z177,Z3763,(R (R Z7566 u24 24) u88 88),Z177⟩,⟨Z961,Z4738,Z961,Z961⟩,⟨(R u40 Z1978 40),Z5237,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z5800 u102 102),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u40 Z357 40),Z4024,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4871 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2168,(R Z5355 u86 86),Z2168,Z2168⟩,⟨(R u28 Z3080 28),(R (R Z6851 u44 44) u108 108),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z555 79),Z4226,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z4998,Z1478,Z1478⟩,⟨Z2377,Z5492,Z2377,Z2377⟩,⟨(R u127 Z3254 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R (R Z7481 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),Z4574,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1825 40),Z5144,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2647,(R Z5729 u120 120),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3829,(R (R Z7725 u44 44) u108 108),Z194⟩,⟨(R u28 Z990 28),Z4764,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u40 Z2039 40),Z5266,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2920 49),Z5833,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z4905 u86 86),Z1287,Z1287⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5377 u86 86),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4270 u86 86),Z618,Z618⟩,⟨Z1510,(R Z5018 u120 120),Z1510,Z1510⟩,⟨(R (R Z2477 u44 44) u47 47),Z5612,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u127 Z3294 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7521 u24 24) u88 88),Z88⟩,⟨(R u79 Z794 79),(R (R Z4612 u102 102) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,(R (R Z5162 u102 102) u120 120),Z1873,Z1873⟩,⟨Z2693,(R Z5757 u102 102),Z2693,Z2693⟩⟩,⟨⟨Z258,Z3875,Z7768,Z258⟩,⟨Z1048,(R Z4793 u86 86),Z1048,Z1048⟩,⟨Z2087,(R Z5289 u120 120),Z2087,Z2087⟩,⟨(R Z2989 u26 26),(R Z5872 u120 120),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4120,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R u90 Z1340 90) u92 92),Z4930,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2326,(R Z5395 u86 86),Z2326,Z2326⟩,⟨Z3200,Z6988,Z3200,Z3200⟩⟩,⟨⟨Z671,(R Z4308 u86 86),Z671,Z671⟩,⟨Z1606,Z5040,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z5643,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z7206 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3706,(R (R Z7544 u24 24) u88 88),Z152⟩,⟨(R u90 Z904 90),Z4680,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1930,Z5192,Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z5782,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3976,(R (R Z7844 u44 44) u108 108),Z300⟩,⟨Z1093,Z4852,Z1093,Z1093⟩,⟨Z2135,(R (R Z5318 u86 86) u102 102),Z2135,Z2135⟩,⟨Z3012,(R (R Z6779 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z505 90),Z4172,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u28 Z1399 28),Z4956,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2354,Z5454,Z2354,Z2354⟩,⟨Z3223,Z7032,Z3223,Z3223⟩⟩,⟨⟨Z708,(R Z4436 u102 102),Z708,Z708⟩,⟨Z1712,Z5071,Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z5668,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7285 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7400 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4524,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1797,Z5127,Z1797,Z1797⟩,⟨(R u49 Z2598 49),(R Z5714 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z181,Z3771,(R (R Z7592 u44 44) u108 108),Z181⟩,⟨Z967,Z4743,Z967,Z967⟩,⟨(R (R Z2025 u104 104) u111 111),Z5243,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z2815 63),(R (R Z5808 u102 102) u120 120),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,(R Z4038 u120 120),Z390,Z390⟩,⟨(R Z1181 u95 95),(R Z4875 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2172,(R Z5362 u86 86),Z2172,Z2172⟩,⟨Z3099,(R (R Z6875 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z565,Z4240,Z565,Z565⟩,⟨Z1491,(R Z5003 u102 102),Z1491,Z1491⟩,⟨Z2384,Z5505,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R (R Z7491 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z4584,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,(R Z5148 u102 102),Z1834,Z1834⟩,⟨Z2666,Z5737,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R (R Z7736 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1012,(R Z4775 u102 102),Z1012,Z1012⟩,⟨(R u40 Z2043 40),Z5270,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2943 113),Z5843,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),(R Z4912 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2230,(R Z5381 u86 86),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4280 u86 86) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1520,(R Z5022 u102 102),Z1520,Z1520⟩,⟨(R (R Z2504 u104 104) u111 111),Z5616,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R Z3316 u120 120),(R (R Z7166 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7527 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5169 u120 120),Z1912,Z1912⟩,⟨Z2697,Z5761,Z2697,Z2697⟩⟩,⟨⟨Z264,Z3880,Z7784,Z264⟩,⟨Z1069,(R Z4797 u86 86),Z1069,Z1069⟩,⟨Z2112,Z5296,Z2112,Z2112⟩,⟨(R u90 Z2995 90),(R (R Z6726 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4132,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u28 Z1349 28),Z4936,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2339,(R Z5402 u86 86),Z2339,Z2339⟩,⟨Z3208,Z6997,Z3208,Z3208⟩⟩,⟨⟨Z690,Z4342,Z690,Z690⟩,⟨(R (R Z1655 u92 92) u95 95),Z5052,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u113 Z2534 113),(R Z5650 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z7212 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3718,(R (R Z7554 u24 24) u88 88),Z161⟩,⟨Z922,(R Z4700 u120 120),Z922,Z922⟩,⟨Z1934,(R Z5197 u86 86),Z1934,Z1934⟩,⟨Z2750,(R Z5786 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z317 15),Z3984,(R (R Z7848 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R Z1098 u24 24),Z4858,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2143,(R Z5326 u86 86),Z2143,Z2143⟩,⟨(R u63 Z3036 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4180 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u28 Z1403 28),Z4980,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2358,(R Z5464 u102 102),Z2358,Z2358⟩,⟨Z3227,Z7049,Z3227,Z3227⟩⟩,⟨⟨Z712,Z4456,Z712,Z712⟩,⟨Z1734,(R (R Z5079 u86 86) u102 102),Z1734,Z1734⟩,⟨(R u49 Z2550 49),(R Z5673 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z7293 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z7310 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z718,Z4474,Z718,Z718⟩,⟨Z1753,(R Z5086 u86 86),Z1753,Z1753⟩,⟨(R u113 Z2571 113),Z5698,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z166,Z3735,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z166⟩,⟨Z941,Z4716,Z941,Z941⟩,⟨(R u40 Z1939 40),(R Z5202 u86 86),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2773,(R Z5792 u102 102),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z335 79),Z4006,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1142,Z4864,Z1142,Z1142⟩,⟨Z2154,(R Z5348 u86 86),Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4206,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1414 28),(R Z4988 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2363,Z5471,Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z7078,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R Z7408 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4548,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R Z5135 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R Z5719 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z187,Z3799,Z7696,Z187⟩,⟨Z974,Z4750,Z974,Z974⟩,⟨(R u40 Z2032 40),Z5256,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2849 127),(R Z5813 u102 102),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4048,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z4886 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2183 u108 108),(R Z5369 u86 86),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6902,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z602,Z4246,Z602,Z602⟩,⟨(R Z1499 u95 95),Z5011,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2395 u102 102),Z5604,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7512 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z787 79),(R Z4596 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1860,(R Z5154 u120 120),Z1860,Z1860⟩,⟨Z2673,(R Z5750 u120 120),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R (R Z7759 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4784 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u40 Z2048 40),(R Z5277 u102 102),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2955 113),(R Z5851 u120 120),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R u90 Z1333 90),Z4920,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z5386 u86 86) u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3177,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4296 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),(R Z5027 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z5628,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R (R Z7188 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R Z7535 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4644,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z5183,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z5769,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3885,(R (R Z7811 u44 44) u108 108),Z284⟩,⟨Z1075,Z4832,Z1075,Z1075⟩,⟨Z2121,(R Z5304 u120 120),Z2121,Z2121⟩,⟨(R u90 Z3004 90),(R (R Z6743 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨Z1382,(R (R Z4943 u86 86) u102 102),Z1382,Z1382⟩,⟨(R Z2347 u111 111),(R (R Z5412 u86 86) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3214,Z7014,Z3214,Z3214⟩⟩,⟨⟨Z695,(R Z4360 u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5060,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),Z5659,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z7255,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z7318 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z722,Z4490,Z722,Z722⟩,⟨Z1762,Z5098,Z1762,Z1762⟩,⟨(R u113 Z2575 113),Z5703,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z174,Z3759,(R (R Z7563 u24 24) u88 88),Z174⟩,⟨Z951,Z4732,Z951,Z951⟩,⟨Z1943,(R Z5207 u86 86),Z1943,Z1943⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z5797 u102 102),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4016 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,(R Z4868 u102 102),Z1167,Z1167⟩,⟨(R Z2159 u44 44),(R Z5352 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4216,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1468 u31 31),Z4992,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2367,Z5481,Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R (R Z7448 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4562,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,(R Z5139 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R Z5723 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z191,Z3826,Z7722,Z191⟩,⟨(R u28 Z984 28),Z4758,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u40 Z2036 40),Z5261,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2860,Z5819,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),(R Z4058 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),(R Z4901 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2187,(R (R Z5373 u86 86) u102 102),Z2187,Z2187⟩,⟨(R u63 Z3127 63),Z6915,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4262 u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1504,Z5015,Z1504,Z1504⟩,⟨(R Z2400 u102 102),(R Z5608 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3274 63),Z7146,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R (R Z7518 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u79 Z791 79),(R Z4606 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1868 u108 108),(R Z5158 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2687,(R Z5754 u102 102),Z2687,Z2687⟩⟩,⟨⟨Z244,Z3868,Z7765,Z244⟩,⟨Z1027,(R Z4789 u86 86),Z1027,Z1027⟩,⟨Z2083,(R Z5283 u102 102),Z2083,Z2083⟩,⟨Z2965,(R Z5869 u120 120),Z2965,Z2965⟩⟩,⟨⟨(R Z480 u26 26),Z4108,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4927,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2301,(R Z5390 u86 86),Z2301,Z2301⟩,⟨Z3197,(R (R Z6958 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4302 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,Z5037,Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z5636,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3697,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z139⟩,⟨Z887,(R Z4664 u120 120),Z887,Z887⟩,⟨(R u40 Z1927 40),Z5188,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2732 113),Z5779,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z3911 u86 86),(R (R Z7835 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1084,Z4848,Z1084,Z1084⟩,⟨Z2131,Z5309,Z2131,Z2131⟩,⟨(R u90 Z3009 90),(R (R Z6759 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4160,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z4949 u86 86) u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2351,(R (R Z5416 u86 86) u120 120),Z2351,Z2351⟩,⟨Z3220,(R (R Z7028 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z704,Z4428,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5663 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R (R Z7278 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z7383 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R Z4502 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,Z5120,Z1788,Z1788⟩,⟨Z2594,Z5711,Z2594,Z2594⟩⟩,⟨⟨Z178,Z3764,Z7582,Z178⟩,⟨Z964,Z4740,Z964,Z964⟩,⟨Z2015,(R Z5238 u102 102),Z2015,Z2015⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z5801 u102 102),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u40 Z366 40),Z4026,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4872 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2169,(R Z5359 u86 86),Z2169,Z2169⟩,⟨(R u28 Z3084 28),Z6853,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u79 Z556 79),Z4228,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z5000,Z1480,Z1480⟩,⟨Z2378,Z5493,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,Z7484,(R u1 Z41 1)⟩,⟨(R u15 Z763 15),Z4576,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z5145 u120 120),Z1828,Z1828⟩,⟨Z2658,Z5734,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R (R Z7726 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z999,Z4766,Z999,Z999⟩,⟨(R u40 Z2040 40),Z5267,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2921 49),Z5834,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1319 90),Z4908,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5378 u86 86),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),Z6933,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4274 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,Z5019,Z1514,Z1514⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5613,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨(R u127 Z3296 127),Z7159,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7522 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z811,(R Z4616 u102 102),Z811,Z811⟩,⟨Z1894,(R Z5163 u102 102),Z1894,Z1894⟩,⟨(R Z2694 u120 120),(R (R Z5758 u102 102) u120 120),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z261,Z3876,(R (R Z7771 u44 44) u108 108),Z261⟩,⟨Z1063,(R Z4794 u86 86),Z1063,Z1063⟩,⟨Z2108,Z5290,Z2108,Z2108⟩,⟨(R Z2990 u26 26),Z6714,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4122,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1341,Z4933,Z1341,Z1341⟩,⟨Z2329,(R Z5398 u86 86),Z2329,Z2329⟩,⟨Z3201,Z6990,Z3201,Z3201⟩⟩,⟨⟨Z676,(R Z4310 u86 86),Z676,Z676⟩,⟨(R (R Z1630 u24 24) u31 31),Z5041,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2531 113),(R Z5647 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z7207 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R (R Z7545 u24 24) u88 88),Z158⟩,⟨(R u90 Z905 90),Z4692,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1931,(R Z5193 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z5783 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R (R Z7845 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1094,Z4855,Z1094,Z1094⟩,⟨Z2136,(R Z5320 u86 86),Z2136,Z2136⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨Z507,Z4174,Z507,Z507⟩,⟨(R u28 Z1400 28),(R Z4957 u102 102),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2355,(R Z5455 u102 102),Z2355,Z2355⟩,⟨Z3224,(R (R Z7039 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z709,Z4440,Z709,Z709⟩,⟨Z1726,Z5072,Z1726,Z1726⟩,⟨(R u49 Z2547 49),(R Z5669 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7286 u44 44) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z7401 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z4526,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z5128,Z1798,Z1798⟩,⟨(R u49 Z2610 49),Z5715,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z182,Z3773,(R (R Z7618 u44 44) u108 108),Z182⟩,⟨Z969,Z4744,Z969,Z969⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5244 u120 120),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z2824 63),(R Z5809 u102 102),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4040 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1235,Z4879,Z1235,Z1235⟩,⟨Z2179,(R Z5363 u86 86),Z2179,Z2179⟩,⟨Z3108,(R (R Z6876 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u28 Z568 28),(R Z4241 u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R Z1494 u95 95),Z5005,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2386,Z5594,Z2386,Z2386⟩,⟨(R u63 Z3266 63),Z7103,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R (R Z7492 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u15 Z767 15),Z4586,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1837 40),Z5149,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2667,Z5743,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R (R Z7743 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4776,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u40 Z2044 40),Z5273,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2946 113),(R Z5844 u120 120),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4086 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),Z4914,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2231,(R (R Z5382 u86 86) u102 102),Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4282 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),(R Z5023 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R Z5618 u102 102),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3317,Z7169,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R (R Z7528 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4634,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,Z5173,Z1913,Z1913⟩,⟨(R Z2698 u120 120),Z5764,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z267,Z3881,(R (R Z7788 u44 44) u108 108),Z267⟩,⟨(R Z1070 u86 86),(R Z4798 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2113,Z5297,Z2113,Z2113⟩,⟨(R u90 Z2998 90),Z6729,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,⟨Z1355,(R Z4939 u86 86),Z1355,Z1355⟩,⟨(R Z2342 u111 111),(R Z5404 u86 86),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3209,Z6999,Z3209,Z3209⟩⟩,⟨⟨Z691,Z4344,Z691,Z691⟩,⟨(R (R Z1656 u88 88) u95 95),Z5053,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2535 113),Z5653,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R (R Z7213 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z162,Z3719,(R (R Z7555 u24 24) u88 88),Z162⟩,⟨Z934,Z4704,Z934,Z934⟩,⟨(R u40 Z1935 40),(R Z5198 u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2753,(R Z5787 u120 120),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),(R Z3986 u86 86),Z7852,(R u15 Z320 15)⟩,⟨(R Z1100 u24 24),(R Z4859 u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2144,(R Z5341 u86 86),Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4184,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u28 Z1404 28),Z4981,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2359,Z5465,Z2359,Z2359⟩,⟨Z3228,(R (R Z7054 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z714,(R Z4458 u120 120),Z714,Z714⟩,⟨Z1735,(R Z5080 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2551 49),(R Z5676 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z7294,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36568 ok36568)
