import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s11654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7785513048) (lf 155653) (lf 155653)) (lf 1135012671898681500) (lf 100059182366744) (lf 122610311200836)) (node (lf 14161191059) (lf 7583899665) (lf 13825065004) (lf 7785185288)) (node (lf 12953329821) (lf 62129722466349) (lf 13690896460) (lf 765693307761541140)) (node (lf 31339638464533) (lf 3490073) (lf 105013293285396) (lf 93462246801446))) (node (node (lf 2483200005) (lf 11953832472922519257092) (lf 13690830872) (lf 122610311331932)) (node (lf 98966516703364) (lf 64327672078421) (lf 864790090139303988) (lf 846753699786424332)) (node (lf 12483674283) (lf 66528305946681) (lf 14362280022) (lf 81369766592532)) (node (lf 135252682399894) (lf 3162419) (lf 122609103093796) (lf 93465736675370))) (node (node (lf 13624254603) (lf 119860459298954) (lf 10469572636) (lf 81371645247496)) (node (lf 14698127515) (lf 66526426865689) (lf 864791192066850870) (lf 846753699786588172)) (node (lf 1433647) (lf 140754468700348) (lf 14965997576) (lf 93462246801444)) (node (lf 103916399648939) (lf 3285391) (lf 120959097602086) (lf 103359999082552))) (node (node (lf 3154255887) (lf 59928551661581) (lf 864791188308672556) (lf 103358120001544)) (node (lf 1319063) (lf 68725718491165) (lf 113262583201856) (lf 945832895347048460)) (node (lf 100067639189650) (lf 8658067577) (lf 1004423672578670604) (lf 7785087012)) (node (lf 68723839311925) (lf 98960543219756) (lf 12818513976) (lf 103361878523964)))) (node (node (node (lf 77978150488493595035746308) (lf 1581247) (lf 360472) (lf 14966227012)) (node (lf 46731190542357) (lf 14363025554) (lf 917548) (lf 7785349128)) (node (lf 417827) (lf 7584211047) (lf 13691191372) (lf 846758097833099284)) (node (lf 64325524299813) (lf 3178789) (lf 105013293449236) (lf 7248216102))) (node (node (lf 1543577607) (lf 14362927238) (lf 14362001432) (lf 76969572139016)) (node (lf 12282159239) (lf 64327403610133) (lf 112162266251316) (lf 76973598867468)) (node (lf 33538124898341) (lf 8255135803) (lf 16912449648) (lf 909808496374530068)) (node (lf 35737953558553) (lf 3350935) (lf 120959097602084) (lf 93466273873962))) (node (node (lf 81000834017446539126980612) (lf 6241755211) (lf 10469900316) (lf 103358119837704)) (node (lf 88521223348365) (lf 121510733439179) (lf 12214730806) (lf 76973599031308)) (node (lf 1581231) (lf 974959) (lf 860268902083624972) (lf 990885382684229668)) (node (lf 9224227823600260169882) (lf 3277173) (lf 105014769418282) (lf 5906137144))) (node (node (lf 1187857) (lf 13758972044) (lf 864793387331960876) (lf 5906038792)) (node (lf 1564827) (lf 121510666272924) (lf 12885819456) (lf 765693303332306964)) (node (lf 33538930286643) (lf 17249050817) (lf 105013292875796) (lf 103361341259812)) (node (lf 68723570810925) (lf 95667175669776) (lf 105015977476156) (lf 115455969345604)))) (node (node (node (lf 1204363) (lf 11806208975238779568160) (lf 98964099989528) (lf 122609103372362)) (node (lf 83418980840616371454885892) (lf 48933972369477) (lf 100067235512366) (lf 666609714423037964)) (node (lf 30239724199943) (lf 7852679251) (lf 119860592590926) (lf 846758098370002964)) (node (lf 103366241173652) (lf 3309861) (lf 12818104356) (lf 93463052222506))) (node (node (lf 9739988966106397196292) (lf 4899528713) (lf 16912449560) (lf 76973061799944)) (node (lf 48929945329673) (lf 64327135043605) (lf 12080513076) (lf 6936741460621285212172)) (node (lf 59927477723179) (lf 68727329366077) (lf 105014769303560) (lf 990873288056700948)) (node (lf 66524816023605) (lf 3195205) (lf 12818743332) (lf 97863783088178))) (node (node (lf 86321394720901) (lf 42336231399437) (lf 95663149137964) (lf 7784923144)) (node (lf 121508719730829) (lf 68725718605909) (lf 12482838586) (lf 846753703544717324)) (node (lf 32439284441139) (lf 2105567) (lf 1004396184787566604) (lf 846774590507466788)) (node (lf 35738222026781) (lf 3449251) (lf 860290894866645042) (lf 115456506216504))) (node (node (lf 10805715085) (lf 5302231113) (lf 918839882200645676) (lf 103358656905224)) (node (lf 1564815) (lf 1827035) (lf 13825065032) (lf 81368424153108)) (node (lf 33538661834789) (lf 3318163) (lf 1004400583371014164) (lf 7248314404)) (node (lf 139101174472891) (lf 113259361976336) (lf 105015977803836) (lf 7785349188)))) (node (node (node (lf 2483101701) (lf 1153027620231151776) (lf 100063611633688) (lf 115461539659858)) (node (lf 85771907383428) (lf 64327135158341) (lf 7084369478396991160372) (lf 666609718449569804)) (node (lf 32438747504683) (lf 68727597867061) (lf 14630469716) (lf 8117414150532183326740)) (node (lf 31339772796967) (lf 3375405) (lf 122607492284452) (lf 846770194340085802))) (node (node (lf 2885787659) (lf 5973286921) (lf 6715425576528734748700) (lf 846758097832804360)) (node (lf 3959660571) (lf 48934106505241) (lf 837769591886659638) (lf 765688910251900940)) (node (lf 59926403915789) (lf 140754468946108) (lf 12818350088) (lf 81371645968404)) (node (lf 33539064487979) (lf 3318163) (lf 12818251814) (lf 97864320057394))) (node (node (lf 7526974222789667537028) (lf 5167947789) (lf 98960878764076) (lf 93464394285064)) (node (lf 8117414157133615939724) (lf 68725718605853) (lf 12483166266) (lf 76973062258700)) (node (lf 92487031319405306755432466) (lf 2056383) (lf 122604942295052) (lf 103358120001572)) (node (lf 33539064438813) (lf 3416479) (lf 12818350136) (lf 103361341325372))) (node (node (lf 5570207763) (lf 7583948817) (lf 589868) (lf 108856349327368)) (node (lf 4362346525) (lf 13060808272824844697634) (lf 917576) (lf 81371645378580)) (node (lf 64324987412501) (lf 3293453) (lf 122605479165972) (lf 7248478244)) (node (lf 139101174472861) (lf 9664659472) (lf 115461539381316) (lf 115455969394770))))) (node (node (node (node (lf 90119) (lf 532543) (lf 102258474057752) (lf 12818677828)) (node (lf 12013756563) (lf 50033618231379) (lf 688172) (lf 108857557303304)) (node (lf 303139) (lf 13429734148749316948012) (lf 117661435084876) (lf 801722101290909716)) (node (lf 64325255864357) (lf 3440925) (lf 122605479329812) (lf 93463052107814))) (node (node (lf 4630683653) (lf 11953868501719538221060) (lf 13825064984) (lf 120959097798748)) (node (lf 5838675991) (lf 51133264076821) (lf 105565196386356) (lf 76970377641996)) (node (lf 11678343306) (lf 13872528070710259515448) (lf 138552827412566) (lf 990873288056537108)) (node (lf 35737953558581) (lf 3277113) (lf 115461539381284) (lf 93466273546282))) (node (node (lf 13624500363) (lf 119860593516682) (lf 112160655638556) (lf 93461307228168)) (node (lf 1286173) (lf 66526426767385) (lf 12214403126) (lf 76970377805836)) (node (lf 11142328850567594852366) (lf 1056891) (lf 122610311200776) (lf 846770192460890148)) (node (lf 103916399648923) (lf 3441009) (lf 12818677798) (lf 103361341259832))) (node (node (lf 5301739535) (lf 59929625468941) (lf 100061195714604) (lf 4563861512)) (node (lf 1564833) (lf 139103053766813) (lf 12885590080) (lf 76973062422540)) (node (lf 102266662445202) (lf 8658067569) (lf 122604942622732) (lf 103358656905252)) (node (lf 35738221912093) (lf 9663873040) (lf 14965997624) (lf 108857557303364)))) (node (node (node (lf 1138821) (lf 1564859) (lf 8053424152) (lf 122608834773062)) (node (lf 46732801155093) (lf 14631461010) (lf 983084) (lf 7785512968)) (node (lf 1315075282931302404) (lf 7584210991) (lf 138552156323916) (lf 81368424316948)) (node (lf 64325524299797) (lf 3195173) (lf 122605479493652) (lf 7248314406))) (node (node (lf 2617319431) (lf 4899528773) (lf 14630469656) (lf 846753699786227720)) (node (lf 14429642887) (lf 64327672045637) (lf 113261777895476) (lf 76969572352012)) (node (lf 24741897609229) (lf 16980598971) (lf 105012755791880) (lf 945837291514511380)) (node (lf 66524816023607) (lf 3408193) (lf 122610311200804) (lf 846774590507515954))) (node (node (lf 86321394720907) (lf 7315497035) (lf 138548935098396) (lf 4563697672)) (node (lf 103914386137229) (lf 9224371956933029609626) (lf 12214796342) (lf 846753700323491852)) (node (lf 1433745) (lf 2105595) (lf 105012755988492) (lf 93465736462372)) (node (lf 1548349) (lf 3309941) (lf 105014769516586) (lf 7248314424))) (node (node (lf 1140957193) (lf 14765629580) (lf 918836583665713196) (lf 120952453529608)) (node (lf 1826971) (lf 138553297944732) (lf 12885884992) (lf 801722100888141844)) (node (lf 31339638579237) (lf 3162371) (lf 860280997248581652) (lf 103361878130724)) (node (lf 68723570745373) (lf 98965710602256) (lf 945860937725395004) (lf 115456506216516)))) (node (node (node (lf 80273610948740) (lf 11806492703664705601568) (lf 864791188308672536) (lf 122609103437898)) (node (lf 99516339626131) (lf 64327403610195) (lf 11677532206) (lf 666609715228344332)) (node (lf 10847144907794593103878) (lf 7852679219) (lf 13825343566) (lf 7453331363877431509012)) (node (lf 12617949362) (lf 3326245) (lf 105014769303588) (lf 93464394399786))) (node (node (lf 9740205138888510980100) (lf 5973286981) (lf 810733698323677212) (lf 76973598670856)) (node (lf 48932092846101) (lf 1108007568553951382) (lf 12080578612) (lf 765688907030675468)) (node (lf 59926403964941) (lf 114852675792889672658419772) (lf 105015306240008) (lf 81371108933652)) (node (lf 66524279119897) (lf 3227973) (lf 14966226980) (lf 97864319959090))) (node (node (lf 112709673787525) (lf 59929625469003) (lf 819754091852234796) (lf 93462246801416)) (node (lf 6936696433977169445004) (lf 51133398294557) (lf 9298077849736501100602) (lf 909804095509397516)) (node (lf 32439284424723) (lf 2105535) (lf 860285394758287372) (lf 97861098684452)) (node (lf 68723839311931) (lf 3187075) (lf 105015306387506) (lf 7248478264))) (node (node (lf 87970662170764) (lf 7583948877) (lf 12885426220) (lf 103359999082504)) (node (lf 1826959) (lf 1827031) (lf 688200) (lf 945837291111481364)) (node (lf 64325524299827) (lf 3211529) (lf 105013293023252) (lf 7785185316)) (node (lf 139100906021021) (lf 9664364560) (lf 105015977869372) (lf 120954064437316)))) (node (node (node (lf 4630585349) (lf 565315) (lf 12885426200) (lf 122609640308818)) (node (lf 98966516703378) (lf 46734814781461) (lf 819754096281436212) (lf 765688905285795852)) (node (lf 32438747488267) (lf 13724918087124272185396) (lf 917588) (lf 846758101054357524)) (node (lf 65424633258023) (lf 3391789) (lf 12818251812) (lf 8117414162626811232298))) (node (node (lf 5033271307) (lf 50033081278475) (lf 6862999529118679597084) (lf 81368424022024)) (node (lf 6107144219) (lf 66526426882073) (lf 9297996782744185028662) (lf 801717703244398604)) (node (lf 59927477723149) (lf 1153060609606779068) (lf 14965833736) (lf 3758407716)) (node (lf 32439015923739) (lf 3514795) (lf 12818350118) (lf 909824989048946738))) (node (node (lf 918820095555379338) (lf 7315496973) (lf 98961684070444) (lf 93465736462344)) (node (lf 270351) (lf 68725718556749) (lf 12885491776) (lf 76973599129612)) (node (lf 100617462112403) (lf 2023663) (lf 1004413776973873164) (lf 4563861540)) (node (lf 68723570860077) (lf 3441021) (lf 111063492804664) (lf 103361341489212))) (node (node (lf 10134659219) (lf 7583932489) (lf 8053653548) (lf 115454224400392)) (node (lf 4362346521) (lf 7315742795) (lf 983112) (lf 846758097832951828)) (node (lf 33538930286629) (lf 3490065) (lf 1004413777510744084) (lf 7785349156)) (node (lf 139100905971869) (lf 138548129792016) (lf 122609640030276) (lf 115456506265682))))) (node (node (node (node (lf 155655) (lf 516155) (lf 105557411594264) (lf 14966161476)) (node (lf 14161436819) (lf 14631485651) (lf 14362001452) (lf 115456506216456)) (node (lf 319523) (lf 13429788191944845393964) (lf 119860458373196) (lf 6936777493816350752788)) (node (lf 64325255864341) (lf 3490077) (lf 990896931314827284) (lf 97864319909926))) (node (node (lf 4630814725) (lf 11953868503918561476612) (lf 688152) (lf 122610311397468)) (node (lf 12282159251) (lf 64327403610181) (lf 864790092555223092) (lf 76971719819276)) (node (lf 12483649674) (lf 13872528070710259286072) (lf 138553095848026) (lf 81371108769812)) (node (lf 31339772813337) (lf 3359035) (lf 122609640030244) (lf 93465736839210))) (node (node (lf 1155085) (lf 1679437) (lf 10469670940) (lf 97859890610184)) (node (lf 85837127663781805736280076) (lf 51133398278219) (lf 113261912113206) (lf 76971719983116)) (node (lf 11745452175) (lf 1007735) (lf 12818677768) (lf 93463052107812)) (node (lf 7010609527555859234970) (lf 3457393) (lf 12818743334) (lf 103361878130744))) (node (node (lf 13892722831) (lf 121509793849485) (lf 12214255660) (lf 111055640920072)) (node (lf 1826977) (lf 139103053652125) (lf 105561170018368) (lf 76973599293452)) (node (lf 102266796662930) (lf 8658034801) (lf 105013292859412) (lf 103359999082532)) (node (lf 68723839311917) (lf 85771570872336) (lf 12818677816) (lf 111057922768964)))) (node (node (node (lf 1204357) (lf 1564855) (lf 819754091852234776) (lf 1004423676470984774)) (node (lf 83417800140907063963435012) (lf 119861130453138) (lf 16912449580) (lf 666609713080860684)) (node (lf 1315079680977813508) (lf 16040714415) (lf 13825114190) (lf 81371108671508)) (node (lf 64324987297813) (lf 3227941) (lf 105013293514772) (lf 801734196724121642))) (node (node (lf 13355835527) (lf 40136939708425) (lf 917528) (lf 76970377445384)) (node (lf 14429905047) (lf 51132995510293) (lf 12080283700) (lf 76970377658380)) (node (lf 59926403964965) (lf 2072701) (lf 105013292728328) (lf 945837292856688660)) (node (lf 66524279136281) (lf 3473729) (lf 12818677796) (lf 97861098733618))) (node (node (lf 112709673787531) (lf 5167996941) (lf 810743593928343596) (lf 5905874952)) (node (lf 121506572181645) (lf 1810525) (lf 7527136375461634375738) (lf 846753701665669132)) (node (lf 1581201) (lf 2105591) (lf 122604942032908) (lf 93466273333284)) (node (lf 35738222026805) (lf 3252619) (lf 1004423674591936554) (lf 7785185336))) (node (node (lf 10035172900632860393480) (lf 1071978770998050958) (lf 102260219002924) (lf 7248216072)) (node (lf 1237135) (lf 138553297830044) (lf 138551351017536) (lf 81367618846740)) (node (lf 31339638579221) (lf 3195139) (lf 1004396185324437524) (lf 115454224400420)) (node (lf 106115557187765) (lf 9664266256) (lf 1004418178241675324) (lf 120952453791812)))) (node (node (node (lf 872488965) (lf 11806492703664705568800) (lf 100061195714584) (lf 122609640079442)) (node (lf 99516339626117) (lf 48933972369429) (lf 11677859886) (lf 7748299120674179547148)) (node (lf 10847144912192639614982) (lf 68727597867123) (lf 13825409102) (lf 7748479269057321205780)) (node (lf 12148162708) (lf 3162407) (lf 122606955348004) (lf 93465736577066))) (node (node (lf 9740205143286557491204) (lf 4899512329) (lf 837755296490553372) (lf 81366276538376)) (node (lf 48932092846089) (lf 48934106603545) (lf 138550545711156) (lf 765688908372852748)) (node (lf 33538124849165) (lf 114852675792889672658288700) (lf 12818251784) (lf 81371645804564)) (node (lf 66524816023577) (lf 3293509) (lf 105014769303590) (lf 846774594265645106))) (node (node (lf 112710479126669) (lf 6241755205) (lf 837768490630152236) (lf 846770192460890120)) (node (lf 8117288054694580748428) (lf 68725718605901) (lf 113262180548666) (lf 945832893065232396)) (node (lf 92487031319406406334308386) (lf 2056439) (lf 105012756152332) (lf 97863783039012)) (node (lf 33539064504365) (lf 3219847) (lf 105015306780722) (lf 7785349176))) (node (node (lf 1204243) (lf 7583948873) (lf 105561169854508) (lf 103361341259784)) (node (lf 8191210140627507527822) (lf 1827023) (lf 14362001480) (lf 81369766330388)) (node (lf 29140480991253) (lf 3293449) (lf 860290892853379092) (lf 115454627168292)) (node (lf 106115557138589) (lf 119856431841296) (lf 111063492804676) (lf 7785513028)))) (node (node (node (lf 2483134469) (lf 614467) (lf 105561169854488) (lf 14966161496)) (node (lf 98966046916740) (lf 64327135158293) (lf 7084387492795500675124) (lf 801717702841630732)) (node (lf 90068884478223274941366282) (lf 13724936101522781667380) (lf 983124) (lf 846758101591228436)) (node (lf 104465887019158) (lf 3457325) (lf 105015977410596) (lf 846770195682263082))) (node (node (lf 9597722763) (lf 120410416455883) (lf 7084360458003596869660) (lf 945837291111350280)) (node (lf 6107389979) (lf 66526426865737) (lf 864791189650931766) (lf 801717704049704972)) (node (lf 11068532865973856059428) (lf 1153060609606779068) (lf 122608834625544) (lf 5905891364)) (node (lf 94905178124558541550665754) (lf 3162467) (lf 111063492804646) (lf 990889782341763122))) (node (node (lf 918820095354028164) (lf 59929625468997) (lf 12080021548) (lf 97860293378056)) (node (lf 86441664369572614215221262) (lf 51132995575837) (lf 112163071557696) (lf 909804097791148044)) (node (lf 837769598330101906) (lf 2023647) (lf 945860934504169484) (lf 5906038820)) (node (lf 35738221977645) (lf 3473789) (lf 115461539381304) (lf 103361878360124))) (node (node (lf 10403094675) (lf 5167980561) (lf 13690830892) (lf 5906137096)) (node (lf 4362346513) (lf 7315742763) (lf 16912449608) (lf 81371645394964)) (node (lf 33538930286613) (lf 3277077) (lf 945860935041040404) (lf 120953527566372)) (node (lf 864795044787683484) (lf 10469212184) (lf 12818513988) (lf 115456506429522))))) (node (node (node (node (lf 548871) (lf 516143) (lf 4832198680) (lf 12818743364)) (node (lf 46732801122323) (lf 119861130453138) (lf 14630469676) (lf 7248478216)) (node (lf 352291) (lf 7584211051) (lf 13691125836) (lf 801722105317441556)) (node (lf 33538661720085) (lf 3490079) (lf 1004423673115541524) (lf 4563861542))) (node (node (lf 10000375941) (lf 14362984647) (lf 8053751832) (lf 76968229961736)) (node (lf 14429642899) (lf 48933972254741) (lf 12080185396) (lf 76973061996556)) (node (lf 102266259726474) (lf 8389615675) (lf 983152) (lf 81371645640724)) (node (lf 66524279136309) (lf 3391803) (lf 14965997604) (lf 990885383758381098))) (node (node (lf 24740957921293) (lf 5167996997) (lf 119857237147676) (lf 3758391304)) (node (lf 86322065875085) (lf 51133398212635) (lf 100063611879478) (lf 76973062160396)) (node (lf 1071961176664260750) (lf 1007727) (lf 12818743304) (lf 93464394285092)) (node (lf 9224227824150619963546) (lf 3482023) (lf 860285396771553322) (lf 115454224400440))) (node (node (lf 13892968591) (lf 14765629642) (lf 100063611633708) (lf 115454224302088)) (node (lf 1269903) (lf 138553297944780) (lf 119859653066816) (lf 76973599457292)) (node (lf 1482805) (lf 8657969217) (lf 122605478903828) (lf 990895278289027108)) (node (lf 68723839311901) (lf 9664036880) (lf 12818743352) (lf 115454627168324)))) (node (node (node (lf 1138823) (lf 1564847) (lf 864790088797028376) (lf 1004423676739420234)) (node (lf 83418980840614172431630340) (lf 51133264076883) (lf 819750795330633774) (lf 6272559594774731063308)) (node (lf 10773132750418740527108) (lf 1657395039200723052) (lf 117661569302606) (lf 81371645542420)) (node (lf 103915996995733) (lf 3260709) (lf 122605479559188) (lf 846770192461004842))) (node (node (lf 13355901063) (lf 5973286983) (lf 983064) (lf 76971719622664)) (node (lf 31337759285257) (lf 64327672045589) (lf 119858847760436) (lf 765688906225369100)) (node (lf 33538124898317) (lf 68727329366109) (lf 12818104328) (lf 945837293393559572)) (node (lf 35737953542169) (lf 3506497) (lf 14966161444) (lf 97862440910898))) (node (node (lf 112710479093899) (lf 59928551710789) (lf 819750793317302316) (lf 7248052232)) (node (lf 121508719730837) (lf 51133398294605) (lf 9298023806540972556346) (lf 846753703007846412)) (node (lf 12886327440) (lf 2105583) (lf 105012756004876) (lf 97860293378084)) (node (lf 35738222026797) (lf 3424633) (lf 122606955888682) (lf 115454627168312))) (node (node (lf 9731956877) (lf 1071978770998018190) (lf 1135009369000722476) (lf 7785086984)) (node (lf 1826967) (lf 1826911) (lf 13690830920) (lf 846758097832935444)) (node (lf 64325255864371) (lf 3293443) (lf 860285395295158292) (lf 5906137124)) (node (lf 106115557187741) (lf 112159850332176) (lf 1004423675799896124) (lf 7248478276)))) (node (node (node (lf 1409359877) (lf 12953559201) (lf 12214255640) (lf 122609640243282)) (node (lf 810733704834072708) (lf 64327672045651) (lf 6863008549512073887796) (lf 666609717912698892)) (node (lf 1400875) (lf 68727597867093) (lf 138552290541646) (lf 846758099712180244)) (node (lf 12617949332) (lf 3162411) (lf 105015306240036) (lf 93466273447978))) (node (node (lf 1138699) (lf 48933166948361) (lf 10469343260) (lf 81367618715656)) (node (lf 84628054252200188107210772) (lf 66526426882121) (lf 7084387493895012302902) (lf 765688909715030028)) (node (lf 59927477723173) (lf 140754468946140) (lf 105015977410568) (lf 990873289667346452)) (node (lf 11511308765289750364184) (lf 3342661) (lf 105015306240038) (lf 97863783186482))) (node (node (lf 702640716170477700) (lf 7315497029) (lf 864790088797028396) (lf 93463052107784)) (node (lf 8117414157133615939732) (lf 51133398229021) (lf 12482936890) (lf 76971720081420)) (node (lf 92487031301390908245950482) (lf 2056415) (lf 105012756250636) (lf 97864319909924)) (node (lf 68723570860085) (lf 3375485) (lf 122607492825138) (lf 7785513016))) (node (node (lf 3422724115) (lf 5302198289) (lf 1135012667535654956) (lf 103361878130696)) (node (lf 2214830105) (lf 942183) (lf 14630469704) (lf 81371108507668)) (node (lf 64324987412517) (lf 3326217) (lf 105013293121556) (lf 115456506216484)) (node (lf 139101174472885) (lf 9664593936) (lf 122609103093828) (lf 108859436499014)))) (node (node (node (lf 4630618117) (lf 680003) (lf 589848) (lf 14966227032)) (node (lf 810733704834072708) (lf 51133264076869) (lf 837768492375031860) (lf 76969572335628)) (node (lf 102266259726474) (lf 16577650871) (lf 16912449620) (lf 945837291111743508)) (node (lf 1107989974220161174) (lf 3359023) (lf 12818350116) (lf 93464394498090))) (node (node (lf 11476770955) (lf 981897982156300426) (lf 105563585773596) (lf 81369766199304)) (node (lf 12550643867) (lf 48933972287513) (lf 105565330604086) (lf 801717707270930444)) (node (lf 11068532865973856059404) (lf 139104999932092) (lf 115461539381256) (lf 801734195516096548)) (node (lf 94905178124558541550600218) (lf 3244397) (lf 115461539381286) (lf 103358656905272))) (node (node (lf 918820095555379332) (lf 51132458639373) (lf 837769590141796396) (lf 97864319909896)) (node (lf 1319067) (lf 68725718556701) (lf 9298077853035035983936) (lf 945832893468000268)) (node (lf 102266796671155) (lf 1958079) (lf 1004418175020449804) (lf 7248216100)) (node (lf 35738221977629) (lf 3383707) (lf 122609640030264) (lf 990895279363031100))) (node (node (lf 12013707411) (lf 7583932433) (lf 1135019264605519916) (lf 7248314376)) (node (lf 10805813393) (lf 68727060930605) (lf 113263388508236) (lf 765693304271880212)) (node (lf 64325524332597) (lf 3293461) (lf 1004418175557320724) (lf 7785512996)) (node (lf 1135012671898730652) (lf 98959536521240) (lf 14965997636) (lf 120954064437336))))))
set_option maxRecDepth 524288 in
private def p11654 : Prog := (q (q (ReplayFast.packedGroup 6 0x57a1bac573100615f401283750aea05ec086838f070e163414c8311100e16221bac8030afa00942c685bd053204341c883b5044a09142c4805b04ba03442c240318bea164440180310a5a15f2018c1a50a6a01a42fa8025030204341c8838f06fe0dd41c380310a7e06940128069030204341c883750062151a01dc07500751776008805c8a7f200c158853f00f20c44047831b041a08242dac1ad036a12f229ac5f50b2201a44018573034a177429a829b0b6914b62c6829900d2069429685b5805608d42da45f58b2215dc3a480690bea00840d285d9021a0e441ba8539006300ac05780308beb06343034331853a0c4419845c5846a151a2e1c02b0069170614c85dc802b0de400a45bd830606342b945bb821a0f1c11045b98196017201dc20b041a059201cc0390076172c09385f48b6b006c111839f00651646105820d0ad301fc0b2454f804202bc0cf43df87be0432297c3b50445012601c8048824f082c1078043024d0dae1b58389021910a60bb810c87170e2c01a400980120e420d2c5bb034a170412a85b887930f2411241a58b2206940b384290b7600940878391076a14bc2dd85c30b6a15a412c82470a9e16f401380cd0779170e2dd82450b7310a42c881a502ce00940878391076a14be11082350a5d0bb619682ec8b6f02d401a45b58b6a171415885ba8b6b14bc2c880210b6e06940b385b90852164401081a502ce043a214c591085216d409685c28b7f03440ff45b987220dfc04780af0b7110a62c887e7085116de03c80770b7e16dc401c20b041a1fae04281648fcf082c107811e8f27032c0fe4751819a200a08fc03f023d1d261078209029d06961068209034a16e2290c20b041a057a278c387071d10a62e181390a9d103627c84f104f20fb206cc05501fe036215cc0190306067e01a838b0219056e052801302b6067a0dec03f03790ade15c842f083e0adc21442b98572103429046c5891611e416184088d6b082c05f80f48cd306a421743c184da019c186840f028d0e961d283aa873b04040fc841081b70c2c0e78119027e0e641ce80f1075a050c06d83c0894b01fc0ae441d804e015a1d8c0ff07610e1602181228427084c0628385075d0f7e1e38222837f04640df43d987820eb41e9c3a7061d0f2608683c787260eda02cc02700b10b2e35a81390f49030606082ca81cf039c03943c5847a09b21e0c36704250ef6020805c87030e041d742eb84d609a411e82ea8777009c20e43b980321b121d4c3d109490ca610d8328842b04cc405420780461e4a0acc2030429050e1038142823b041c08e4115820a0452089c10502250436081810c821f040c0874109821205620aac10902a9084610182108443086c11042258436089206ec3bb01b90e161dd838486f70eec1bd438187760e021c9c3a907250dde1d4837680130ee4004437987720de21d3c3c707890e761e3839c874b0f641d3439b87b20e6a1d1c3df07490e1e1e083c886df0f041d142f987a60be21b5c3d306d50be61de82f881bb0e1c06e400986de00221b6c36d00110dae1b58008840b040c33441bf840a06fa27fc27b09fd104610484108e57086c3a440bd840a02f20a3c20f028d09be17a826e834308340d041c9841607220e2c20b03890676106819c833f08340cf421984120862165c2f105950ace17982b28e3f08343a840cf819e026a27ac223076a0f2a260c37f0795088e10d822287a30f4414982a9054a1c7a1e8c3d1053a0a6439043d18e560ac43f343cf87a20f3a252c7270fe20a543f54289810a0a2224dc02709810a1617882f30509055e084815688230da410c437587720dd20e3c20b038d103e0218124881b0b0c27a42b985760ae427d41a5834a10342078499036a126a207c1a9035a1292206c1a5082210340d5840e876b0ee41da437f87720dfa405c039002902c605a80b10e150e861e983a087630194039428d810a0a321cfc37307610ca600d8220847f010411f40f187be0e7a02fc0e301e201ca02dc05b0016017a136c2f500ce09b20dec0270832004a05ec329017a06f23e9c08502c11e4e0bc82b100ee0242362c10b07ab00cc1c5c38b06e70f541b9437186e21b12334c189026e043a1b8c7c90fa6095c1c88371076a1f2410d875d004a19a2362c7c90eba009408187d50fa6042c086812d0d8a1e4a404c0270196025a00ac01504b601ac0244805865e0abc18e430385fa04cc18143cd87660efe1e683be8f2704dc0bb88050f25201e0c4833186620c72402c1250f8207043d746698cd208823dac3b506e21eae1c8810a8ea30c7c056819e8cd308d433446c5825a04e43c9803f0d891d2601182b104490df614e807901210ace18f80ad056502861c783c106f9026e050800d0135130601f805684a70bec1298304883b025c008841900e2015a20cc07d00f603d2136c30d04d90d060988748867f0cfc1a5834088270bd4136439787a60e5a1cac3d3072902ae040809e814f029c0558012814b02a405280128427080c10941a5883206940d981a70825069620c84c1034a107220cc1b1034606bc20c410b8206042a0b9c1730f561d443b5816b0f6905ce0b9817f02d205ec3ab475182de060c3a847ab8f5605ce402817303121d3a402c76102e21eca3d5c7590f5605dc3e244ff84ea13fa139c27b04e613c2401c027013d) (q (ReplayFast.packedGroup 6 0xa943fe441790020a643fc440d804218ea1fec653025a191a07cc791025a1d6a07bc0f901ed09ce0da842084e309cc27c850704e2144a1b3c6cf0f3a04ac3b441ab835610340da84168133026420f8425057a10ba0acc36702b10f6626481a9085909ce27f827309dd03b6274848f09b5038627484dd04f6136a029c36707b10136026805301490126095804880e70384076807281f303ec07c83fc881b06ac265428b8a4e145413a84fa810b021414542c1845a1fda04cc09905860b04279440581c2068215fc41f04ea108a0adc40d02b5077e20f81b509f503de20d80f7087d026628e82bf09f50046013805d002202620e8c1af096507360e6843303a211520e6c1df039a10d21ffc72d05221c921c0c02701310cd618b833483630e040da81b107fd0e0620281b308ad079e0f3843682c707c40fb816286e713e4161852686db0dcc1b640b7870202da24bc0250449123e13a84e0857709d424040ad815a06820ddc0250375070e15d848a8107020c0e141bb8f6a0fda024c01d0376012223bc18d0562055a238c75b046a191a237c46f047208cc325446f8c9a08d43b74467805600ca0e1c1c302c5069e0d38467034611d215dc2bb090911861278328812f009c04b4017802e192a0d3c1a7036211820b0c07f02c10346068805a812f032c04b80578022015a019c01b006607861cf832883af075c0f081cd08dd075e23481d708ed027e066809e88db11fc23581d308e107f614e81fc823705dc08d44638302153a1fac2a507e9084e00f8212881b02a40d042fb85ba0bea093c025024d0fde012822087eb08dc111416582d605921f7c3ef09ed0fc613e840c87df0fd413b851085c706040c28650845708ac11a82310fc508ae341822b0cf909f613e82770502144a13ec3f104ea0fda016c02d01e9090612083f704f60fba120c28104fa141a05bc0fb016d010e02182e505c609020abc02502ad049601f81248433040410c445b85520a9c30441ab835619a2228c18d02f2166221cc0cb0935105615782a30c3d0f7e065841c8797032c04d409d804e02721d0c02507bd048e01f81228707091c307419f803200ac0cf424385e20bd4020824286ff1544143855a86fb1844162861686eb0044005809885b30b6428c436b85061432195c02b07710c9609c812b0b9d0c6e07385fa85f70bc4169850485ef007408541fd862207f41be4157844a0f1c0ab428785e20bd4021824284370bcc178828c81570094055421384be0892103c07f013907f6260831c81cf0bcc1788081050d037e06f80e683770de43d5419b8382103a0c8c1c1024905a6195833882af00940874127803a0064316409f804e177404f4115822a0432047c025021901de03b808f0bf9046e189810d02ae04561d083888213174c0d2809183321762047c0310ba6023c2bb82a90c0d023e2bb81a5041a17640cc811480ef024401d8031034a009404785530a9205d403b81090aa904560598414821306640868389072a0e840ab82f7022a00ac295408f811e042415682ab0b19042604781090562188c068820b041206540fe41098b1a0a942c040c581f2084a047c7e7018a15ac3f385c70b9201dc0ba8025021a0e441bf808f015e14c2062c025018a15bc2ea818d021a0e4429780e3846a14ca062c11b02d2072c06281a501c606642f340c5804a0694086831300ee0e241c8838f07420dfc1da838702ae0424103808f0446089418e831b0332066c0dd80f705860b841b080c5064a0f3c1c1411b82d2046c09685888237038c0d2820b041e11b422881530236049a0b4c17702ea1632093c02504360414088836a81c7082c106820f0972123c08c846281a7009408540ab8f6a0892048c03b006202442e885e90aea00940ba810d07220ed42f880ab04ae0892055c575056217ca048c03b0062038c07480910aa6034c0b88191034a057c0cc8554812300ec01880ab032202440948126812300c42e9817104161f9c04885ca82cb06640db41278fce172a055c191041602ac093856f02e2127c0dc8168824f082c1048187093e12840e7845a815702ac2b782b10ba902ae0d2820b041a08240b880ab024e06640b24127804a082c10481270bca04dc17d824f021e0e341df830508aa074c22b41278b92049c2ed41698fce15aa055c171041604a4048c1b908a900ee018859f0b36152c04881690156082c10483750aca0ab401d43758416082406581fe82d302ac2cb81a50332082c10682090b3a1f9c2c981b9096e12ec0f2845e8157165c055859d032605a40d28199041608341048165892e12640e78452815705942d180ab03f60654198c02701020262055c1650b46082c10480ab0b5203440fe40ab855a159401380aa82cb0a642d8415f8416083410484970932074421c40ab819602aa048c597034a06641068209012212f40da84c6812306940cc820d082900c601885b1006216b401888030b460c442a5852102ce167c14c85910aca082c1068165001a01d40088091063a0cb41048331100a057a048c02305320f2c1bf83b501221cac061824500b9057e2ce803b8b7e16a2018c8030b2217d40128031007615742a48079053615540af810d07220dfc04780af0a5500ee1ba880300760a6c15886188077009401d815f021a0e441bf83b501220894061824500b5057e105820d02ce) (ReplayFast.packedGroup 6 0x8fe0d1858f0542160a0fec1a301860bcc15b861f0b06059c17982f1032a169c14680210c2a07f4197861c83470bc40d1851901ae032c06c80e7047d07ee166835706a20cda0d1c1a3051e0a5c30f41a381ce186c150861481b3035c241828305a2068c06c81fb0919068e05182cd01ca03ac17a80d500aa0f9c24082790911036606b80ef06ba039c16081f901b2117423985df0346068423242c189060a0c168848c85070bc424340d985e60bc424284870506120a06bc2d7059a039407580d701ce028c06c835105f617b4160830b09060c9428f42c186a20bc4243852503d2079416084ae86170bd4168851707f609dc27e42fb85e60bc417a82fb0a220dac28742fb85ae03ac16680a301b20bec18583f2864b076c0f284d70682138a17dc2fb05e20bd416883ee85f70bcc17885230a4a0a0c28f42d7859a0d5c1a8833c847f0b5c11f8287064a16bc0998594847f0df409c823e85af158c2a6855f025a0b141bf423f8b420b142d2411181ce086c08840a3814608fc17880fb85f61412051c2d7059a08fc1e8835706a211f426e80a3095207ec19d40a3884203ec179850303ba028c28043d1847e0bc4282839d05f7142c168850084c706342d0425f8c3606342d242498492163c2b381770ae1092622885d702ea16ca11fc23f049209542fb423f85e20bd411f825f0c0a098c2ac425f84ba097c2b142d785e20b5c2228443059e111a16bc2f105f60b5c28043478dce04ac3d4430b84f2146a0a8c025053205420dfc2790961014e18580528287050c1a381be87931a7c36481770d750ea60c6870287171cfc0998754856b04cc3bf402d805e00b20d7c0250716023a05bc687046a1fba051c08b035e0ad405180b704210e96247873a85af0b7416b438380ca104a0acc0fd02b10db611a83d480b303340208058860b0f441d484b7060908ae1158233047208bc33c436985a60b7c292435587fa19b21a0c1ef0431078600d81e0806b0db401a416382c610420dcc1b9054a0a443e8433982721d92198c1550dad0c763d781770fa907860f08034860b1cd414d87fa85930d5419c426784ce1f7c3cd812d0ecd099e13383410ef9099e09481370f4d02f61d280bc84b70b7c221421f8ee61f340c087268427060c0bd87dc841f1dbc3ba829b0de9074e01287b5044505a61b4816883731f1c14987cc82bb1c9c150872282ab01d436f82990dc9054e12c801f0441054627a831c810b0b24042411b805616da08ac2ab042504462b384510b65042608486e704ae1b6a084c25904b61fd2082c6a702521ada048c13b0d3d01e603c847f03a611aa03cc1e5039e134a03ac291054a1b8201cc25b04ae1b5a004c4b90f421dc409586d88003167c000809100f2042401c801d00ea15dc00485d30c0e063408d4009834a08340ba81150012114a03ac59f0212007401c809100f200040d2820b041a12942e98115001201d42294009820a054c0a8811107c2002208ac20d041e11340a8844e8213024403c8001041608242ab803100ee1f9c2e985cb03721e4c2f440918002083410781150aae1f9c04885cb0232124203cc0790a72176410685fd016a100203cc10900f216442bb4079841a082c3f585f9043e167c018801d0072059c03c81a48237083410587eb0bf2087c2cf81a50062007401c807980f20cc429c40018002082c048820908d217640d484028123069408a80310122174a000c20b041a117c08a80310002174a08ac59f0272180a000c0010b3e181c08d80190a7101d60b585d880030834105845f04ce17a403a85d30002176203ac075041608343f5815d031e17e403c85768003167c000816b0c0e04540aa42678b3e04dc301425184a21ccc3f7829b0ff109461ff82a7052a1fa2116c2fd060901762d5860100ba08b41338542845b0bc417a8245047e0e0a02ec5430ac208b4307805d003a042c1c88379050e173410a8620845b1584300805d045a0942133c05d037608b617982f5045a089c306405d80ba1734096862080bb189402e818d00420a1c30786010562188412783c880bb132c2c382870c4204e42b0803f004e032c133805c899717bc09b8620899308dc0dd427f86660d1c1874241848209fa1f2c44905020f92260c41f085a0a041f142b38e3e0214159427f89de0fb413f84f885830b042734313819a10720aac31302ee05521dec027019a0ef225ec5e30bc203d21fac7cf0faa0a643e443c18782053a160c1f5043102863f882c10d110236010810d01420232198c10300560026004810e863f0334198424d80360fd2056c31f0159070e0e184088497093412b825b04961b4a25dc1390e810d9e2508366877b09941de44b9897204e4099874489731acc09686a2894312e4250424d8976093412c87e489771b6412386dc897304ec09881370d35128625086a1025a1ac2250c139094112de1d483d1054e0a4439742d785ae146224fc0250b750a7614e86d485970b2c24f425184a206ea259c75f0d8e04ac3ca44a1826604ec3a142cb85961d1c09986a4893f1e94371812b0ef112661488776891f1e24096878088ab115431d863d0532190222ac45505620a6c34244558d020a7433d443586260c72219c25700650b2e09682ca87ab00ac00c83d5021910be39080af0f91108e09487da882f105c3f787f505261fa220bc4170522))) (q (q (ReplayFast.packedGroup 6 0x1afc02e817280b3095412382590f7a1eec02c86be82a7197c3dc878500561d5c383823508c61eca04bc23502a50176065805d012d0a4e15982b683d30d34164407580ea0cc20c5c1e9054e062a0f4c76d052a1bc20e5c75b03961b0a0d4c68f0d2e04b4346415581da07340d483d903d2130a03ac07502aa1b6a148c05500f5090e0d5847883c7136c0f18440835711f413d848881d703ac0d5824284930d14191415582aa0922075c0eb04850a3e0a5812284eb17042f342278276192210ec25d0155043e0bb810e83e3019c11341e984ea13120eec12d0d71075e28f82d50a3107563e681770f59062e14886f2830f0b3c16d852482f705ec0eb416983e205a20bfc235086505f6183830905f105ee0ee81d503d2133a075c2a5093101ce039849d043a115a073c0eb02f605f407386ee82fb05fc0be86f881d703ac0c3876103161bb20bdc18102f6060c38e428d8cde198c14c8666850f129c258828107d5096e00d80230c69043e093810f09e2021a0d5c77505321dea016c02d0b3905460d58500822304440a8829d0db5024e049825b09da07ac21f425b83ca078c225405784b6142a006c00d00ad0a1626381a909c90806077847102720a1436141ad835a0802142c2350c5109ce31f82b10d1108c6118862883bf077c26d422f89ba09cc284407980f211b20aec01b004a191a07cc0f90f950246048815d045d06e60dc83f4850719bc0c6863684f31d4c0b7877284ef09dc0c1816f0c8909de32f816b0ca1097e3d6875b02ee1f32109c1930ad2065a108c21304bd080e065805a80cf0c340334147828e084409b812d0f3107e6096879e828f09dc3bc406780ce051a0edc6a9056a1d320aec131026e1d0203ec2a5054e1c3a03dc38106ea01f403d803508390246101875e80df01bc0ae81f90ebd01be0ae81db01210176037805c84ef1d1c098876484c719ac197866c8427084c3b2817f0ef503ae075875884bf1d743e081890fa90576360875902721f0a06bc15d01e9035606a80d702760ce2082c4a10209090e121877284930a4c36a42438ede0a4c3b6423f854e0a4438a41cd857e10b2039c1cd03ba01ca07ec2a901f9088e012822280b3099402c41bd85b6112a0d5c1d10889061e0c381890e1d00e601c87ef04b21b8a0aec29f035503d60de80f502b906f63f687f1055e1c820d5c2a5037903ce0d580f28477130c20f81a909b508c633182610cd9074616e82e10a3d06c60d8840b03a211d20f3c409091606d42394093812611ca04ac0270b71024e0f3848c8027024c04a8012834301340d0421d83b210f2039c1cf03c610ea026c04d00e5080610e864e825f032c0978200843b087432d422f8f1e1d6409687c2835b06b432181310c9106b609681370ca901b60368380825f063c0d6410586ce041409781350e95035e35280d70d9908b611a8466843b04a433a41ff846a07fa10dc21b046a08e43cf421b8cae08cc32c421188461e92101c79502521f0a0ffc02b086503563ed80d50ef107f609c86aa83f718a432381390cd907e609a86c683b704dc09c86c0839704e43e541c98c9a04e431741bf896606fc09984ba837f1a7c09686ae80f301e426681db09bd06f607a873681df03bc33640b7816e08e4119867e835b07240ff41a3800a08a20bcc7610e9e05e437640f3897e03cc275415185360ac437041118d261a6414c869481fb0ac415787ec81eb0a9c15482a30fe503ce0d6841a81df08d43e540af816a02bc38b40eb8f8a063438440e7830a1daa01ac07100de00d2072c181030a1dea00ec01d0219035e09b80d5826a1b8a014c2df0051028e0638034805b17cc0bb85d0800b0014016408d800a1ad2045c005037901b6002841880bb00141dd4035800a03d2014c36106690016002853b000a150401480a301aa03941d04029800a03ac2a0400581460354002824500da022c24f85fe800b035c05180d50052017417982f1056e0b9c174861f0116030c07380350b060ae4002808c81cf0cb406a80e70c2a17fc1888150814701b42d3408b8116028c30540eb811608bc29e40e588b60394304858f0522039c30d40e588b60a94149831b0af100d605a803481b30064111839f01b1037609c82610375036600c85c281ab035406bc0ef01d603cc072806d09790356036861f0306169a05ec12d045900d607980ef01ca03ac01a40a3845e08c42a0408b85e60bd4113408782ee10d2036c2f3056d018e04783c7092d00d62a08583015e12f2014c1fb0052018c01a851e80c70bc41b4806305a2112a031c2f106d2111a01ac029088a0bc416c402983fa00d4256802900c6184c13180d880c70b3407580e50346090c06a4029805200d406c81fd05e212b428c82c50222097a01ac41501b100a606c81fd05e2086c01482d1095e022c215402981b2086c0fe80a3059a03ac07281a301aa015402280d7005200d425a808b086100d60fc84a30116106a014c1cb05e20bd411f80fd0052144428b84ab03e606040ba84d5017a0842014c2f105ea0fbc13b8063043a0bbc163823b037e03f4101802102060604043808b04220ebc1bd80dd00da00a401a423f87d6022c1f1421b81b207f417884ad0a32060416282850bbd03660d180d905e208fc10d857f0ace0924143856d025a162a124c57b058a146210dc23f03fa068c10d82490959) (ReplayFast.packedGroup 6 0xe00184c0811f000c101408d8006053a044c00301d1021e001828680e3000c1f2406d80060902006c003001901a600183de80cb000c1e0405f8006034202ec00304f9016e00183f080ab000c24d40538006016a028c00307d1013600183f88097000c1f6404580060f8a009c3fb0007000c122814d04e2090c0708065009a03fc1d880510096052c022801304f60c0424980db09a2023405380a504760582026c013000609140a680f701c2090c13d830103c6052c0298492802713e4001824502d9000e001814d01e60534001814b00ba053400180df010e017c1ad8055009a052c0a680030706023c1c282930026079a02fc1a100a901760ef812302ea079a02ac14d000605b40ef4003800601a402a809300ba1f2c3ad866301f2052c09b811f0f0e1efc0e0825f07a901760018055012605e4147835500be0e9202ac00300ba02040d5840900ca015421b807100da120a02ec13100ba06ec3af805f0e750176034805d0eb5000e07780890126000a044c1cb03f6017c0fe873a80f301e43b0406d811201b400d409386e208cc0c040318eb606343e640038262024c001803081df03bc0bd40bd830e075a012c025065e0aac05e419d85fe13e20bbc6490ce219d412b86610cee19c40c18063054a19ca083c7d702ee1ec201dc1db00760d1a081c103020e04f20c5c1f3067d04d609b81350db106061b882390cc500c639d80310eb505ee3e5817980d219b4233878882db06ac0a5817502460e140a6816c82eb086c05b812d08dd05c6280808504d102f605e822482df0dc40df81c281b30364340863b055219f206cc0d904e505b6125822f0402090a0b5c25f046e008a0b0c2b706e103ae08b813e80eb105c03a813901d5027e0f7809e81fb0c8405a81b6818f051c08f80d4815f03f40574017802e1bc205cc1b306e101e603c87d680630964018403b83b604e40ee4033818e00cc0c1803a80af02e402b415f806e02540ed816f0715054e01b831c825300940944151806e075201dc16f030a1baa019c03b006605b40634095879200dc04a86a8819f054c0678139026a19d203ec1d300fa0dc2078c18503061bda05cc1d1037a054204ac16f0d3900fe07883a30171000601f843900020252097c66304ae19b202cc09906e1008e02c86468043009412d40178046008400b412b825e06a437b812b0e01034e09c8002806f060c01b401b8dda18dc385801b02be034c386415f846a1c2a069c70b02c203741db86910726095c376870b01a6127c096815f0dfd058611082570e15057e07380c702870704092406b80d6046c141406b8c8e0b8c31a4015810211e2001c06b05ee0ee41c88003002902e605c8119028501de1b1815f079e01dc19183dd06920f4a0afc36307860f6c13f4155851202b43e941538c62189c09b862a82530064206411d809206fa08dc181023903d60948458817b0f3405e401380260b2a074c3e708f20a0424440d781ae03d4074811b0e6104ce065807a8263198c0dd8646825f06a409981390dd1031e0bc80c7007605d401940c782ee0ea2000c001052101b6000806c806b00040d14013800200d2002c001018e004c064800482370ab408d412988f606cc203411d830600ea085c1c90d0d03b612e815681b30a94153803a815f1c4431c86ef0e2e08dc38d8709015e042c37d802b033e03640f0816b053e03b412787050e320214389411b855600ea085c71b04ae1322054c0a902161dac09c87e0821704d409d877e81531aa437381370da101de0548332809301242da842480930a14213401f803e042c06e8261071a0efc03b804880bf00ac034817e8003000402f407784c20a04181405f80be1d22000c045000201da07ec0fd026e04a438040fd8dee04c437440ed82a6094409b823e81d303d407e80d7055a1ffa071c2350651033e31382270c9d02a61a182488117000404540a381920004051407b800201ea049c69f03761b0a047c23d0705021e14580ed036a0732040c2bb0911015e02b815080f304b43cb403b8df201e439a87390e4e00ec32086fd0e1e0ddc01580b5076e06bc06c846102d60c1406b8729010a00ca03cc7350e4e08dc320403b8e6a00ec32086fd02361c3a01dc727004a1be201bc16b006500c60358466805b02a40ce401185fa00dc08e4001805a033401880450076000418f80cf02ce023c1c883b500f200441af820d0412091413284970706055413a4079805a03341ba831280e702043a84031805a03340008079010e0a6418f85eb008a00ec01680cd010e0624018819300e5021e022803b006200cc2f98171010d01ce105820900e5021e2f98033034a064c2f3819902bd01e6022803b008a00c40008079006617cc0b885c5074101e60228031000201e42e8818901c60e8203cc00102ee018c1228001004a00b40668429071e0e1c1768086805b1d243f38069008a00ec0188001034a0d641a980e904120cdc097802d00f20db42a24079800203a43f38359041204bc034820b02c2024c02a825700f105860d281ff0a6d00b6105820902f600b20a9c18b041d027e05f816103890176195878680b319bc0bb865c8067016403487b90eae1e1432f805d0d7e08d4015815306da00cc0b3824504aa027c3de405d84b201ac11640598f0a197c015875702a617543dc823500b200cc24f806b02ce)) (q (ReplayFast.packedGroup 6 0x4341c883b50022002c00080190012059c086838f06de00140034011800200640048167000a04341c8838f076a0dbc00383f7000202da003c7cb0f6e1e2c3f787f5033203f2000c001048a00640048167021a0e441da8013000a00bc047800b002600041228005005e023c00380190012059c086838f06de0052000c00902ce001c24f8019021a0e3c1b78013000a00bc0108141002204e4096801b0002005a008c005003200240b3810d0712127c017838f06de0e5c069801b000201a40088016804300240b3849f003204341c7836f011a009c00ac0d30035001e0098007000a00bc00c800902ce04341c88379011a009c0f681210029001e0038088802f00143d187830f3e1e3400b87908037001436d86ad0d861af436b8017864202d40b24015802a085410d4015846a08e436b4013800a00f2005c109049a00e2004c087000a05cc043800b07960022005c005006500260028095006e029406e805c800b02240038005001202340608027010e019c00986c4800b002c0048167011a0014093810d07220ed404480d50152033c1268055017d004e054818300dd003e20881e90809002e06080098012063c1e582070016064400782170026129404f809a802702b4009400f8012063c103800b03220f2c0aa800f002a01d408e4015810e069c0dc8482802700240c7808702de020c0c180350076070c05080f4801f02b4004818f001d002600a80090026021c0a1811b0046006c03e818d00f1004e00b8167021a0e441da80130442088c122805f01ad004e0098407005a015a009c013003e19f4059863a802b0054043806b004608dc01040158012059c00a81f500a609140168029004a0362016c0590292047c044804d008203e4190804e8053059c0fa8063048a014a011c11b0046087a004c00900d6046c00d809d031a00c4364813904c213240104025802e04340248390802702c4217400980da09ac1228017021a0e441da8009092e09a40428455012e0442004c26903360024044400f80ae01da006c14900a1000e0078057000e05a4090800d020a000c0138024801b030c02b8169000e04840fb8217010e00b40b1800d00fe010a007c00700a201840268057008e004c27e80af03d601ec2688059001e13ca009c00700a2018402680c3050201c4009805b011600fc19383d70052146a02dc05700b2030c02d82eb00d9022e268828109b1014624a80510502124a040c1f5010d019e1088086802b015c00a80670336024a03bc1c303620dc2033c057011a09b404040658112015e003808c80930ed40714043807604ac0c281be805b00f401380aa801f0c5c3734007808600b40268149000e11bc11580b70402003c09c8049057a042c11a86d6808700b40218001024a070401e404380ae001a016c04d005a03540378321015100b60038043018200b41154043828e08e40d640078292001a00ec1f7010d001e00384db03ca13f40e781e300da1344172818a800f136c025804303be13e40ac83ab0736001c27e805b00da019c03280ea800f010c27c804d03be012c0ac83ab0736040c1d683a70282029c03b8309062a00741c4839502fa001c0898788803b013418c804b09f2077c0ac83ab0736010c00e81170121007609f801d0279010e057804300da019604580d10316019402d408b85ca0342021c06d00b6136c033826d078a13e40578043009a0d9427b81e3088202ec06282d309e5017612f815104f1015e033805c80ab04d402b813b0ee100b60a2802d00a900be0c98173010d00b606480a3005e022a007c0ad03e208a40078191005902fe3b186cb02721f62026c4fb009a149a01bc037020d02ae0af81be813b02ac3af80230fad0246033805a80f7046409f803f0731015e04886ca809f1fd409687a280831fbc0fc876e807b06540198086804f001404383cb004e01fc0b94027813a001603d802700b204040fa821908220d341a5834f0292001401e815b0425001608f8041000a09bc02d4041819a013c020805704ce090a02cc0bf03da01640f7800d1011016605f81ed010e0264010c02100b102fe0658149017e0d041a58123038d032e03d80c181ce065c04340bd8196064a021c0430316103a038c07103d6004a057c19d09f9004e00982810a510136140804c8157046c078877e80af015c06080bc812304d435140738c661a2c09c8650804b051c05780b30121008e0c6801a803f198c3368025003e18a4011866b0c8e07ec33782630556045408780ed076619740c483bf02ee094c0e0840f0cc90096011866b0c8e00940bb813701c20872012c0df0c8e008c33580010ca60094337402381be008c0398665049e036c323815d0cde125c1db8393040a05dc00083550155036e01180da80e7008c06f83bd01b5008e1468073046203a40b880e50402191c011815680e7037c06683bd00e6191c3328167049e03a40ab805506a903a633782a506e103960fd82310261037e06f81fb0c8e04bc331806b01c2018a06fc01b0c8e198c06f866e81c3198c337828d05620aac00d831f0cd5037e12b847681b708c4331864703f602aa00fc6290ca6198c00f8646804b097401240bd817a03ea00fc12d003d00fe0ec803e804709dc01140d18882011c02540a786ca0c3a052c03702d6054a049c06701190086072811b0de9005e0108129002d) (ReplayFast.packedGroup 3 0x26800300020dc402282c3009500060268003000206cc022400380ca001c0028003073a14a2003c065000a000c1ce828109f900160268001000a10b41b980b8800b026404482ff0009000e009808880030264044800f0002001c0158003001200140bf80068007019400680030015003e032801d001e05a4008400b80ca0014005808108960bfc224400b80ca002c02c80d48027000c220828108910046109808680170504063400180021cf2004c0010edd001e000864c800b1de4000c001000a00bc099803c8003000400f8089021601cc190804c8003004412280130012001400080bd00a5000600c800902ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11654 : (runProg 6 (evenMask 217) (s11654,get4 s11654 0) p11654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h104 h106 h112 h114 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u114 (R u84 Z2686 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2688 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2689 84) 114) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u108 := (R (R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112) u124 124)
  have good : Claims4 f s11654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1552 u86 86),(R (R Z4939 u76 76) u86 86),(R Z6556 u98 98)⟩,⟨(R u65 Z441 65),(R u40 Z2049 40),(R (R (R Z5393 u48 48) u86 86) u112 112),(R (R (R Z6847 u68 68) u98 98) u122 122)⟩,⟨(R u79 Z787 79),Z2769,(R (R (R Z5798 u48 48) u106 106) u112 112),(R Z7080 u118 118)⟩,⟨Z1302,Z3437,(R Z6150 u108 108),(R (R Z7295 u83 83) u92 92)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1735 u50 50),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z6696 u118 118)⟩,⟨(R (R Z511 u76 76) u106 106),Z2148,(R Z5535 u106 106),(R Z6906 u82 82)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z3087,(R (R (R Z5858 u48 48) u112 112) u124 124),(R (R Z7132 u98 98) u108 108)⟩,⟨(R (R Z1392 u83 83) u92 92),Z3553,(R Z6204 u82 82),(R (R Z7451 u98 98) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1922 u97 97) u117 117),(R (R (R Z5153 u48 48) u100 100) u112 112),(R (R Z6747 u68 68) u122 122)⟩,⟨(R u79 Z648 79),Z2258,(R Z5606 u124 124),(R Z6971 u92 92)⟩,⟨Z1129,(R (R Z3229 u118 118) u122 122),(R (R Z6012 u68 68) u108 108),(R (R Z7190 u82 82) u92 92)⟩,⟨Z1478,Z3823,(R Z6278 u83 83),(R (R Z7638 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z1943,(R Z5341 u86 86),(R (R Z6818 u68 68) u92 92)⟩,⟨(R u79 Z743 79),Z2368,(R (R Z5728 u48 48) u112 112),(R Z7026 u122 122)⟩,⟨(R (R Z1285 u81 81) u121 121),(R u63 Z3265 63),Z6088,(R (R (R Z7237 u82 82) u92 92) u122 122)⟩,⟨Z1513,(R Z4259 u86 86),(R (R Z6474 u92 92) u108 108),(R (R Z7732 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R Z6568 u98 98) u122 122)⟩,⟨Z472,(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R (R Z5412 u48 48) u86 86) u112 112) u120 120),(R (R (R Z6877 u68 68) u108 108) u122 122)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z2811 63),(R (R (R Z5812 u48 48) u112 112) u124 124),(R Z7107 u92 92)⟩,⟨Z1306,Z3488,(R Z6162 u118 118),(R (R (R Z7341 u83 83) u92 92) u118 118)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R Z6719 u68 68) u92 92)⟩,⟨(R u79 Z555 79),Z2152,(R (R Z5555 u48 48) u112 112),(R (R Z6916 u82 82) u122 122)⟩,⟨Z1081,(R u63 Z3140 63),(R (R (R Z5870 u48 48) u112 112) u120 120),(R Z7151 u122 122)⟩,⟨Z1400,Z3613,(R Z6218 u82 82),(R (R Z7488 u118 118) u122 122)⟩⟩,⟨⟨Z270,(R u40 Z1926 40),(R (R (R Z5187 u48 48) u112 112) u120 120),(R (R Z6753 u68 68) u82 82)⟩,⟨Z708,Z2326,(R (R (R Z5647 u48 48) u112 112) u120 120),(R (R Z6981 u92 92) u122 122)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u63 Z3241 63),Z6030,(R Z7198 u82 82)⟩,⟨Z1499,Z3847,(R Z6302 u92 92),(R (R (R Z7647 u92 92) u98 98) u108 108)⟩⟩,⟨⟨Z353,(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5352 u86 86),(R (R (R Z6824 u68 68) u92 92) u108 108)⟩,⟨(R u79 Z749 79),(R (R Z2396 u106 106) u112 112),(R (R (R Z5747 u48 48) u112 112) u120 120),(R Z7038 u82 82)⟩,⟨Z1289,(R u127 Z3294 127),(R Z6106 u83 83),(R (R Z7246 u82 82) u118 118)⟩,⟨Z1518,(R (R Z4809 u48 48) u112 112),(R Z6494 u98 98),(R (R Z7757 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1627 u24 24),(R (R Z4977 u76 76) u124 124),(R Z6624 u118 118)⟩,⟨Z484,Z2138,(R (R Z5439 u48 48) u112 112),(R Z6889 u92 92)⟩,⟨Z934,(R u49 Z2920 49),(R (R Z5828 u48 48) u112 112),(R Z7118 u98 98)⟩,⟨(R (R Z1335 u82 82) u92 92),Z3495,(R (R Z6170 u82 82) u83 83),(R (R Z7424 u92 92) u98 98)⟩⟩,⟨⟨(R Z162 u20 20),(R u40 Z1825 40),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R Z6729 u68 68) u118 118)⟩,⟨Z580,Z2156,(R (R (R Z5581 u48 48) u112 112) u120 120),Z6935⟩,⟨Z1085,Z3195,(R Z5970 u68 68),(R Z7163 u108 108)⟩,⟨Z1407,Z3633,(R (R Z6230 u82 82) u122 122),(R (R Z7576 u92 92) u118 118)⟩⟩,⟨⟨Z284,Z1931,(R (R Z5320 u86 86) u106 106),(R (R (R Z6763 u68 68) u82 82) u122 122)⟩,⟨Z717,Z2354,(R (R (R Z5668 u48 48) u100 100) u112 112),(R Z6991 u122 122)⟩,⟨Z1236,(R u127 Z3251 127),Z6044,(R Z7216 u82 82)⟩,⟨Z1503,Z3861,Z6406,(R (R Z7677 u92 92) u122 122)⟩⟩,⟨⟨(R u88 Z393 88),(R u40 Z2031 40),(R Z5364 u86 86),(R (R Z6829 u68 68) u98 98)⟩,⟨(R u79 Z754 79),(R u127 (R u79 Z2443 79) 127),(R (R (R Z5764 u48 48) u100 100) u112 112),(R (R Z7043 u82 82) u98 98)⟩,⟨Z1293,Z3326,Z6120,(R (R (R Z7255 u82 82) u98 98) u118 118)⟩,⟨Z1530,(R (R Z4879 u48 48) u112 112),(R Z6526 u118 118),(R (R (R Z7762 u98 98) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1655 u92 92),(R (R Z4989 u76 76) u124 124),(R Z6670 u122 122)⟩,⟨(R (R Z507 u76 76) u106 106),Z2144,Z5510,(R Z6900 u122 122)⟩,⟨Z1025,Z2978,(R (R (R Z5843 u48 48) u106 106) u112 112),Z7124⟩,⟨Z1343,Z3527,(R Z6184 u82 82),(R Z7439 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),(R u40 Z1836 40),Z5102,(R Z6737 u68 68)⟩,⟨(R u15 Z621 15),Z2251,(R Z5591 u106 106),(R Z6945 u122 122)⟩,⟨Z1095,(R (R Z3225 u118 118) u122 122),(R (R Z5990 u68 68) u98 98),(R (R Z7172 u118 118) u122 122)⟩,⟨Z1452,Z3756,(R (R Z6246 u83 83) u92 92),(R (R Z7596 u98 98) u122 122)⟩⟩,⟨⟨Z295,(R u40 Z1937 40),(R (R Z5330 u86 86) u100 100),(R (R Z6788 u68 68) u108 108)⟩,⟨Z721,Z2358,(R (R (R Z5702 u48 48) u112 112) u120 120),(R (R Z6999 u98 98) u118 118)⟩,⟨Z1260,(R u127 Z3256 127),(R Z6064 u98 98),(R (R Z7227 u82 82) u92 92)⟩,⟨Z1508,Z3875,(R (R Z6454 u92 92) u98 98),(R (R Z7695 u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R u40 Z2040 40),(R (R (R (R Z5378 u48 48) u86 86) u100 100) u112 112),(R (R Z6839 u68 68) u98 98)⟩,⟨(R u15 Z761 15),(R (R u49 Z2524 49) u50 50),(R (R (R (R Z5783 u48 48) u100 100) u112 112) u120 120),(R (R Z7052 u82 82) u122 122)⟩,⟨Z1298,Z3378,(R Z6132 u98 98),(R (R (R Z7285 u82 82) u108 108) u118 118)⟩,⟨Z1542,(R (R (R Z4899 u48 48) u112 112) u124 124),(R Z6546 u98 98),(R (R Z7835 u108 108) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 (R u15 Z1563 15) 63),(R (R Z4940 u76 76) u86 86),(R (R Z6562 u98 98) u118 118)⟩,⟨(R u65 Z449 65),Z2084,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R (R Z6851 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z2776 u50 50),(R (R Z5803 u48 48) u112 112),(R Z7095 u92 92)⟩,⟨Z1303,Z3454,(R Z6152 u108 108),(R (R Z7297 u83 83) u98 98)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1736 u50 50),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z6698 u122 122)⟩,⟨(R u15 Z519 15),Z2149,(R (R Z5538 u48 48) u112 112),(R (R Z6907 u82 82) u98 98)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z3093 u52 52),(R (R Z5859 u48 48) u112 112),(R Z7133 u98 98)⟩,⟨Z1395,Z3585,(R Z6210 u82 82),(R (R Z7452 u98 98) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1923 u97 97) u117 117),(R (R Z5161 u48 48) u112 112),(R (R Z6749 u68 68) u82 82)⟩,⟨Z671,Z2262,(R (R (R Z5613 u48 48) u100 100) u112 112),(R (R Z6972 u92 92) u98 98)⟩,⟨(R Z1153 u24 24),(R u63 Z3232 63),(R Z6016 u68 68),(R Z7191 u82 82)⟩,⟨Z1479,Z3828,(R (R Z6286 u83 83) u118 118),(R (R Z7641 u92 92) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z1944,(R (R Z5345 u86 86) u106 106),(R (R (R Z6819 u68 68) u92 92) u98 98)⟩,⟨(R u79 Z745 79),Z2384,(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R Z7029 u108 108) u118 118)⟩,⟨(R (R Z1286 u81 81) u121 121),(R u63 Z3266 63),(R Z6096 u118 118),(R (R Z7238 u82 82) u98 98)⟩,⟨Z1514,(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R Z6476 u92 92) u108 108),(R (R Z7736 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u127 (R u79 Z1595 79) 127),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z6584 u108 108)⟩,⟨Z475,(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R (R Z5413 u48 48) u86 86) u112 112) u124 124),(R (R (R Z6883 u68 68) u118 118) u122 122)⟩,⟨(R (R Z887 u20 20) u50 50),(R u63 Z2815 63),(R (R Z5813 u48 48) u112 112),(R (R Z7108 u92 92) u98 98)⟩,⟨Z1307,Z3489,(R Z6164 u118 118),(R (R (R Z7360 u83 83) u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z91 1),(R u40 Z1819 40),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z6720 u68 68)⟩,⟨(R u79 Z556 79),Z2153,(R (R Z5562 u48 48) u112 112),(R (R Z6920 u83 83) u92 92)⟩,⟨Z1082,(R u127 Z3154 127),(R Z5954 u68 68),(R Z7158 u108 108)⟩,⟨Z1401,Z3615,(R Z6220 u82 82),(R Z7567 u92 92)⟩⟩,⟨⟨Z275,(R u40 Z1927 40),(R (R Z5189 u48 48) u112 112),(R (R (R Z6754 u68 68) u82 82) u98 98)⟩,⟨Z714,Z2345,(R (R (R Z5648 u48 48) u112 112) u124 124),(R Z6982 u98 98)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u127 Z3248 127),(R Z6034 u82 82),(R (R Z7200 u82 82) u118 118)⟩,⟨Z1500,Z3848,(R Z6310 u98 98),(R (R (R Z7650 u92 92) u98 98) u118 118)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5354 u86 86),(R (R Z6825 u68 68) u92 92)⟩,⟨(R u79 Z750 79),(R (R Z2397 u106 106) u112 112),(R (R (R Z5748 u48 48) u112 112) u124 124),(R Z7040 u82 82)⟩,⟨Z1290,Z3317,Z6110,(R (R Z7247 u82 82) u122 122)⟩,⟨Z1520,(R (R Z4822 u48 48) u112 112),Z6510,(R (R Z7758 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z1630 u24 24),(R Z4980 u76 76),(R Z6628 u122 122)⟩,⟨Z491,Z2139,(R (R (R Z5469 u48 48) u100 100) u112 112),(R Z6891 u98 98)⟩,⟨(R Z940 u20 20),(R u49 Z2921 49),(R (R (R Z5832 u48 48) u112 112) u120 120),Z7120⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z3496,(R Z6174 u82 82),(R (R Z7429 u92 92) u108 108)⟩⟩,⟨⟨(R Z164 u20 20),(R u40 Z1829 40),(R Z5074 u86 86),(R (R Z6730 u68 68) u122 122)⟩,⟨Z581,(R Z2238 u108 108),(R (R (R Z5582 u48 48) u112 112) u124 124),(R Z6936 u98 98)⟩,⟨Z1086,Z3199,(R Z5978 u68 68),(R (R Z7165 u108 108) u118 118)⟩,⟨Z1410,Z3635,(R (R Z6232 u82 82) u122 122),(R (R Z7577 u92 92) u122 122)⟩⟩,⟨⟨Z286,Z1932,(R Z5327 u86 86),(R (R Z6781 u68 68) u92 92)⟩,⟨Z718,Z2355,Z5679,(R Z6993 u98 98)⟩,⟨Z1247,(R u127 Z3252 127),Z6050,(R (R Z7217 u82 82) u98 98)⟩,⟨Z1504,Z3866,(R Z6410 u98 98),(R (R (R Z7680 u92 92) u108 108) u118 118)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R u40 Z2033 40),(R (R (R Z5369 u48 48) u86 86) u112 112),(R (R Z6834 u68 68) u108 108)⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z2446 79) 127),(R (R (R (R Z5770 u48 48) u100 100) u106 106) u112 112),(R Z7047 u82 82)⟩,⟨Z1295,Z3352,(R Z6122 u92 92),(R (R (R Z7256 u82 82) u98 98) u122 122)⟩,⟨Z1536,(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z6530 u122 122),(R (R Z7765 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u49 (R u1 Z1669 1) 49),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z6672 u122 122)⟩,⟨(R (R Z508 u76 76) u106 106),Z2145,(R Z5519 u124 124),(R Z6902 u82 82)⟩,⟨Z1037,(R Z2989 u50 50),(R (R (R (R Z5847 u48 48) u106 106) u112 112) u120 120),(R Z7126 u118 118)⟩,⟨Z1356,Z3528,(R (R Z6186 u82 82) u92 92),Z7440⟩⟩,⟨⟨(R u1 Z201 1),Z1886,Z5103,(R (R Z6738 u68 68) u98 98)⟩,⟨(R u15 Z622 15),Z2252,Z5597,(R Z6959 u92 92)⟩,⟨Z1096,(R Z3226 u122 122),(R (R Z5992 u68 68) u98 98),(R (R (R Z7176 u82 82) u83 83) u92 92)⟩,⟨Z1464,Z3763,(R (R Z6254 u83 83) u98 98),(R Z7611 u122 122)⟩⟩,⟨⟨(R Z297 u86 86),(R u40 Z1940 40),(R (R Z5333 u86 86) u106 106),(R (R Z6791 u68 68) u118 118)⟩,⟨(R u15 Z728 15),Z2365,(R (R (R Z5713 u48 48) u100 100) u112 112),(R (R Z7000 u98 98) u122 122)⟩,⟨Z1264,(R u127 Z3257 127),Z6072,(R (R (R Z7228 u82 82) u92 92) u98 98)⟩,⟨Z1509,Z3876,(R Z6462 u92 92),(R (R Z7725 u108 108) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R u40 Z2042 40),(R (R (R Z5380 u86 86) u100 100) u124 124),(R (R Z6842 u68 68) u98 98)⟩,⟨(R u15 Z764 15),(R u49 Z2706 49),(R (R (R (R Z5784 u48 48) u100 100) u112 112) u124 124),(R Z7057 u83 83)⟩,⟨Z1299,Z3397,Z6140,(R (R (R Z7286 u82 82) u108 108) u122 122)⟩,⟨Z1545,(R (R Z4900 u48 48) u112 112),(R Z6548 u98 98),(R (R Z7836 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u15 Z1569 15) 63),(R (R Z4941 u76 76) u86 86),(R (R Z6564 u98 98) u118 118)⟩,⟨(R u65 Z452 65),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z5404 u48 48) u86 86) u112 112),(R (R Z6873 u68 68) u122 122)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2778 u50 50),(R (R Z5807 u48 48) u112 112),Z7096⟩,⟨Z1304,Z3456,Z6154,(R (R Z7331 u83 83) u122 122)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1737 u50 50),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z6700 u122 122)⟩,⟨(R u79 Z550 79),Z2150,(R Z5540 u124 124),(R (R Z6912 u82 82) u108 108)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z3096 u52 52),(R (R Z5865 u48 48) u112 112),(R (R Z7135 u98 98) u118 118)⟩,⟨Z1397,Z3589,(R Z6212 u82 82),(R (R Z7481 u108 108) u118 118)⟩⟩,⟨⟨Z247,Z1924,(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z6751 u68 68) u82 82)⟩,⟨Z695,Z2300,(R (R Z5628 u48 48) u112 112),(R (R Z6977 u92 92) u108 108)⟩,⟨(R u88 Z1158 88),(R u63 Z3237 63),(R (R Z6022 u68 68) u118 118),(R (R Z7192 u82 82) u98 98)⟩,⟨Z1494,Z3829,(R (R Z6290 u83 83) u122 122),(R (R Z7642 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z1959,(R (R (R Z5348 u48 48) u86 86) u112 112),(R (R Z6821 u68 68) u92 92)⟩,⟨(R u79 Z746 79),Z2394,(R (R Z5736 u106 106) u124 124),(R (R Z7030 u108 108) u122 122)⟩,⟨(R (R Z1287 u81 81) u121 121),(R u63 Z3269 63),(R Z6102 u82 82),(R (R Z7243 u82 82) u108 108)⟩,⟨Z1515,(R (R Z4764 u48 48) u112 112),(R (R Z6486 u92 92) u118 118),(R (R Z7746 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u127 (R u79 Z1598 79) 127),(R Z4966 u76 76),Z6588⟩,⟨Z480,(R (R Z2135 u97 97) u121 121),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z6884 u82 82)⟩,⟨(R (R Z888 u20 20) u50 50),(R u127 Z2852 127),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z7116 u92 92) u118 118)⟩,⟨Z1308,Z3491,(R Z6166 u122 122),(R Z7413 u98 98)⟩⟩,⟨⟨(R u65 Z127 65),Z1822,(R (R (R (R Z5051 u48 48) u76 76) u112 112) u120 120),(R (R Z6721 u68 68) u98 98)⟩,⟨(R u79 Z557 79),Z2154,(R (R (R Z5568 u48 48) u106 106) u112 112),(R (R Z6922 u83 83) u98 98)⟩,⟨Z1083,Z3177,(R Z5958 u68 68),(R Z7161 u118 118)⟩,⟨Z1404,Z3617,(R (R Z6226 u82 82) u118 118),(R (R Z7568 u92 92) u98 98)⟩⟩,⟨⟨Z277,(R u40 Z1928 40),(R Z5313 u86 86),(R (R (R Z6759 u68 68) u82 82) u108 108)⟩,⟨Z715,Z2348,Z5654,(R Z6987 u108 108)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u127 Z3249 127),(R Z6036 u82 82),(R (R Z7201 u82 82) u122 122)⟩,⟨Z1501,Z3854,Z6336,(R (R (R Z7651 u92 92) u98 98) u122 122)⟩⟩,⟨⟨(R Z374 u24 24),(R Z2027 u104 104),(R (R Z5356 u86 86) u106 106),(R (R (R Z6827 u68 68) u92 92) u118 118)⟩,⟨(R u79 Z751 79),(R (R Z2400 u106 106) u112 112),(R (R Z5749 u48 48) u112 112),(R (R Z7041 u82 82) u92 92)⟩,⟨Z1291,Z3319,Z6112,(R (R Z7251 u82 82) u98 98)⟩,⟨Z1527,(R (R (R Z4864 u48 48) u100 100) u112 112),Z6512,(R (R Z7759 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1631 u24 24),(R (R Z4984 u76 76) u106 106),(R Z6656 u108 108)⟩,⟨Z502,Z2140,(R (R (R Z5503 u48 48) u112 112) u120 120),Z6895⟩,⟨(R Z941 u20 20),Z2966,(R (R (R Z5833 u48 48) u112 112) u124 124),Z7122⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z3498,(R Z6176 u82 82),(R (R Z7432 u92 92) u118 118)⟩⟩,⟨⟨(R Z165 u20 20),(R u40 Z1831 40),(R Z5076 u86 86),(R (R Z6731 u68 68) u82 82)⟩,⟨Z585,Z2246,(R (R Z5583 u48 48) u112 112),(R Z6941 u108 108)⟩,⟨Z1093,Z3200,(R (R Z5982 u68 68) u92 92),(R (R Z7166 u108 108) u122 122)⟩,⟨Z1413,Z3639,(R Z6234 u83 83),(R Z7587 u122 122)⟩⟩,⟨⟨Z288,(R u40 Z1935 40),(R Z5328 u86 86),(R Z6782 u68 68)⟩,⟨Z719,Z2356,(R (R Z5683 u48 48) u112 112),(R Z6995 u98 98)⟩,⟨Z1257,(R u127 Z3253 127),(R Z6054 u92 92),(R (R Z7225 u82 82) u118 118)⟩,⟨Z1505,Z3868,(R Z6446 u122 122),(R (R (R Z7681 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z406,(R u40 Z2036 40),(R (R Z5371 u86 86) u124 124),(R (R Z6837 u68 68) u118 118)⟩,⟨(R u79 Z757 79),(R u127 (R u79 Z2447 79) 127),(R (R (R Z5775 u48 48) u100 100) u112 112),(R (R Z7048 u82 82) u108 108)⟩,⟨Z1296,Z3357,Z6126,(R (R Z7278 u82 82) u108 108)⟩,⟨Z1538,(R (R Z4894 u48 48) u112 112),(R Z6538 u98 98),(R (R (R Z7768 u98 98) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 (R u1 Z1678 1) 49),(R (R Z5010 u76 76) u124 124),(R (R Z6684 u108 108) u118 118)⟩,⟨(R (R Z509 u76 76) u106 106),Z2146,Z5521,(R Z6904 u82 82)⟩,⟨Z1046,(R Z2990 u50 50),(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),(R Z7127 u122 122)⟩,⟨(R (R Z1388 u83 83) u92 92),Z3531,(R Z6190 u82 82),(R Z7442 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z1899,Z5104,(R Z6742 u68 68)⟩,⟨(R u15 Z634 15),Z2256,(R Z5601 u106 106),(R Z6961 u98 98)⟩,⟨(R Z1098 u24 24),(R Z3227 u118 118),(R Z5996 u68 68),(R (R (R Z7183 u82 82) u83 83) u108 108)⟩,⟨Z1470,Z3765,(R Z6262 u83 83),(R Z7629 u122 122)⟩⟩,⟨⟨(R Z298 u86 86),Z1941,(R (R (R Z5336 u48 48) u86 86) u112 112),(R (R Z6806 u68 68) u92 92)⟩,⟨(R u15 Z741 15),Z2366,(R (R Z5721 u48 48) u112 112),(R Z7014 u118 118)⟩,⟨(R Z1282 u81 81),(R u127 Z3258 127),Z6078,(R (R (R Z7233 u82 82) u92 92) u108 108)⟩,⟨Z1511,Z3877,(R Z6470 u92 92),(R (R Z7726 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R u40 Z2043 40),(R (R (R Z5386 u48 48) u86 86) u112 112),(R (R (R Z6843 u68 68) u98 98) u108 108)⟩,⟨(R u15 Z766 15),(R u49 Z2707 49),(R (R (R Z5785 u48 48) u100 100) u112 112),(R (R Z7067 u83 83) u122 122)⟩,⟨Z1300,Z3417,Z6146,(R (R Z7288 u82 82) u118 118)⟩,⟨(R Z1547 u86 86),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z6550 u98 98) u108 108),(R (R Z7842 u118 118) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 (R u15 Z1573 15) 63),(R (R (R Z4942 u76 76) u86 86) u100 100),(R (R Z6566 u98 98) u122 122)⟩,⟨Z469,(R (R Z2131 u97 97) u106 106),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z2808 63),(R (R (R Z5811 u48 48) u112 112) u120 120),(R Z7106 u122 122)⟩,⟨Z1305,Z3465,Z6156,(R (R (R Z7333 u83 83) u92 92) u98 98)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z5040 u76 76) u106 106) u124 124),(R (R Z6714 u68 68) u82 82)⟩,⟨(R u79 Z551 79),Z2151,(R (R (R Z5547 u48 48) u100 100) u112 112),(R (R Z6915 u82 82) u118 118)⟩,⟨(R (R Z1075 u81 81) u117 117),(R u63 Z3128 63),(R (R (R (R Z5869 u48 48) u112 112) u120 120) u124 124),(R (R Z7136 u98 98) u122 122)⟩,⟨Z1398,Z3591,(R (R Z6216 u82 82) u108 108),(R Z7484 u118 118)⟩⟩,⟨⟨Z261,(R u40 Z1925 40),(R (R Z5183 u48 48) u112 112),(R (R (R Z6752 u68 68) u82 82) u92 92)⟩,⟨Z702,Z2304,(R (R Z5636 u106 106) u124 124),(R (R Z6980 u92 92) u118 118)⟩,⟨(R Z1181 u83 83),(R u63 Z3238 63),(R (R Z6026 u68 68) u122 122),(R (R Z7197 u82 82) u108 108)⟩,⟨Z1497,Z3830,Z6298,(R (R Z7646 u92 92) u98 98)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R Z5350 u86 86) u124 124),(R (R Z6823 u68 68) u92 92)⟩,⟨(R u79 Z748 79),(R (R Z2395 u106 106) u112 112),(R (R Z5743 u48 48) u112 112),(R (R Z7036 u118 118) u122 122)⟩,⟨Z1288,(R u63 Z3273 63),(R Z6104 u82 82),(R Z7244 u82 82)⟩,⟨Z1516,(R (R (R Z4795 u48 48) u86 86) u112 112),(R (R Z6490 u92 92) u122 122),(R (R Z7754 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u127 (R u79 Z1599 79) 127),(R Z4968 u76 76),Z6616⟩,⟨Z483,Z2137,(R Z5436 u106 106),Z6886⟩,⟨(R Z889 u50 50),(R (R Z2881 u24 24) u52 52),(R (R Z5824 u48 48) u112 112),(R (R Z7117 u92 92) u122 122)⟩,⟨Z1320,Z3493,(R Z6168 u122 122),(R Z7423 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u40 Z1823 40),(R (R (R (R Z5052 u48 48) u76 76) u112 112) u124 124),(R (R Z6726 u68 68) u108 108)⟩,⟨Z579,Z2155,(R (R Z5577 u48 48) u112 112),(R Z6934 u92 92)⟩,⟨Z1084,Z3194,(R (R Z5966 u68 68) u83 83),(R Z7162 u122 122)⟩,⟨Z1406,Z3618,(R (R Z6228 u82 82) u118 118),(R (R Z7573 u92 92) u108 108)⟩⟩,⟨⟨Z282,Z1930,(R Z5314 u86 86),(R (R (R Z6762 u68 68) u82 82) u118 118)⟩,⟨Z716,Z2353,Z5662,(R Z6990 u118 118)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R u127 Z3250 127),(R Z6038 u83 83),(R (R Z7215 u82 82) u92 92)⟩,⟨Z1502,Z3860,(R Z6344 u118 118),(R (R Z7673 u92 92) u108 108)⟩⟩,⟨⟨(R u88 Z382 88),(R Z2028 u104 104),(R Z5362 u86 86),(R (R (R Z6828 u68 68) u92 92) u122 122)⟩,⟨(R u79 Z753 79),Z2401,(R (R (R Z5757 u48 48) u100 100) u112 112),(R Z7042 u82 82)⟩,⟨Z1292,Z3325,Z6118,(R (R (R Z7252 u82 82) u98 98) u108 108)⟩,⟨Z1529,(R (R Z4872 u48 48) u112 112),Z6520,(R (R (R Z7761 u98 98) u108 108) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u88 Z1646 88),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z6668 u118 118)⟩,⟨(R Z506 u76 76),Z2142,Z5509,(R Z6899 u118 118)⟩,⟨Z1023,Z2977,(R (R Z5834 u48 48) u112 112),(R Z7123 u108 108)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z3517,(R Z6182 u82 82),(R (R Z7433 u92 92) u122 122)⟩⟩,⟨⟨Z194,Z1833,(R (R (R Z5084 u48 48) u86 86) u112 112),(R (R Z6736 u68 68) u92 92)⟩,⟨Z588,Z2250,Z5587,(R Z6944 u118 118)⟩,⟨Z1094,(R (R Z3224 u118 118) u122 122),(R Z5986 u68 68),(R Z7169 u122 122)⟩,⟨(R Z1418 u20 20),Z3641,(R Z6242 u83 83),(R (R Z7595 u98 98) u118 118)⟩⟩,⟨⟨(R Z294 u86 86),(R u40 Z1936 40),(R Z5329 u86 86),(R (R Z6783 u68 68) u98 98)⟩,⟨Z720,Z2357,(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z6996 u98 98) u108 108)⟩,⟨Z1259,(R u127 Z3255 127),(R Z6062 u98 98),(R (R Z7226 u82 82) u122 122)⟩,⟨Z1507,Z3873,(R Z6448 u122 122),(R (R (R Z7687 u92 92) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R u40 Z2037 40),(R Z5372 u86 86),(R (R Z6838 u68 68) u122 122)⟩,⟨(R u15 Z759 15),(R u49 Z2515 49),(R (R (R Z5779 u48 48) u100 100) u112 112),(R (R Z7051 u82 82) u118 118)⟩,⟨Z1297,Z3359,(R Z6130 u98 98),(R (R Z7282 u82 82) u122 122)⟩,⟨Z1539,(R (R (R Z4898 u48 48) u112 112) u120 120),(R Z6540 u98 98),(R (R Z7790 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5017 u48 48) u76 76) u100 100) u112 112),(R (R Z6688 u108 108) u122 122)⟩,⟨(R Z510 u106 106),Z2147,(R Z5525 u106 106),(R (R Z6905 u82 82) u92 92)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u127 Z3063 127),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z7131 u98 98)⟩,⟨(R Z1390 u92 92),Z3536,(R (R Z6194 u82 82) u98 98),(R (R Z7448 u98 98) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1919 u97 97),(R (R Z5144 u48 48) u112 112),(R (R Z6743 u68 68) u108 108)⟩,⟨(R u79 Z647 79),Z2257,(R (R Z5604 u48 48) u112 112),(R Z6970 u122 122)⟩,⟨(R Z1100 u24 24),(R (R Z3228 u118 118) u122 122),(R Z6006 u68 68),(R Z7189 u82 82)⟩,⟨Z1471,Z3813,(R Z6270 u83 83),(R (R Z7633 u92 92) u98 98)⟩⟩,⟨⟨(R Z299 u86 86),Z1942,(R Z5340 u86 86),(R (R Z6817 u68 68) u122 122)⟩,⟨(R u79 Z742 79),Z2367,Z5724,(R Z7022 u108 108)⟩,⟨(R (R Z1283 u81 81) u121 121),(R u127 Z3261 127),Z6080,(R (R (R Z7236 u82 82) u92 92) u118 118)⟩,⟨Z1512,Z3881,(R Z6472 u92 92),(R Z7728 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R u40 Z2046 40),(R Z5389 u86 86),(R (R (R Z6846 u68 68) u98 98) u118 118)⟩,⟨(R u79 Z786 79),Z2768,(R (R Z5792 u48 48) u112 112),(R Z7070 u92 92)⟩,⟨Z1301,Z3418,Z6148,(R (R (R Z7292 u82 82) u118 118) u122 122)⟩,⟨(R Z1550 u86 86),(R (R Z4938 u76 76) u86 86),(R (R Z6552 u98 98) u108 108),(R (R Z7845 u108 108) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11654 ok11654)
