import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 909832140035276850) (lf 57349)) (node (lf 1564823) (lf 105564055535660) (lf 8707709960891962720276) (lf 1564823)) (node (lf 68723839311925) (lf 119852807847960) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605901) (lf 8265123229802647207990) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9740061028098951421956) (lf 3440961) (lf 990902975072010314) (lf 9740061028098951421956)) (node (lf 31339370061861) (lf 927843788759089210) (lf 8707755005684329529380) (lf 31339370061861)) (node (lf 963883583311200390) (lf 85769960652828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693637) (lf 963886876543598676) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3178861) (lf 765686706665242632) (lf 114908697043081)) (node (lf 35737416622121) (lf 123156242038880) (lf 882806686598234160) (lf 35737416622121)) (node (lf 113813078204559) (lf 1008923970718318632) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1004413776973873164) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 107214061027352) (lf 6936804511016068513804) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 8265069165716397735952) (lf 8707773033276978577468) (lf 9076653869361651925158)) (node (lf 134705007206611) (lf 8264961095818015064110) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664527037) (lf 909832139095752740) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3359007) (lf 1004418177973239864) (lf 1204363)) (node (lf 10805813393) (lf 95668450787374) (lf 7231871364596804927524) (lf 10805813393)) (node (lf 138551150198940) (lf 1008926169741606936) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890978005) (lf 7822347334334842257472) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 1155085) (lf 3342663) (lf 1062964968028889170) (lf 1155085)) (node (lf 1053944579064422562) (lf 963877535526600768) (lf 828753594659766310) (lf 1053944579064422562)) (node (lf 99739700883462732043010058) (lf 95660598984744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 630578720997998600) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3187075) (lf 8707691939896383438856) (lf 12013723795)) (node (lf 133602945163411) (lf 1134986279256260624) (lf 945863679390810160) (lf 133602945163411)) (node (lf 15101206735) (lf 5100699692) (lf 15101206735) (lf 15101206735)) (node (lf 16913440980) (lf 860278798225293332) (lf 16913440980) (lf 16913440980))) (node (node (lf 51129237020685) (lf 123156241842200) (lf 8117450174931155845132) (lf 51129237020685)) (node (lf 66524816023605) (lf 2953117720) (lf 9003002007648207601732) (lf 66524816023605)) (node (lf 5839151175) (lf 8265069182209072152622) (lf 5839151175) (lf 5839151175)) (node (lf 115457138689183988937637950) (lf 860288695038050342) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9463472261) (lf 3408169) (lf 891820484734795844) (lf 9463472261)) (node (lf 29140078370853) (lf 1135014320159031342) (lf 846766893926055972) (lf 29140078370853)) (node (lf 106115557171361) (lf 927827290380140572) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826911) (lf 1008919572671742028) (lf 1826911) (lf 1826911))) (node (node (lf 85771370446980) (lf 3244369) (lf 6789032397843495747592) (lf 85771370446980)) (node (lf 59926672416805) (lf 10939727948) (lf 828755793683021866) (lf 59926672416805)) (node (lf 51132458688581) (lf 100059182432296) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944442740780) (lf 1004417075240370184) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 83418980840616371656237074) (lf 89619861889040) (lf 6789140486433576091660) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 783705503087034384) (lf 990907372917112880) (lf 33538930286629)) (node (lf 120410953392339) (lf 1135012667535654956) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255135803) (lf 891794096455729172) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638221) (lf 107212853313564) (lf 6567779561946705330196) (lf 103914654638221)) (node (lf 32439015923739) (lf 5100634136) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272537) (lf 100063611633716) (lf 6510272537) (lf 6510272537)) (node (lf 9445859000902036996286) (lf 945849386612178986) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 1098986074036666436) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 8053612596) (lf 8117396144929766834212) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 864776894657495068) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 7896161339924160348238) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13892968591) (lf 3178845) (lf 6567779555349635563528) (lf 13892968591)) (node (lf 61026049810471) (lf 981901280086278228) (lf 7453331375972059414570) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 1008911876090232872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105553) (lf 105012756086796) (lf 2105553) (lf 2105553))) (node (node (lf 12282159251) (lf 954870333050617872) (lf 7305676342096147333132) (lf 12282159251)) (node (lf 65424633159703) (lf 79172890689552) (lf 8707746009480191049784) (lf 65424633159703)) (node (lf 51132995625029) (lf 117655797940268) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419804) (lf 1099000914557960212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 107215269134376) (lf 8707628896098669903892) (lf 221207)) (node (lf 9224227824150620029082) (lf 116553870114840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 1008923970718318644) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 114355585286192) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 990889780932476978) (lf 155655)) (node (lf 8191210140627507527822) (lf 113260637044780) (lf 8117450179329202356244) (lf 8191210140627507527822)) (node (lf 33538661785629) (lf 954876376337989656) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057749) (lf 9298023806540972556346) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1138699) (lf 3547567) (lf 1062972121162809418) (lf 1138699)) (node (lf 89462576903014139050622984) (lf 1008908582051905594) (lf 8707773020082839044132) (lf 89462576903014139050622984)) (node (lf 1712327) (lf 8043708243428550230044) (lf 1712327) (lf 1712327)) (node (lf 6778560549) (lf 8265123247394833252438) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 3342701) (lf 828737101985349640) (lf 936828446616682632)) (node (lf 26941055115281) (lf 138551552344184) (lf 990893079265738800) (lf 26941055115281)) (node (lf 8781650092566125297806) (lf 123153356161064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 945832893937762316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537361555) (lf 102265520603160) (lf 8707691942095406694412) (lf 10537361555)) (node (lf 1515577) (lf 8265096187314162008080) (lf 8707854098070271393852) (lf 1515577)) (node (lf 134704470319253) (lf 864786791067549742) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513900345131196) (lf 945860936114782244) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3522847) (lf 882808887433527356) (lf 1597587)) (node (lf 15100813457) (lf 878307492130979886) (lf 8707610890496253411364) (lf 15100813457)) (node (lf 516151) (lf 1135030259721961496) (lf 516151) (lf 516151)) (node (lf 121510733455517) (lf 927847084408291392) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 24740957921293) (lf 3293515) (lf 1062970465587028060) (lf 24740957921293)) (node (lf 26941055131685) (lf 1008913531800387648) (lf 936839987327270950) (lf 26941055131685)) (node (lf 129207314800843) (lf 113254932512808) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 860277697908342792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161436819) (lf 3416479) (lf 8117504215927661133832) (lf 14161436819)) (node (lf 1089973376418857106) (lf 79167790317584) (lf 936857579513495600) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 123151745187884) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 122605479002132) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 138551552344088) (lf 7748542315054057996300) (lf 85837127537679366701088780)) (node (lf 35737953443865) (lf 105557411561496) (lf 8707800062571324244042) (lf 35737953443865)) (node (lf 135804116164807) (lf 8265096203806836424750) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 1062940778773078054) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 1004413780731969604) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 107215269134388) (lf 936838887815643172) (lf 88255274378863047984037892)) (node (lf 9445602264933595545760) (lf 1008892084880769052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778319) (lf 981901273039798348) (lf 778319) (lf 778319))) (node (node (lf 5301739535) (lf 3277139) (lf 8707493781512778776584) (lf 5301739535)) (node (lf 33538124849165) (lf 954876381639639118) (lf 909820588183650346) (lf 33538124849165)) (node (lf 51132458688525) (lf 113254932578344) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 1062924286098661384) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108525670547) (lf 734172510832263184) (lf 7453223273088327909388) (lf 117108525670547)) (node (lf 64325255864357) (lf 927820693310373904) (lf 1098999263142838320) (lf 64325255864357)) (node (lf 120410819158163) (lf 123151745384492) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980598971) (lf 936830092729516052) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 981874339434151964) (lf 7453223277486374420500) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 123151745122328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120868889) (lf 1135009369000722484) (lf 8120868889) (lf 8120868889)) (node (lf 8658034785) (lf 1099000916034355242) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 936857580520210502) (lf 13355901063)) (node (lf 100617059360903) (lf 837769597188259894) (lf 7305757420083579682852) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 7084387479601361141788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942181) (lf 8043744299713359953998) (lf 942181) (lf 942181))) (node (node (lf 44531361882121) (lf 3342685) (lf 7674584199774221926408) (lf 44531361882121)) (node (lf 96218744414351) (lf 1135023667417153620) (lf 9002857878166480322602) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 116553870311464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852679219) (lf 1004400582834143244) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 8707628891700623392780) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 7896071233846752313360) (lf 8707800052675719594040) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 1135026961187029036) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792886373586534460) (lf 105014366699556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778255) (lf 119859854393384) (lf 846758097833033748) (lf 778255)) (node (lf 35738222026805) (lf 864791188308672536) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003407855819) (lf 1135026961187029044) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 129749620613168) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 1098976173398679602) (lf 1138821)) (node (lf 4362346525) (lf 117660831105068) (lf 9002956945263654748180) (lf 4362346525)) (node (lf 106115557187741) (lf 113257751363608) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 8265105217603160948794) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9597722763) (lf 3260741) (lf 1004418179583852624) (lf 9597722763)) (node (lf 32438613270539) (lf 1135009371618508858) (lf 8707800041680603316260) (lf 32438613270539)) (node (lf 14027366537) (lf 954848890963263516) (lf 14027366537) (lf 14027366537)) (node (lf 7315742795) (lf 9298167937122211463254) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3277173) (lf 936823494652854280) (lf 1204243)) (node (lf 1466419) (lf 79168327057424) (lf 891816085010481200) (lf 1466419)) (node (lf 53331750412365) (lf 864786790262095916) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 1062954524816015372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627475) (lf 10939367448) (lf 7674692288364302270476) (lf 12550627475)) (node (lf 35737953558569) (lf 1008885489422041104) (lf 8117477227315245695044) (lf 35737953558569)) (node (lf 134704470204565) (lf 8265006131814288850990) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872510601273245884) (lf 1004423674189283364) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 945859282216828988) (lf 2483101701)) (node (lf 319523) (lf 954870335063883822) (lf 7231889378995314442276) (lf 319523)) (node (lf 1564855) (lf 85767007567900) (lf 1564855) (lf 1564855)) (node (lf 139103322218653) (lf 8043744292016778559552) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 1099008059235991647) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 1135014321366990912) (lf 6789203551122010554406) (lf 33538124898341)) (node (lf 981897982089117834) (lf 95661001654312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68726792429613) (lf 1004400582565707784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004465171) (lf 3539325) (lf 6936642381429482881036) (lf 29139004465171)) (node (lf 31339638579221) (lf 864770297587630096) (lf 936859778536783920) (lf 31339638579221)) (node (lf 1712273) (lf 100063611633708) (lf 1712273) (lf 1712273)) (node (lf 135805928128694) (lf 828743701672427540) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 85837127663781805736230924) (lf 783715955829489692) (lf 8117504218126684389388) (lf 85837127663781805736230924)) (node (lf 12886417590) (lf 117653515862040) (lf 9003074068540780544074) (lf 12886417590)) (node (lf 999917328870719638) (lf 8265123225404600696878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 860285396771553322) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 945863686705791044) (lf 13221666949)) (node (lf 11074289796) (lf 113262784528436) (lf 1098968476816900132) (lf 11074289796)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 981902372551442508) (lf 1827023) (lf 1827023))) (node (node (lf 9731956875) (lf 3211609) (lf 666607514862911496) (lf 9731956875)) (node (lf 90671650296583557193433100) (lf 981897979403911246) (lf 1098971775351783466) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 8053489704) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 860268902083624972) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558702747794) (lf 89619861766160) (lf 8707601870102859120652) (lf 116558702747794)) (node (lf 64325524299797) (lf 783705503489703952) (lf 9002857882564526833714) (lf 64325524299797)) (node (lf 8929188018558074372242) (lf 981897974504865836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250171) (lf 990896931314827284) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 1134996726765027356) (lf 8707601874500905631764) (lf 8117414157133615939732)) (node (lf 138001394393267) (lf 927837185984806936) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 116553870311476) (lf 1794139) (lf 1794139)) (node (lf 17249050849) (lf 105015977410608) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 1004423676470984774) (lf 13745036271623)) (node (lf 100066766635142) (lf 1008906383028650038) (lf 8117414159328276348964) (lf 100066766635142)) (node (lf 1630279) (lf 7600923335263932383260) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8265123242996786741326) (lf 1990891) (lf 1990891))) (node (node (lf 82209907356971112272592904) (lf 3440993) (lf 9002749773083725561864) (lf 82209907356971112272592904)) (node (lf 855780147877691534) (lf 117658683899990) (lf 846774590507466800) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 954876376337989672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 846753702135431180) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893641) (lf 1134996725959720976) (lf 846753699786522636) (lf 1677893641)) (node (lf 135802102669491) (lf 927820693310636048) (lf 7748515319844572790844) (lf 135802102669491)) (node (lf 7852433477) (lf 819750793317351470) (lf 7852433477) (lf 7852433477)) (node (lf 139105067049149) (lf 1004403882979688484) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 13087211560) (lf 1062930883168043028) (lf 1319055)) (node (lf 33539064504365) (lf 102262634922008) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 7822257256844736544822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 1004403883919212594) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 882810542673657912) (lf 1138823)) (node (lf 6509830169) (lf 10939727916) (lf 747687701318516772) (lf 6509830169)) (node (lf 105565801365660) (lf 116556286296088) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718491165) (lf 981890277923455040) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476787339) (lf 3211591) (lf 1062972121565462608) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 927848738507571264) (lf 9003074047650059616292) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 8265123215508996046876) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1135026961187274842) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3408249) (lf 9002812823478508863496) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 963849490866044944) (lf 1062952873400696880) (lf 92487031301390908245950482)) (node (lf 1513262256791076940) (lf 95665565057068) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 138554908754132) (lf 1098955282677751820) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14698373275) (lf 116561319460888) (lf 7305793435686459179020) (lf 14698373275)) (node (lf 66524279136297) (lf 981870486713761816) (lf 8707800059272789360708) (lf 66524279136297)) (node (lf 1098995421161226388) (lf 1008901980485681198) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007735) (lf 1098968476817285156) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 1062952873400983612) (lf 4630618117)) (node (lf 1368227) (lf 1008913530592428078) (lf 8707628904894762926116) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 783712100156801052) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298167940976811344028) (lf 9298167925027583557696) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 702640716170477700) (lf 3457359) (lf 6124949611188743929864) (lf 702640716170477700)) (node (lf 59927477723179) (lf 117660831105100) (lf 7453331373773036159014) (lf 59927477723179)) (node (lf 44535388921925) (lf 954858784151683112) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944845590572) (lf 1004411577682149384) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465157) (lf 3441023) (lf 6125057699778824273932) (lf 29139004465157)) (node (lf 64325524299827) (lf 963849490866176016) (lf 945870276460675120) (lf 64325524299827)) (node (lf 102157552558725185994768402) (lf 102262634922028) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615731) (lf 882810540257738772) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230797) (lf 837759151358033948) (lf 9003074034455920082956) (lf 121506572230797)) (node (lf 12886417590) (lf 3490021400) (lf 12886417590) (lf 12886417590)) (node (lf 6510272597) (lf 1135002771931463726) (lf 6510272597) (lf 6510272597)) (node (lf 2023615) (lf 882798991828877354) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 1004423676336767044) (lf 4764803079)) (node (lf 30239321546759) (lf 123156241842228) (lf 8117369123332002562084) (lf 30239321546759)) (node (lf 1614019) (lf 8043564128240474112028) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 1135026961187029068) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11745222795) (lf 3440987) (lf 9002677715489687502856) (lf 11745222795)) (node (lf 90673421238059478307602444) (lf 113262784872526) (lf 8707691958588081111082) (lf 90673421238059478307602444)) (node (lf 59929625468997) (lf 102262634922024) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958097) (lf 738667311078342668) (lf 1958097) (lf 1958097))) (node (node (lf 1237015) (lf 878307490117713936) (lf 6936723446222775697420) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 8264925050528321617936) (lf 8707709980683172020280) (lf 93091568025198314593337364)) (node (lf 6241820755) (lf 1008922871206674476) (lf 6241820755) (lf 6241820755)) (node (lf 68727329366109) (lf 1062930883168428052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 107214597963816) (lf 6567806583544469602324) (lf 270363)) (node (lf 138001260109995) (lf 100059182432280) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 138546787221556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 107758515421232) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9739988966106397196292) (lf 3522875) (lf 1099000917913403462) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 1135014320695902262) (lf 7674728330355460833316) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 927827290380402716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990819) (lf 9298167932724164952142) (lf 1990819) (lf 1990819))) (node (node (lf 82209907429036952849055752) (lf 3539297) (lf 6936723444023752441864) (lf 82209907429036952849055752)) (node (lf 8781505959233624260750) (lf 1008926176385433690) (lf 990889780730806320) (lf 8781505959233624260750)) (node (lf 131405666967755) (lf 963886874261880872) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 891789698409218060) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 13086556184) (lf 990868890009862156) (lf 1269787)) (node (lf 100617327796375) (lf 79172890886160) (lf 8707755018878469062716) (lf 100617327796375)) (node (lf 51132995510293) (lf 1008901980485484590) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224653533) (lf 882795693293994020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269903) (lf 10939170860) (lf 9002812830075578630164) (lf 1269903)) (node (lf 68723570860077) (lf 105561169854488) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555817037) (lf 954863182198439990) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244301) (lf 882803389875388466) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 936846585403932722) (lf 90117)) (node (lf 1826967) (lf 107215269134380) (lf 9002857866071852417044) (lf 1826967)) (node (lf 35738221912093) (lf 123151745384472) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398229021) (lf 864793388137316410) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 9731907719) (lf 3473729) (lf 1004423676739420234) (lf 9731907719)) (node (lf 26940786647049) (lf 954865386523361338) (lf 7674755351953225105444) (lf 26940786647049)) (node (lf 14027382981) (lf 1134992876326453276) (lf 14027382981) (lf 14027382981)) (node (lf 7315693605) (lf 9298122900026426048596) (lf 7315693605) (lf 7315693605))) (node (node (lf 114909770817677) (lf 3244397) (lf 6936741458422261956616) (lf 114909770817677)) (node (lf 26941189333009) (lf 123158389522528) (lf 891813885987192880) (lf 26941189333009)) (node (lf 131405532717199) (lf 117655797940264) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415253) (lf 936825694683004940) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959644179) (lf 13086654488) (lf 7231952416195958210572) (lf 3959644179)) (node (lf 9076653869361651925142) (lf 927820696129224720) (lf 9002920938456868274236) (lf 9076653869361651925142)) (node (lf 121510330785941) (lf 7822257252446690033710) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664395965) (lf 1004413778584485924) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1062972119954849848) (lf 1335435)) (node (lf 12953329821) (lf 819750800632234030) (lf 7453232293481722200100) (lf 12953329821)) (node (lf 138551351550108) (lf 119854821228568) (lf 138551351550108) (lf 138551351550108)) (node (lf 139103322218715) (lf 7896134310629814681664) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 15944059559947) (lf 3162443) (lf 1098993770618060882) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 981890282822516800) (lf 846767993437683750) (lf 1053937981793255562)) (node (lf 99740291179273090748661770) (lf 3490021416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 860268901815189512) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161207443) (lf 3219847) (lf 8707709954294892953608) (lf 14161207443)) (node (lf 837769598262853778) (lf 702640709391581200) (lf 990899676335603760) (lf 837769598262853778)) (node (lf 1712335) (lf 113254932578348) (lf 1712335) (lf 1712335)) (node (lf 2023543) (lf 1004393986301149204) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 123158389325848) (lf 8707745985290935238668) (lf 51131384569877)) (node (lf 31339638497305) (lf 95660598951960) (lf 9003074065242245660740) (lf 31339638497305)) (node (lf 5839151127) (lf 927837188803641390) (lf 5839151127) (lf 5839151127)) (node (lf 2105595) (lf 882796792805621798) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 1004411581708681284) (lf 10000343173)) (node (lf 24741763391493) (lf 107214597963828) (lf 882795691481890852) (lf 24741763391493)) (node (lf 141300197728441) (lf 954848888547016732) (lf 141300197728441) (lf 141300197728441)) (node (lf 794719) (lf 113257751363660) (lf 794719) (lf 794719))) (node (node (lf 85771571798148) (lf 3162451) (lf 6936606350433440595976) (lf 85771571798148)) (node (lf 33538393350157) (lf 13087211596) (lf 846770192460939306) (lf 33538393350157)) (node (lf 59928551710789) (lf 102258474123304) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484331) (lf 945830694914506760) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840614172431630340) (lf 10939293740) (lf 6936714439023520940044) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 79168327221264) (lf 1062964968028782640) (lf 33538930286613)) (node (lf 133605092925651) (lf 113254932774956) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599027) (lf 1004411578487455764) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 927831143905607708) (lf 6789140490831622602772) (lf 121506840682637)) (node (lf 67623924949035) (lf 113254932512792) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120885273) (lf 864793387331960884) (lf 8120885273) (lf 8120885273)) (node (lf 8658067577) (lf 990896932791222314) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 1098986069003329604) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 13087211572) (lf 8707691955289546227748) (lf 88859811120685952419553314)) (node (lf 11953940565911115702338) (lf 85767007666204) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1153045214564843680) (lf 8043735292514105196622) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 6789140484234552836104) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 1008922875703066708) (lf 7674692304856976687146) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 105561169854504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462198480) (lf 122604942131212) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14429642899) (lf 963859940119330832) (lf 7674611223571009454092) (lf 14429642899)) (node (lf 93694038668630720082395158) (lf 7084387473004291375120) (lf 9002893914660080746552) (lf 93694038668630720082395158)) (node (lf 64327672045651) (lf 1135024762163740716) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 860278799299035172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 13086851112) (lf 9002776801278559600660) (lf 221199)) (node (lf 9224227824150619963546) (lf 117653515960344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 117655797940276) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 122609505796144) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1004423675128807474) (lf 155659)) (node (lf 1318945) (lf 113262784528428) (lf 9002893894868871446548) (lf 1318945)) (node (lf 68723570810925) (lf 963883575726948376) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555767837) (lf 1135009369000869946) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 2885787659) (lf 3178821) (lf 1098989367538212938) (lf 2885787659)) (node (lf 10920724719606218145800) (lf 1008913531397734458) (lf 9002920925262728740900) (lf 10920724719606218145800)) (node (lf 14027382921) (lf 8265069172313467502620) (lf 14027382921) (lf 14027382921)) (node (lf 7986798663) (lf 981902374564741206) (lf 7986798663) (lf 7986798663))) (node (node (lf 936836693155233932) (lf 3285391) (lf 846751500763267080) (lf 936836693155233932)) (node (lf 35737416605713) (lf 79167521751056) (lf 1062950674377408560) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 1135030259721961512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 990896930777956364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537361547) (lf 107214866432024) (lf 7231970430594467725324) (lf 10537361547)) (node (lf 35737953558581) (lf 8043744265628499492880) (lf 9003074060844199149628) (lf 35737953558581)) (node (lf 134705007206597) (lf 7600923345159537033262) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345000124) (lf 945846088077295652) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 891816086688284732) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 95668450983982) (lf 765702099828031524) (lf 15101075617)) (node (lf 516143) (lf 138546787581976) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 9298086860234290741312) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 42333143965709) (lf 3342667) (lf 1062972122370768988) (lf 42333143965709)) (node (lf 33538393350187) (lf 105564055994432) (lf 990883183661023270) (lf 33538393350187)) (node (lf 120410416439435) (lf 123151745122344) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 1004392885984198664) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 6051198665889813790732) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 783705503087001616) (lf 990900775847247920) (lf 8929061901273685835922)) (node (lf 14027448465) (lf 8053489708) (lf 14027448465) (lf 14027448465)) (node (lf 16577880279) (lf 860285395295158292) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 89620666974236) (lf 8117477196528920117260) (lf 85837127663781805736280084)) (node (lf 66524816023593) (lf 5100601368) (lf 8707809069770579001418) (lf 66524816023593)) (node (lf 118211661586583) (lf 954858786567913518) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105535) (lf 1098983323579875366) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 936856487451033668) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 10939367476) (lf 945846087204601892) (lf 88255274414891845003001860)) (node (lf 1153027620231151776) (lf 85769960390684) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 1008922871206674508) (lf 1843423) (lf 1843423))) (node (node (lf 5301723147) (lf 3293523) (lf 9002641686692668473352) (lf 5301723147)) (node (lf 59927477723173) (lf 954876383787122766) (lf 936842186350526506) (lf 59927477723173)) (node (lf 59928551710733) (lf 116553870114856) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 1098983321566609416) (lf 1958123) (lf 1958123))) (node (node (lf 117108525670533) (lf 89619861667856) (lf 7674584201973245181964) (lf 117108525670533)) (node (lf 64325255864341) (lf 963849490866208784) (lf 1099008059235991600) (lf 64325255864341)) (node (lf 133605361377491) (lf 8053686316) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 945860935041040404) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 1008895937198424092) (lf 7674584206371291693076) (lf 121508719730829)) (node (lf 94905178124558541550600218) (lf 8053424152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967193) (lf 954868679756480564) (lf 8120967193) (lf 8120967193)) (node (lf 8658034753) (lf 105015306240048) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 1004417079401119814) (lf 13356032135)) (node (lf 819750800901554310) (lf 864791194952532022) (lf 7453331372673524531236) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 8264979100320919928860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 8265105228598277226574) (lf 942183) (lf 942183))) (node (node (lf 44533509398541) (lf 3318163) (lf 7748371176069194350600) (lf 44533509398541)) (node (lf 131403384971431) (lf 981902379597906006) (lf 8707773023381373927466) (lf 131403384971431)) (node (lf 1695823) (lf 117653516156968) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 860288693293219852) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910037) (lf 1008913528579162128) (lf 9002776796880513089548) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 8265006115321614434320) (lf 9002956965054864048184) (lf 93696104730988573316399126)) (node (lf 6241820741) (lf 123153356161068) (lf 6241820741) (lf 6241820741)) (node (lf 139105067245789) (lf 122606552743972) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 123156241842216) (lf 882786895388868628) (lf 86441664369572614215221262)) (node (lf 35738222026797) (lf 100060658843672) (lf 35738222026797) (lf 35738222026797)) (node (lf 120410684874907) (lf 123153356161076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 134153237332016) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1099000916571226162) (lf 1204357)) (node (lf 6509830173) (lf 119857706909740) (lf 9003001981259928535060) (lf 6509830173)) (node (lf 139101174472891) (lf 1135020364117164056) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556749) (lf 8265123232001670463546) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 10403029131) (lf 3293509) (lf 990906273606893648) (lf 10403029131)) (node (lf 58827831877675) (lf 105564055633984) (lf 9002947946860493013028) (lf 58827831877675)) (node (lf 1613961) (lf 8043744272225569259548) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 1135024762164019286) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3309941) (lf 990866690986606600) (lf 3422724115)) (node (lf 32439284441139) (lf 864770297587499024) (lf 909830483788398640) (lf 32439284441139)) (node (lf 44535523155985) (lf 95662612267052) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434528969722038816768052) (lf 1062926485121916940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14698111123) (lf 13086851096) (lf 7748479264659274694668) (lf 14698111123)) (node (lf 35737953558553) (lf 85764859985944) (lf 8707773037675025088580) (lf 35737953558553)) (node (lf 1098999269653364932) (lf 864786794020339758) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056891) (lf 1062939679261450276) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 1004418178241675324) (lf 4630585349)) (node (lf 352291) (lf 963865988708352046) (lf 7305676355290286866468) (lf 352291)) (node (lf 1564847) (lf 1008892084880736284) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 963875881427320896) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 1099008066416705644) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 113260637044812) (lf 6936777503711955402790) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 864786790262095912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 59930162339885) (lf 882810539452432392) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 29139004497941) (lf 3359103) (lf 7231790286609372577804) (lf 29139004497941)) (node (lf 64325255864371) (lf 79169937801232) (lf 990902974870536240) (lf 64325255864371)) (node (lf 15101206673) (lf 102259682132012) (lf 15101206673) (lf 15101206673)) (node (lf 8121131065) (lf 1004403881905946644) (lf 8121131065) (lf 8121131065))) (node (node (lf 86322065875085) (lf 89620667072540) (lf 8707800028486463782924) (lf 86322065875085)) (node (lf 12886417590) (lf 123151745089560) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568553951382) (lf 981880384332185646) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 1004403883382341674) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 945863680263340100) (lf 13221798021)) (node (lf 11074289796) (lf 116561319460916) (lf 6936777502612443775012) (lf 11074289796)) (node (lf 581699) (lf 783712102170083356) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1008923970718318668) (lf 1843297) (lf 1843297))) (node (node (lf 9731956871) (lf 3277145) (lf 6567707497755597504520) (lf 9731956871)) (node (lf 90673421238059478307651620) (lf 1008919577168183374) (lf 6789203553321033809962) (lf 90673421238059478307651620)) (node (lf 59929625501773) (lf 100060658843688) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943791) (lf 666609717040283660) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558232961156) (lf 819744752043212816) (lf 9002749775282748817420) (lf 116558232961156)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 7453367409167124955186) (lf 64324987297813)) (node (lf 8929206032956583854226) (lf 1008919572671741996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846119099) (lf 990873288258060308) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 10939105320) (lf 9002749779680795328532) (lf 8117414157133615939724)) (node (lf 103916399583387) (lf 954858784151683096) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 119852807847988) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050817) (lf 103360468844592) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 22541129293831) (lf 3391803) (lf 1062958370959122502) (lf 22541129293831)) (node (lf 819750800901554310) (lf 1008913531129298998) (lf 8707709969688055742500) (lf 819750800901554310)) (node (lf 56630151012359) (lf 8043645193033766928412) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925315) (lf 981897976518230094) (lf 1925315) (lf 1925315))) (node (node (lf 82209907429028706310520840) (lf 3473761) (lf 747672308155727880) (lf 82209907429028706310520840)) (node (lf 1071961176664260774) (lf 117660831383638) (lf 882803388063301680) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 963883575726948392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 882810539720867852) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 1135014318145765392) (lf 882782497342357516) (lf 3825410069)) (node (lf 101717107859607) (lf 954842291477512208) (lf 8707746011679214305340) (lf 101717107859607)) (node (lf 5704818709) (lf 837765192095268910) (lf 5704818709) (lf 5704818709)) (node (lf 141304224719085) (lf 860290893927120932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 138549404860456) (lf 1098959680723877908) (lf 1564833)) (node (lf 33539064504349) (lf 105558217064472) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 864791189114060854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 860290894866645042) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1004410481391730744) (lf 1204359)) (node (lf 4362346513) (lf 13087211564) (lf 6567788577942053109796) (lf 4362346513)) (node (lf 138551351550138) (lf 981902372551442456) (lf 138551351550138) (lf 138551351550138)) (node (lf 105181121531399715726983244) (lf 1008911876090331200) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 13624270987) (lf 3227975) (lf 1098992666073096272) (lf 13624270987)) (node (lf 102816082649227) (lf 954868685058244672) (lf 765703199339659302) (lf 102816082649227)) (node (lf 50033081294923) (lf 9298140883638609985564) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 1135030259722158176) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 3424633) (lf 7231952413996934955016) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 981863889643962384) (lf 1098981670956531760) (lf 92487031319405306755432466)) (node (lf 12396644407632502292496) (lf 1135002771930857516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16913441010) (lf 1099000914021089292) (lf 16913441010) (lf 16913441010))) (node (node (lf 8043618171440365453450) (lf 117658683621400) (lf 7453367388276404027404) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 1008892084880637976) (lf 8117513256112264724548) (lf 66524279136281)) (node (lf 9003002017000365523092) (lf 95665565302830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007727) (lf 1099000915631702052) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 1098983325056270396) (lf 2483200005)) (node (lf 1400995) (lf 95668451344430) (lf 9002776810074652622884) (lf 1400995)) (node (lf 96718788228421268288241696) (lf 85765396987932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 954876376337989708) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 702640716170477700) (lf 3490127) (lf 6272523563778688778248) (lf 702640716170477700)) (node (lf 59926403964941) (lf 119857706909772) (lf 8707709970787567370278) (lf 59926403964941)) (node (lf 51132727140427) (lf 1008901980485435432) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429720636300764741676) (lf 909801897895477256) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801187861) (lf 3473791) (lf 6272631652368769122316) (lf 46732801187861)) (node (lf 29140480991253) (lf 1008885487810969616) (lf 990906273405468720) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 105558217064492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615723) (lf 882786897200971796) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730843) (lf 864780749122306076) (lf 6125057704176870785044) (lf 121508719730843)) (node (lf 1573049) (lf 100059182366744) (lf 1573049) (lf 1573049)) (node (lf 8120885333) (lf 837769590141796404) (lf 8120885333) (lf 8120885333)) (node (lf 1958111) (lf 891806191083634730) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3326257) (lf 1062957277017636932) (lf 4765048839)) (node (lf 56628540153895) (lf 123158389325876) (lf 9002812838871671652388) (lf 56628540153895)) (node (lf 1630403) (lf 8264925057125391384604) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 123153356161100) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13892706443) (lf 3473755) (lf 6125057697579801018376) (lf 13892706443)) (node (lf 1433647) (lf 1135020366734786638) (lf 9002839863767970807850) (lf 1433647)) (node (lf 51132458639373) (lf 105558217064488) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105581) (lf 1004392886252634124) (lf 2105581) (lf 2105581))) (node (node (lf 3691192343) (lf 89619861962768) (lf 765688905688498188) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 783705508053106704) (lf 7453367412465659838520) (lf 93091568025198314593222676)) (node (lf 5704933445) (lf 116556286296108) (lf 5704933445) (lf 5704933445)) (node (lf 68727329366077) (lf 1062972117538930708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 102265520603176) (lf 6936741465019331723284) (lf 270359)) (node (lf 138001260044443) (lf 105557411659800) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357895706) (lf 1008919572671742004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 108858027065392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 936859779543466058) (lf 9740061023700435124228)) (node (lf 31339370061863) (lf 864793393975787578) (lf 8707745998485074772004) (lf 31339370061863)) (node (lf 12027736550504384708614) (lf 954848888547278876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1597603) (lf 1135020364117508174) (lf 1597603) (lf 1597603))) (node (node (lf 79724190736521) (lf 3162467) (lf 7231871349203642138632) (lf 79724190736521)) (node (lf 26941189365801) (lf 119859854639194) (lf 1062947375842476080) (lf 26941189365801)) (node (lf 114912858300559) (lf 1008922871206674472) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1004411577950584844) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378259) (lf 10939105304) (lf 1062926485121531916) (lf 1946378259)) (node (lf 135801968418983) (lf 7822347307946563190800) (lf 9002902924058358759484) (lf 135801968418983)) (node (lf 64327672045589) (lf 95665565106222) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224653501) (lf 1004410480049553444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564827) (lf 100066497314860) (lf 8707691946493453205524) (lf 1564827)) (node (lf 68723570860061) (lf 113254932774936) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 8265069186607118663734) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293453) (lf 1004410480989077554) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 1004418177570586674) (lf 155653)) (node (lf 1564815) (lf 10939367468) (lf 7453367392674450538516) (lf 1564815)) (node (lf 68723839311917) (lf 8053686296) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605853) (lf 7600923351756606799930) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 9731907717) (lf 3506497) (lf 1062960575552520266) (lf 9731907717)) (node (lf 31338833158153) (lf 963872585778118714) (lf 7748542328248197529636) (lf 31338833158153)) (node (lf 1630405) (lf 7822347314543632957468) (lf 1630405) (lf 1630405)) (node (lf 7852564549) (lf 8265123246295321624660) (lf 7852564549) (lf 7852564549))) (node (node (lf 720655664502898824) (lf 3260781) (lf 7674611221371986198536) (lf 720655664502898824)) (node (lf 35737416622097) (lf 1135030262339436640) (lf 909828284765110320) (lf 35737416622097)) (node (lf 8781650092566125297862) (lf 1135024762163740712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329415221) (lf 1004417075508805644) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6107127827) (lf 100066497314840) (lf 7453313345080875483148) (lf 6107127827)) (node (lf 9076653869361651826838) (lf 9298086833846011674640) (lf 8707800054874742849596) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 8264979110216524578862) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127525053) (lf 936838888822538276) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3473695) (lf 1099000916973879352) (lf 1597579)) (node (lf 15100813469) (lf 837765199141748782) (lf 7674593222366639472676) (lf 15100813469)) (node (lf 532543) (lf 1135026961187029016) (lf 532543) (lf 532543)) (node (lf 123709890977949) (lf 8043708263219759530048) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 24740152582155) (lf 3195211) (lf 1098993765584724050) (lf 24740152582155)) (node (lf 1053944578863022218) (lf 981891934036115520) (lf 882796790993518630) (lf 1053944578863022218)) (node (lf 99740291233316286277107722) (lf 105557411594280) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 666607518017028104) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3375485) (lf 9002857859474782650376) (lf 12013756563)) (node (lf 1089973376620322978) (lf 702640709660016656) (lf 1062957271447273520) (lf 1089973376620322978)) (node (lf 14027448465) (lf 116553870114860) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 860280997248581652) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 10939727896) (lf 9002893890470824935436) (lf 51131384569869)) (node (lf 66524279119913) (lf 3489988632) (lf 7748569370736682729546) (lf 66524279119913)) (node (lf 7986667591) (lf 7896161322331974303790) (lf 7986667591) (lf 7986667591)) (node (lf 2105591) (lf 1004411579695415334) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 909834889686761540) (lf 11074084997)) (node (lf 55528357437477) (lf 102265520603188) (lf 891802890870849572) (lf 55528357437477)) (node (lf 869299194305118368) (lf 963856087935975452) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778331) (lf 1135020364117164108) (lf 778331) (lf 778331))) (node (node (lf 1171471) (lf 3195219) (lf 7231754255613330292744) (lf 1171471)) (node (lf 59927477755949) (lf 138549404860492) (lf 882798990016774186) (lf 59927477755949)) (node (lf 42336231399437) (lf 105557411659816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913375466) (lf 990866691188293640) (lf 16913375466) (lf 16913375466))) (node (node (lf 83418980840616371454885892) (lf 89619861536784) (lf 7231862344203410636812) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 864770297587662864) (lf 1098993765584617520) (lf 64325524332597)) (node (lf 118211795902611) (lf 116553870311468) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599019) (lf 909832138022010900) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 954870333855924252) (lf 6936714443421567451156) (lf 103914386137229)) (node (lf 94902964506261946789871642) (lf 116553870049304) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967253) (lf 954865381221548084) (lf 8120967253) (lf 8120967253)) (node (lf 8658067553) (lf 1004423674591936554) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 1099000917779185732) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 138549404860468) (lf 9002839860469435924516) (lf 88859811084653856798556166)) (node (lf 11953868503918561476612) (lf 85769960456220) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 843877) (lf 8265096221399022469198) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3277149) (lf 6936714436824497684488) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 1008922877850550356) (lf 8117414162626811232298) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 1135012667535654952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 860285394758287372) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 7748398199865981878284) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 864770298393133072) (lf 7674755362948341383224) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 1008926169741606956) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 1004393987374891044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 113262784528424) (lf 801722100888240148) (lf 778267)) (node (lf 9224227823600260169882) (lf 123151745187864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 1008926169741606964) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 122610311200816) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 1062954527366152242) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 116559171977260) (lf 9002947938064399990804) (lf 2214830105)) (node (lf 68723570810909) (lf 981897974504865816) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 8265069188806141919290) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 5033271307) (lf 3195205) (lf 1099000918181838922) (lf 5033271307)) (node (lf 1400875) (lf 102265521111098) (lf 7748569349845961801764) (lf 1400875)) (node (lf 1630345) (lf 927827293198991388) (lf 1630345) (lf 1630345)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663))) (node (node (lf 936836693155233928) (lf 3482023) (lf 882780298319101960) (lf 936836693155233928)) (node (lf 35737416572945) (lf 79167790186512) (lf 1098979471933243440) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 138546787581992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300565) (lf 990868890211549196) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12550643867) (lf 105564055535640) (lf 7305757406889440149516) (lf 12550643867)) (node (lf 31339772813337) (lf 8265105194513416765456) (lf 9002902928456405270596) (lf 31339772813337)) (node (lf 121510330671253) (lf 7822284274044454305838) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513899808129212) (lf 1004418176631062564) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1004411581171810364) (lf 872488965)) (node (lf 1335331) (lf 927837191689322542) (lf 6789167521225479897124) (lf 1335331)) (node (lf 1581247) (lf 85764860084252) (lf 1581247) (lf 1581247)) (node (lf 139103322218709) (lf 7896161332227578953792) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 42334217707533) (lf 3375437) (lf 1098999263142862940) (lf 42334217707533)) (node (lf 26941055131661) (lf 107215269593152) (lf 1062940778772693030) (lf 26941055131661)) (node (lf 129207314768011) (lf 8053424168) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792478765) (lf 105012487651336) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3473789) (lf 666609713886167052) (lf 1220629)) (node (lf 33538930286643) (lf 79168327188496) (lf 1062958370958917680) (lf 33538930286643)) (node (lf 1843409) (lf 954863182198259756) (lf 1843409) (lf 1843409)) (node (lf 16577880247) (lf 1004400583371014164) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 107212853018652) (lf 8707773006888699510796) (lf 85837127663781805736280076)) (node (lf 66524816023577) (lf 113254932480024) (lf 9002956974950468698186) (lf 66524816023577)) (node (lf 135804116164759) (lf 8265105211006091182126) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056439) (lf 1099000915765919782) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 936856481008582724) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 13086851124) (lf 990882084149395492) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 1134992876326191132) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827035) (lf 116556286296140) (lf 1827035) (lf 1827035))) (node (node (lf 5301723143) (lf 3342675) (lf 6051198663690790535176) (lf 5301723143)) (node (lf 59926403915789) (lf 963883580894396494) (lf 990885382684278826) (lf 59926403915789)) (node (lf 51132727140421) (lf 119852807651368) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 1098953083654496264) (lf 1958095) (lf 1958095))) (node (node (lf 85771907383428) (lf 89619861700624) (lf 7748371178268217606156) (lf 85771907383428)) (node (lf 33538661720085) (lf 1008885487811002384) (lf 7453331380370105925682) (lf 33538661720085)) (node (lf 8929206034056162730178) (lf 138546787221548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 945837291984273428) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 1008913529384468508) (lf 7748371182666264117268) (lf 6936696433977169445004)) (node (lf 103916399648939) (lf 864786790262095896) (lf 103916399648939) (lf 103916399648939)) (node (lf 1549304248956272724) (lf 105561169854516) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8657838145) (lf 122607492284464) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 945864779774967878) (lf 7305658333200028598407)) (node (lf 100067236438178) (lf 878307492667850806) (lf 7674692301558441803812) (lf 100067236438178)) (node (lf 14295801989) (lf 9297996768450533867548) (lf 14295801989) (lf 14295801989)) (node (lf 942187) (lf 963883578008715342) (lf 942187) (lf 942187))) (node (node (lf 44533509398537) (lf 3375457) (lf 8117306057544056471560) (lf 44533509398537)) (node (lf 131403384971407) (lf 1008923975214694486) (lf 8707800044979138199594) (lf 131403384971407)) (node (lf 44535523139655) (lf 123151745384488) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1004403881369075724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 89619862323216) (lf 801717702841729036) (lf 1677910025)) (node (lf 101717107957927) (lf 864770301345923088) (lf 7305793462074738245692) (lf 101717107957927)) (node (lf 7852499029) (lf 1135030259721961516) (lf 7852499029) (lf 7852499029)) (node (lf 139105067180253) (lf 1004400584444756004) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 123158389325864) (lf 936830091722620948) (lf 1319067)) (node (lf 35738222026781) (lf 100063611633688) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675210) (lf 1135030259721961524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 134148203995184) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 860290895269298232) (lf 1335429)) (node (lf 2214797329) (lf 123156241842220) (lf 9003074038853966594068) (lf 2214797329)) (node (lf 139100906021021) (lf 963886874261880856) (lf 139100906021021) (lf 139100906021021)) (node (lf 51132995575837) (lf 927847081589702720) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11476770955) (lf 3342661) (lf 1004423677142073424) (lf 11476770955)) (node (lf 32438747488267) (lf 107215269232704) (lf 8707854084876131860516) (lf 32438747488267)) (node (lf 1712265) (lf 8265105201110486532124) (lf 1712265) (lf 1712265)) (node (lf 7181262891) (lf 1008926171352268890) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3252619) (lf 1062924286098276360) (lf 5570207763)) (node (lf 32439284424723) (lf 79169937670160) (lf 936852081955274800) (lf 32439284424723)) (node (lf 53331750412305) (lf 954858784151683116) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676543674628493180980) (lf 1062972117002059788) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 113260637044760) (lf 8707709956493916209164) (lf 12550627467)) (node (lf 66524816023607) (lf 85767007469592) (lf 9002920942854914785348) (lf 66524816023607)) (node (lf 990909030104334484) (lf 9298023799943902789678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056879) (lf 1062972118612672548) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 990895278490615868) (lf 1409392645)) (node (lf 417827) (lf 981880387217866798) (lf 7453250307880231714852) (lf 417827)) (node (lf 1581121) (lf 85769960357916) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520916) (lf 8265123235300205346880) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 86321394720907) (lf 3359055) (lf 5460866824533992112136) (lf 86321394720907)) (node (lf 59926403964965) (lf 116559171977292) (lf 9002839861568947552294) (lf 59926403964965)) (node (lf 1053962173196812426) (lf 95662612267048) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792233005) (lf 882780300131205128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 3383707) (lf 7453151215494289850380) (lf 46731190542357)) (node (lf 33538661834789) (lf 927820693310341136) (lf 1062960569982206000) (lf 33538661834789)) (node (lf 1728595) (lf 954865381221548076) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 860290892853379092) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 819744752848519196) (lf 9002956940865608237068) (lf 103914386186389)) (node (lf 12886417590) (lf 8053391384) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568553853078) (lf 1008901982096457774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 846770194809847850) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3457327) (lf 990899682979577924) (lf 1105927)) (node (lf 1368103) (lf 117660831105076) (lf 7453286336677250744356) (lf 1368103)) (node (lf 614467) (lf 7600842270470639566876) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 117655797940300) (lf 6510321745) (lf 6510321745))) (node (node (lf 11745239183) (lf 3359067) (lf 7674512142180183867400) (lf 11745239183)) (node (lf 90673421238059478307651596) (lf 1008919579315667022) (lf 6936777505910978658346) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 100063611633704) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 1004384090159480844) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 837759150552727568) (lf 6272640659568023879692) (lf 954848892909928580)) (node (lf 93089501971846011145191444) (lf 783705505100316688) (lf 9002920932959310135346) (lf 93089501971846011145191444)) (node (lf 8929206034056095482002) (lf 113257751363628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 1004423673115541524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 13086588968) (lf 747678905225494548) (lf 8117414155484147122316)) (node (lf 138001394393259) (lf 1008901980485435416) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 123151745384500) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105569) (lf 122608163455024) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13745036271621) (lf 3440955) (lf 1062972120894373958) (lf 13745036271621)) (node (lf 26940786663461) (lf 107214598504502) (lf 9002857874867945439268) (lf 26940786663461)) (node (lf 12027736550504854511682) (lf 8265006121918684200988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925283) (lf 9298140911126400680014) (lf 1925283) (lf 1925283))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 6567788562548890320904) (lf 82209907429036952849072140)) (node (lf 1071961176664260750) (lf 1135024766928781398) (lf 891810587452260400) (lf 1071961176664260750)) (node (lf 100949364644900102929432590) (lf 1008919572671741992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 882782499154460684) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410057) (lf 107212852920344) (lf 909804095509233676) (lf 3825410057)) (node (lf 135802102669479) (lf 963849490866470928) (lf 9002893916859104002108) (lf 135802102669479)) (node (lf 7852433429) (lf 864786790262145070) (lf 7852433429) (lf 7852433429)) (node (lf 141304224719069) (lf 1004406082002976804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 138551552344104) (lf 6936777493816350752788) (lf 1826977)) (node (lf 68723570860085) (lf 927847081589604376) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 864791192066850870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 1004406082942500914) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1004413779926663224) (lf 1335431)) (node (lf 6509830161) (lf 138549404860460) (lf 6789149506826970382372) (lf 6509830161)) (node (lf 1135012671898730652) (lf 1008923970718318616) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105180088500219139439820828) (lf 105561169952832) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 11476885643) (lf 3260743) (lf 990907373118521426) (lf 11476885643)) (node (lf 129205167055019) (lf 954870336271843392) (lf 6936741474914936373286) (lf 129205167055019)) (node (lf 50033081278475) (lf 1008892086491807772) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 105015977697340) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3449251) (lf 7453313342881852227592) (lf 12013707411)) (node (lf 102816619585683) (lf 1008885487810838544) (lf 909834881834975280) (lf 102816619585683)) (node (lf 1513254010252525584) (lf 102258474123308) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16443654356) (lf 860277698713649172) (lf 16443654356) (lf 16443654356))) (node (node (lf 1286173) (lf 117660831105048) (lf 7674728317161321299980) (lf 1286173)) (node (lf 35737953542185) (lf 85769960259608) (lf 9002956971651933814852) (lf 35737953542185)) (node (lf 1098999269653250196) (lf 7822347324439237607470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007711) (lf 105014500917286) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 1099000917242314812) (lf 4630683653)) (node (lf 1466531) (lf 107214061633582) (lf 801730896981262372) (lf 1466531)) (node (lf 96718788228421268288176160) (lf 864776894657429532) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135028616763703452) (lf 963883575726948428) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 79174300680324) (lf 3539279) (lf 630578717843881992) (lf 79174300680324)) (node (lf 33538393350181) (lf 123156241842252) (lf 7453367402570055188518) (lf 33538393350181)) (node (lf 59928820162635) (lf 95665565057064) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845393964) (lf 1004413776705437704) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 738667307924226060) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 79172890591248) (lf 1062963868517138480) (lf 64324987412517)) (node (lf 102158438020455122562727954) (lf 1008911876090232876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 1004410478975811604) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 878307490923020316) (lf 6272631656766815633428) (lf 88521223348365)) (node (lf 1531963) (lf 102258474057752) (lf 1531963) (lf 1531963)) (node (lf 5839167513) (lf 864791188308672564) (lf 5839167513) (lf 5839167513)) (node (lf 1958079) (lf 1004411579963850794) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 1062957271447494724) (lf 9597689991)) (node (lf 30239724199943) (lf 8053489699) (lf 6936804524210208047140) (lf 30239724199943)) (node (lf 1663171) (lf 783712105122873372) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 1135030259721961548) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11745222791) (lf 3490139) (lf 6272631650169745866760) (lf 11745222791)) (node (lf 26941189349415) (lf 1135020368882270286) (lf 7231970447087142141994) (lf 26941189349415)) (node (lf 59928551661581) (lf 927847081589604392) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941713) (lf 860280996711710732) (lf 1941713) (lf 1941713))) (node (node (lf 5838675991) (lf 927831143100301328) (lf 6789167508031340363788) (lf 5838675991)) (node (lf 1499191) (lf 864770297587728400) (lf 7674728341350577111096) (lf 1499191)) (node (lf 7852433491) (lf 1135023662652096556) (lf 7852433491) (lf 7852433491)) (node (lf 68727329235005) (lf 1098983322371915796) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 107214866432040) (lf 7453250299084138692628) (lf 270351)) (node (lf 7010609527555859234970) (lf 5100699672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825607806998102042) (lf 113257751363636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 122609103093808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 1004417079669555274) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 878307492936286266) (lf 7453376408669798318116) (lf 26940786663433)) (node (lf 14430101703) (lf 981870486714155036) (lf 14430101703) (lf 14430101703)) (node (lf 133056612024482) (lf 8043744303011894837332) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 114908697059469) (lf 3309923) (lf 7674593206973476683784) (lf 114908697059469)) (node (lf 35737416622125) (lf 1135026963804553306) (lf 1098976173398310960) (lf 35737416622125)) (node (lf 114912858267791) (lf 116556286296104) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 909832137485139980) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378251) (lf 13086588952) (lf 1098955282677366796) (lf 1946378251)) (node (lf 135801968320663) (lf 7896134284241535614992) (lf 7674755365147364638780) (lf 135801968320663)) (node (lf 64327135043605) (lf 1135002771930906670) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224522429) (lf 891802892548751396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 107214597963820) (lf 7305757411287486660628) (lf 1826971)) (node (lf 35738221977645) (lf 116553870311448) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555816989) (lf 927841586850152502) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 891810589130145842) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 990896933328093234) (lf 286725)) (node (lf 1826959) (lf 13086851116) (lf 7748515297854340235284) (lf 1826959)) (node (lf 68723839311901) (lf 138546787221528) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767885) (lf 8265006138411358617658) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 79174032212100) (lf 3522881) (lf 1062960569982378058) (lf 79174032212100)) (node (lf 31339370061833) (lf 981886984287633466) (lf 8117477209723059650596) (lf 31339370061833)) (node (lf 13356277897) (lf 7896134290838605381660) (lf 13356277897) (lf 13356277897)) (node (lf 7852564517) (lf 1008922872817385556) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674566190327676371080) (lf 3309933) (lf 801715503818473480) (lf 7674566190327676371080)) (node (lf 35737416605737) (lf 1135030264486920288) (lf 936849882931986480) (lf 35737416605737)) (node (lf 8191291231262545068174) (lf 1008926169741606952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 945860934504169484) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 107214597963800) (lf 7674674273965792755724) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 7896161305839299887120) (lf 8707809062073997606972) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 837765196256067630) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345131228) (lf 1004417077119418404) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3490079) (lf 882810542942093372) (lf 1335443)) (node (lf 12953329809) (lf 864786796906020910) (lf 8117315080136474017828) (lf 12953329809)) (node (lf 516155) (lf 123153356161048) (lf 516155) (lf 516155)) (node (lf 139103053766869) (lf 8265069192104676802624) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 42333143932939) (lf 3244363) (lf 1099000918718709842) (lf 42333143932939)) (node (lf 8633913991695749628042) (lf 1008911880586788928) (lf 909818389160394790) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 5100634152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1004384089891045384) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161240211) (lf 3391869) (lf 7453367386077380771848) (lf 14161240211)) (node (lf 1089971177395601554) (lf 702640711807500304) (lf 1098986069003108400) (lf 1089971177395601554)) (node (lf 15101206735) (lf 117653515960364) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 105013292957716) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 13087211544) (lf 7674755338759085572108) (lf 85835946946058649289785356)) (node (lf 66524279119897) (lf 100059182333976) (lf 8117504252211544850506) (lf 66524279119897)) (node (lf 5839052823) (lf 8043735274921919152174) (lf 5839052823) (lf 5839052823)) (node (lf 2105583) (lf 1004423674323501094) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 909834883244310596) (lf 13221568645)) (node (lf 29139809902597) (lf 105564055535668) (lf 909817289648767012) (lf 29139809902597)) (node (lf 1153027620231151800) (lf 981870486713892892) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 963886874261880908) (lf 778327) (lf 778327))) (node (node (lf 3154255887) (lf 3227987) (lf 8117197971152999383048) (lf 3154255887)) (node (lf 59926672416781) (lf 138551552344140) (lf 891806189405732906) (lf 59926672416781)) (node (lf 59929625469003) (lf 5100699688) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 1004423672310235144) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 107212047581200) (lf 7305649320498383061004) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 79169937834000) (lf 1062970465587003440) (lf 31339638464533)) (node (lf 133605361361107) (lf 117653516156972) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599003) (lf 909808494965243924) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 963877533110681628) (lf 7231862348601457147924) (lf 121506572181645)) (node (lf 94905178124558541550665770) (lf 117653515894808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256153) (lf 102262634922036) (lf 6510256153) (lf 6510256153)) (node (lf 8658067521) (lf 1062942977796333610) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 909835982755938374) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 138551552344116) (lf 7231970443788607258660) (lf 88859811120682653817520134)) (node (lf 11953940561512599404548) (lf 1134992876326256668) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 876645) (lf 9298113889528636407886) (lf 876645) (lf 876645))) (node (node (lf 26939175837705) (lf 3293533) (lf 7231862342004387381256) (lf 26939175837705)) (node (lf 91277957943849737030778894) (lf 116561319755860) (lf 8707709972986590625834) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 113254932774952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852679251) (lf 801717705861644300) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 981874338628845584) (lf 8117333081340843999244) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 7600923328666862616592) (lf 8707773031077955321912) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 119854821228588) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852565098911132447113276) (lf 860280998322323492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 117660831105064) (lf 828743699055116308) (lf 188431)) (node (lf 1548349) (lf 8053489688) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 119854821228596) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 129755190755376) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1098983324385181746) (lf 1106053)) (node (lf 2214830097) (lf 117658683621420) (lf 8117513229723985657876) (lf 2214830097)) (node (lf 68723570745373) (lf 1008919572671741976) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555702301) (lf 8043735281518988918842) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 5033517067) (lf 3227973) (lf 945870277333106768) (lf 5033517067)) (node (lf 32438747504683) (lf 107214866939962) (lf 8117504231320823922724) (lf 32438747504683)) (node (lf 1712325) (lf 7896161312436369653788) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 1008923972329013334) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155217544) (lf 3178869) (lf 909801896485978120) (lf 936836693155217544)) (node (lf 11215908654132681310224) (lf 783705503086870544) (lf 882808885621522480) (lf 11215908654132681310224)) (node (lf 1712209) (lf 95661001654316) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 1004423672578670604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14698127515) (lf 107215269134360) (lf 7453331359479384997900) (lf 14698127515)) (node (lf 66524279136309) (lf 963849493148254224) (lf 7674755369545411149892) (lf 66524279136309)) (node (lf 134705007206549) (lf 8043645202929371578414) (lf 134705007206549) (lf 134705007206549)) (node (lf 9335178535360133824700) (lf 990896932388569124) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 936852082962071612) (lf 1409359877)) (node (lf 303139) (lf 954858789453594670) (lf 6936741473815424745508) (lf 303139)) (node (lf 1564859) (lf 864776894657396764) (lf 1564859) (lf 1564859)) (node (lf 123709890928797) (lf 8265096213702441074752) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 42334217805837) (lf 3391821) (lf 1099000919389798492) (lf 42334217805837)) (node (lf 59926672416811) (lf 1135012670153392192) (lf 1098969576328527910) (lf 59926672416811)) (node (lf 1053962173398212802) (lf 138546786959400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 59930564993069) (lf 74773166424072) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 15944596496403) (lf 3506557) (lf 6789068428839538032652) (lf 15944596496403)) (node (lf 31339638579237) (lf 819734300642836496) (lf 1098987168514752560) (lf 31339638579237)) (node (lf 15101206673) (lf 1008906378532012076) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 860288693830090772) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 89620667007004) (lf 9002920912068589207564) (lf 85837127663780156267462668)) (node (lf 66524279021593) (lf 116553870016536) (lf 8707854105766852788298) (lf 66524279021593)) (node (lf 1108007568553951430) (lf 963865985822670894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 105014769352746) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 1004417079266902084) (lf 11074183301)) (node (lf 1351842) (lf 113260637044788) (lf 1062939679261065252) (lf 1351842)) (node (lf 1597507) (lf 783712100559470620) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1135023662652096588) (lf 1827031) (lf 1827031))) (node (node (lf 5301985295) (lf 3178841) (lf 6124985639985762959368) (lf 5301985295)) (node (lf 59927477723149) (lf 963883583041880142) (lf 1062942977795948586) (lf 59927477723149)) (node (lf 59928820162629) (lf 123151745187880) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958063) (lf 1099000913752653832) (lf 1958063) (lf 1958063))) (node (node (lf 954848892909928580) (lf 783715955024183312) (lf 8117306059743079727116) (lf 954848892909928580)) (node (lf 64325524299813) (lf 79172890624016) (lf 8707709977384637136946) (lf 64325524299813)) (node (lf 8043744303020015894674) (lf 963883575726948396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250203) (lf 1004418175557320724) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 107212853674012) (lf 8117306064141126238228) (lf 8117288054694580748428)) (node (lf 103916399648923) (lf 95662612267032) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549291054145634328) (lf 1135012667535654964) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105597) (lf 105015708942384) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3506487) (lf 990900776048754758) (lf 1122313)) (node (lf 95668720124038) (lf 954870335600754742) (lf 7748479277853414228004) (lf 95668720124038)) (node (lf 116561454579844) (lf 864776895462899740) (lf 116561454579844) (lf 116561454579844)) (node (lf 106994141370981130044981282) (lf 9298122896727891165262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82208726765350394861289480) (lf 3408225) (lf 8707601867903835865096) (lf 82208726765350394861289480)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 828760191729549360) (lf 131403384938639)) (node (lf 61028197556295) (lf 8053686312) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 860290892316508172) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 107212048367632) (lf 828739301008605196) (lf 31337759285257)) (node (lf 101717107957911) (lf 9298023783451228373008) (lf 7453367414664683094076) (lf 101717107957911)) (node (lf 6241820693) (lf 138546787581996) (lf 6241820693) (lf 6241820693)) (node (lf 139105067180221) (lf 860288694903832612) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 10939727912) (lf 990873288056373268) (lf 1319063)) (node (lf 68723839311931) (lf 102259682131992) (lf 68723839311931) (lf 68723839311931)) (node (lf 8191345281055680184474) (lf 138546787582004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 860288695843356722) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1004406083345154104) (lf 1597573)) (node (lf 4362346521) (lf 123158389325868) (lf 6272640672762163413028) (lf 4362346521)) (node (lf 139101174472861) (lf 1008922871206674456) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 963875879145537600) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13624254603) (lf 3162439) (lf 1062963868517261392) (lf 13624254603)) (node (lf 58827831894059) (lf 927847087293972544) (lf 9003001990056021557284) (lf 58827831894059)) (node (lf 114362498449544) (lf 963856090218020892) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040960235) (lf 9298167939321234718810) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570453523) (lf 3375481) (lf 1098953083654111240) (lf 5570453523)) (node (lf 63225878470707) (lf 927820693310210064) (lf 990895278289027120) (lf 63225878470707)) (node (lf 53331750395921) (lf 1008901980485435436) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 1098983321835044876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111115) (lf 113262784528408) (lf 9002857861673805905932) (lf 14698111115)) (node (lf 31339772715033) (lf 927827290380009496) (lf 8117504248913009967172) (lf 31339772715033)) (node (lf 1098999269653364884) (lf 954858784151928878) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056863) (lf 1098983323445657636) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 1004423675799896124) (lf 2483134469)) (node (lf 1351843) (lf 1008901984982138926) (lf 7674611236765148987428) (lf 1351843)) (node (lf 96716463925156082222497824) (lf 1134992876326158364) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1008927827197329564) (lf 9298140903429819285568) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 86321394720901) (lf 3408207) (lf 6051162634893771505672) (lf 86321394720901)) (node (lf 33538124898317) (lf 116561319460940) (lf 7305757421183091310630) (lf 33538124898317)) (node (lf 8634058124478159274122) (lf 927837185984806952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 891787499385962504) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801155093) (lf 3408255) (lf 8707529812508821061644) (lf 46732801155093)) (node (lf 33538661834773) (lf 954842291477217296) (lf 1098989367538040880) (lf 33538661834773)) (node (lf 102158438020456222141603906) (lf 1008908577555300396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 1004406080929234964) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 878301993364799516) (lf 8707854071681992327180) (lf 103914386186381)) (node (lf 1515702) (lf 95660598984728) (lf 1515702) (lf 1515702)) (node (lf 9076798001593970114710) (lf 9298167915131978907694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 882810541734133802) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 990899676537126980) (lf 2617319431)) (node (lf 30239724216359) (lf 119857706909748) (lf 7674647265562168016932) (lf 30239724216359)) (node (lf 680003) (lf 7822203199355556839452) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1008926169741606988) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13892722831) (lf 3391835) (lf 8707529810309797806088) (lf 13892722831)) (node (lf 90673421238057828838834188) (lf 113260637388878) (lf 6936804527508742930474) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1008908577555300392) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958125) (lf 860277698176778252) (lf 1958125) (lf 1958125))) (node (node (lf 116558702747780) (lf 864780748316999696) (lf 6789149493632830849036) (lf 116558702747780)) (node (lf 93091568025198314593337380) (lf 7822203192758487072784) (lf 9002947954557074407474) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 981901273039798316) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 1062954525352886292) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 95668450738216) (lf 6936723450620822208532) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 95665565057048) (lf 102816351084699) (lf 102816351084699)) (node (lf 104575551798932480008470554) (lf 8053686324) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105537) (lf 107764957872176) (lf 2105537) (lf 2105537)))) (node (node (node (lf 22541666230281) (lf 3473723) (lf 1098987168514957382) (lf 22541666230281)) (node (lf 31338833174565) (lf 1135007172595253302) (lf 7453367401470543560740) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 9298023790048298139676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990851) (lf 1008919574282502222) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849072136) (lf 3514795) (lf 6789149491433807593480) (lf 82209907429036952849072136)) (node (lf 1071961176664227982) (lf 1008926174237950042) (lf 936846584397054000) (lf 1071961176664227982)) (node (lf 114912858300615) (lf 113257751363624) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 1004410478438940684) (lf 16577880243) (lf 16577880243))) (node (node (lf 84626873552489231146975240) (lf 10939072536) (lf 936825693676109836) (lf 84626873552489231146975240)) (node (lf 135802102669463) (lf 1008885487811264528) (lf 7453376421863937851452) (lf 135802102669463)) (node (lf 64327672045637) (lf 954858784151732270) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224719037) (lf 882810541331480612) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 95668450738220) (lf 7674647256766074994708) (lf 1269911)) (node (lf 33539064438813) (lf 963875879145439256) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 9298023804341949300790) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 882810542271004722) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 936849883938816056) (lf 1597575)) (node (lf 6510092321) (lf 138551552344108) (lf 6936723459416915230756) (lf 6510092321)) (node (lf 1135012671898730652) (lf 117655797940248) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121531399715726983196) (lf 1135012667535753280) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 13624500363) (lf 3293511) (lf 1004423677276291154) (lf 13624500363)) (node (lf 837765199679471754) (lf 963875884313002048) (lf 801731996492890150) (lf 837765199679471754)) (node (lf 99740291233317385855918146) (lf 9298167905236374257692) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 134153237332063) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3506553) (lf 7674674271766769500168) (lf 14161191059)) (node (lf 133603213631667) (lf 79172890460176) (lf 936856480001851440) (lf 133603213631667)) (node (lf 1513262256791060496) (lf 105557411659820) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 138554908754132) (lf 1004392886789505044) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 33537050976269) (lf 119859854393368) (lf 7748515293456293724172) (lf 33537050976269)) (node (lf 35737953542169) (lf 1134992876326060056) (lf 8707854102468317904964) (lf 35737953542169)) (node (lf 1761367) (lf 8043708253324154880046) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 860285396503117862) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 891820491177246788) (lf 4630814725)) (node (lf 1351717) (lf 1135002774548742190) (lf 828752495148138532) (lf 1351717)) (node (lf 96718788228421268019740704) (lf 85767007600668) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135030266232471708) (lf 981897974504865868) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 85771571798154) (lf 3211601) (lf 6567671468958578475016) (lf 85771571798154)) (node (lf 26941055082509) (lf 123158389325900) (lf 801734195516145706) (lf 26941055082509)) (node (lf 44535388921869) (lf 1135002771930857512) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824868412175078228012) (lf 936823495659749384) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 6567779557548658819084) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 1134986279256391696) (lf 1098992666072973360) (lf 64324987412501)) (node (lf 102158438020456222074355730) (lf 105561169854508) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 891817739512496148) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 89620667269148) (lf 738671705970737172) (lf 121506840682645)) (node (lf 33539064487979) (lf 105557411594264) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967255) (lf 954863182198259764) (lf 8120967255) (lf 8120967255)) (node (lf 1827007) (lf 936842187357421610) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 1062972120760156228) (lf 10134560903)) (node (lf 56628540203047) (lf 10939727924) (lf 7674674287159932289060) (lf 56628540203047)) (node (lf 1728707) (lf 837755296490618908) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 138546787582028) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 13892706439) (lf 3539291) (lf 738665108900970504) (lf 13892706439)) (node (lf 25841409253391) (lf 963886881576763476) (lf 7305757423382114566186) (lf 25841409253391)) (node (lf 59929625468941) (lf 963875879145439272) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248919761) (lf 765688908842614796) (lf 17248919761) (lf 17248919761))) (node (node (lf 5838921751) (lf 954852740864573456) (lf 6936741460621285212172) (lf 5838921751)) (node (lf 31339772796967) (lf 1008885487811067920) (lf 7748515317645549535288) (lf 31339772796967)) (node (lf 5704933397) (lf 1008923970718318636) (lf 5704933397) (lf 5704933397)) (node (lf 68726792364093) (lf 1098959680724262932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 105564055535656) (lf 8117333085738890510356) (lf 778273)) (node (lf 9224227824150620029098) (lf 113254932578328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 116556286296116) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 114362027737136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098951421958) (lf 3408193) (lf 945866978798223434) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 102265520750650) (lf 7674737337554715590692) (lf 31338833174537)) (node (lf 13893165191) (lf 1008892084881031196) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 8265105231896812109908) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417976457) (lf 3342691) (lf 8117315064743311228936) (lf 88520417976457)) (node (lf 26941189365777) (lf 1135026965952036954) (lf 846777889042399280) (lf 26941189365777)) (node (lf 131405532717255) (lf 981902372551442472) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 909804096918732812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 95668450738200) (lf 6936777489418304241676) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 8043708236831480463376) (lf 7748542341442337062972) (lf 7010591510958326464662)) (node (lf 121510330785989) (lf 7822239238048180518958) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664527069) (lf 1004411579561197604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 102265520603180) (lf 7748479269057321205780) (lf 1237135)) (node (lf 35738221977629) (lf 117653516156952) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294605) (lf 8265105215404137693238) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375377) (lf 1004411580500721714) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p35207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec60e54fb8d9619f2a7cc1890055246e48e891aa9ef0184a7ac043010d53ce26184dd235d53c6228803d025e11a418c94ef821e222aa76d20b0abe4e72a75c451007a050ca518468a9d300ac11094e781a2062c10454e588be11642cc54e3a64e47cc2b39344a9c327c44d3807712dd537e22e86a70cf9537600f827087c310bc1f050cf80c2021a85cd0f9219e067c85c405380a611baa6dc11f0aa5536600b801f010d535e00d8086a9ab0184138454d8c9a193c2a64319846a0c62a69c2c5059e44f22a8c45f023e1542a68c74907c151163e79444a99f1f4c22454cd88be15423fac8eb0fe9532e997933709da4cfa136c23904d9532606382e487c710bc1f154c7885e1d241f154c5831a074aa61c6a7013e0a92a60c7c30e121d8a17bc43305ed52fe17994bd8da619f2232c45108c90a66119808b053152ee29687d50cc5211e15d8846a25f05d40b8912ea9731f6422651b7a97252ec8d084c3236d52eea5c94bb0982468aa5dc4c7297346b48d584d9233552de26a84d1097e4e42a5ad4b5221203a48b754b581d603b486054b3a3ce05c488454b1871652c4a598dbd075a3702a59c39307363732a58c38b17ce2f641ca8bdaa95b013c0a647e988aa1a543f494aca73f1324262939ea95f00e4a5454ad8466023c14c54ab8e421bc42ca54a98d0211aa423c4dd0d021a4c2288233011600e414c884708d5529e4758892901f23ac40754a58f021c6aa51c895102321ec40854a180a6094aa4fc42d0fb208ac224549d8fb208ac9f1549b81aa042aa4cc417292f1f4c9f154958f8e10eaa49c22727c5524622884cf0d02119aa18c67f006250c2464c8c91055523e37485750226050c18c948d821e2022a30c22928c1521e3ec9486a91705c42ba8142821f248442e4109821e07c40845489846e013c12854878c9608ac331548581ae041a910c28304fa4882a41d24304f24a92a40c1290aa90d9e2148366a8ff00cc233807928fb1fc4446544d884a5132a3dc03308cd51e622d806501c21202a3bc36d1be951d60258252a8e7025c2585471831e062c258546f8c9e4fa40158189041151b643e8851926a2142a35c17123ab46fc13c91d4a8d3190c32b81a928cf23bc40bc929102d51963a287430cf9518e113946181aa0432061d249255209e488840bf817e0044061426f847209baa2bc097096537d611c8df4a7534cf42619330a7334ea49cc9457271d4ea69d484c5098646ca9d4d3a909ba469aa2fc42d089951760f180f4a8b71d1c315878ca8b306042ed54578996130c8ce45098ca203842845455812e12d2a29c74b0a8e17c2a28c643043e513432b944f910a23d647b88f4a89b087c21f544b80924fd401554498e82061c1e45447885e1d44a22c6cb0f81510e325862f0cbd5106326842f0ea61f020ebc0d5044e04120eac1d503da075aa1fc33f0afa044c0a2543d87520e5c6f9543b8d1a016c23d5439a78e50de03d9435905a1fc649187f0a8671b3c3715431845e50be1a782cb049950b6024814ca8570474a1354298a5e4fcaa13c049038a0532a12c7490f81508e0e580c0a8431f3c3c3541f920620baa0ec75909be1afaa0dc7dd111550661178037059a0932a0bc69305761aeaa0ac0b9036606f41045413911e240e48a8902a823070407f80b8a81f0d3ca05c75b0e29211ea058846a81b1cbc0b483829147228ca05c9211115092601c823305661a2412454098d0a00f42be846aa80f1b6c36b87c0a80b1bec3a98328a8071a1c1a9824ca8031cbc0b485b2901b20c4485880ca7ff1b3437153fd8d9e0bda0abc7470be105460ab801302a143269fe82c1057e43229fed0b7058e43ba9fdc09501714fe60fa81ef0b661f042a186a50cf94fce32586628d8311749f946bd86e6019c13846678d82199c35e53f7a7ea05329f9c6a7013e12ca003c007000a4fca9fac11b02320822284c6d50a110bd621982f48f23194436a850c8f1f1e3c3d18790a79f08f49e753f38dd20c6241ec6510a111fb63f6883c913f23ac44f48979242228a3eec7dd112d22c648688b09153116445453f18d261a4491a48c99242211a44cc7df1149217e26393228fcb1f9446447df8fbe226241cc8391246217a3f4c4a30fd221229f7c923107122a62c8846e85e310cc17847e98fd222a241bc921106d094e11b8252a7db0864321851700ee195c07c93eb91e620164868804a7d3058c0b3802aa7cf05940b0802aa7cb193406b80d3005615242f885ef0d4612ca9f1c42d08954f863a3818f0be14f7e063830501ed4f7635a80ad09c937d6035827097d31044111844a887b109421e438b871637d41d3838f17d137d61c58df5071a2fe21c5c3a107160e7c5f653dba2d2456c16692cea2d30b0415f82a922d14f6689e924f057648aa9ebc23905d20a7a9ead29924a20b1c8a953d3859a0b048be53d18b8e17142dc8c1ea79f04743798326a79b07bc0fb81d2a797301472d85c11ca94f260c5818f09694d9e9e4936709ba4d6a9e4c4cb098a4d829e3c22f049109ce11c831f04e54f168bf9143067a465a9e1c7ab0f4606341f053c1a4820cf497853bf80c6019c10453bd809a11ba9ddc04902a9483e2ad856b241d4ee6228857308c94ede9db93b9005a00c489553b9a76e433401b90b4a76f00bc01a803b216d4ed615c82c5059648aa9d9c21f0875) (ReplayFast.packedGroup 6 0x193c2d9437f88620dfa1c1c43107052fa62178be8865708f41954325847a0c92194c23d06510a9e11d82a68903116c24044b388ba12ca25ac45d0969154e22f85528b5f193c2d745b18c9e16c2223c42d088d11262168448888b10b4222465f8c96197a2fac64d0be917c632685f08bdf19342f745f38c9a17ca9e4c45d27911976325865c8cb7192c32d46618c961982a06c45b2a21153622f854ca80308eca61467b8cf653729ebc22329314a5e3279400a4cb10c4a0646bd84721af2381c051115104be0978d2b088233446f78be70cc61c846ef8703108b539c928830916c1198e5f3951f076e10446e38d2b088210b45318a5f19a22114a998663243205240a581b506e6545c104412f825e2f9a875c0ab1bad04be097844b98ca37bc3908ddf02a204d438191d2825f547c1db8c65088210b43728cd1025e112c8759219239a49665b091cf861234aa8e6ca5f2a6a020ca9b94f71bd617046f1872f02d21514a9d50ebaa3e0edc632820d088237bc39c837506e643ac5b094bb1bd61f14308825122af190ca0085410b6a14d46f3847d030217646ee88d50a2a24d48ab50ebaa3e1136030842d29ee1082225c12d08821b946f793d706da112c5b0807721c21ba438d90f08897547ca9a8deb0c22547c0b8953721c243b437494f0825f547c1db8c6519a237bc225812f23760db48e086e90dd6474c8e685810cbe54748e7412f876e3194097804329ae0532225c6e51bde112c8dd836d23821ba438d91d2889704bc5b0807721b60db487086e90dd643c42c490ea825f547ca9a8deb0c2254dc2c48583244e4a5c1b686e924b1001e6f78007089654ac226812f23863dc490e8be7085a05c4871954104461044aa187211bbe15d4932554394be510c6f585c11bc65354a00940d0a8a150c1945541a43a2f9c0b890e300c23194a2f82271a562d8404380a900824502a7bc08529ed54fe09a8ddeaa7b0434a81c06304dd04bea95800708820edc6f7844b089a2f9c2168cd1025e10446958dc70cc621143908ddf29ce2d8418491bf0aea4942a73d51f2a6a171c6f5484580de1cfca8f94431bd6190ca738b6106120a242e088451bc62434a00854111b614d46f385fb030e1762a73d51f010a020ca218deb14c6297c2e095371bc615140b494e68cc754cc8df817121bd04be5f3951f08820edc632812f0e42377c09a91bb23a60dd41b985c70b7a15c46f58de3238e198c24185b4825f319422083b717ce10b46688def025e34ac210950316c20c240549219227a54e60308041010d540e6f7812f2a3e021404194f7aa6a37ac5318a5f2a6e17046f1854502d200ac0ca9502a2af23b432b485d89ae1d92097c5572a3e0d7453093d706da455c5b08077219a4384097831910c22174a5d88eb1242375c6f588cb121e18642e0853b0e2643b487594f18b0243c29ebd1bb02e2436a8abc5572a3e0d748ab90cd21c253c4a9b90e70afe375c30c90eca2af547c8ab865f1bd618440b891cea2af547c0b895370b0215fc8e99157238d113621693d7243a53dc113844ca9ef2f9ca7b8cd0a9d318346eb53d788820edc5f3842d14c6297c66893d70086547ca9c814d02a61044a218deb04a2010c0a9814d28021cbc0b4854329d254ee1948386aa732f9ca8f80430036047ca9b8086aa3f193c325951f1bc54f5e5f38d2b2a66486486f807716c254c420881c51b8e075c0828d7b01a24f5c147922aaa633194a988150aa6f50046f185c11bd654d62978662aa633dac86f9531249a197ca8e553385f60c246bd8b610a62518aa98c58f0b1a49448ab9242aa57112c6688dcd1a560c1ca94c3bb247d546e08f8154912714c4a1942518b82378a003c44b04a210b42238007089654ac1288be70e4237bc1db951b06ba155c90f91c506da494c089831910c223ac449952924ce00f423455298b161614a94552fa94611a2a95c7211bde163c2c48251085a54ac224949f24c2088c6f5861118c954ae5f383b72a3654a67ba94011bc617046f5822b0cbd0946a948dee800f37bc128844b000e54a421684472a522f9c1db835d06da546c93a91c524a6044c18c885d1242243c38981352a55210e48e8842800f2f9c6689529085a001c224822729ef53dc5b0952d80ee438a003d5292a36001aa95d51918c9001e1db836d06ba54a493a92532a3205442ab8713121e244c49088eb10ba224c18c800708d204449338051029954a66e683bb24ba54862028d2a90db2474436551d8c2237aa8abc5712a4142e603b91088897297c127425194be5474225947504a2455c02290f72542039c5b085310211112e85c804f08960eeaa90c0332a4d112e668842d29262d845f38077089607c4111814d2a42006c04390f2aa4f1c4ca92c469294e244aa91c11329d542e65f383bb2a32319452f8cd129262d8403b90b8aa430c0c9fe8d7aa17351d4128804521715476a8e921caa3f17046f5483f90a220faa8ecdef243e0eeca8dd51918ca103c695551984464f8aa8bc0632a1e09baa8ac6c30cf953a6a7b806129d1539ea73802aaa27065c0ab42ef8f820bbc104551180d61202a87c0dd01b200aa234c45108d1543600b8252aa1718b432f5509a3de4c5c0cf9178aa0f15742ba8571240d541621980d527f9540e0688208aa03084c47c81ab103f222440f54ff8e920f7aa7ec5c90b8a)) (q (ReplayFast.packedGroup 6 0x2172a85c22529b953fe4138422a9db51ec5b04827800e37bc413805f29d953de0c78de6a9db3344632948f28be08ac1138deb0c2252566688be716c201dca34910922260e5c2e385c102e637046ef8de3292a4342413c00729da017e111945e80bb017402f82088fcf1f9c41354ed99a237bc0038c65291e2f9ca2f822b299337ac91f8611072e4934a648dc0a9a71b3428554c98b8e17040b98ddf1bc652548df54bf83c606b2a5dc0b9295f006404354a98d0a549aa4ac583252d523ea2f822724b1001e00383baa90711f42da47298e7a2472386c0c901ed001e6f780070e1a1ca4a34942999a209546958845082250a4a41548b815a375aa14cbe728520edaa41c7211bbe49442b68575249a07248df5429a88637ac2e08de302d221e639792970a860e1c09483288e53093c66882551a5621142208be721be01dca358b61039250a492694e91bd51c360038729049e319412a8441085a33445f383b710f24734128870c90f337bc43c94590e1951ee28b8dd68e53093c3945469808a094a128d4dd1bd609442e0864f1bc5455e36782f28e530edc5f38c65000e0954220842d1bde3344a8f872928d209440a88ddf026a46fa128c20d1bde09445b094dd1bd61f1430885c11bc605a4397929722ae150439e8de6a8d3001c8e6c25519a221e6695884585f60c246bd950516c1210643c88f88e532f9c12a946921be54c4a35428982521bf419440078712001c12782888e1b37bc3908ddf0e1a4942331c72906d10a261448d2b08820e246f78cd10cc62f9c3908ddf0e1a2112226c00f00360552144cc651bde2f9c144872102a2377c386813523a50a265f3951f076e3194220842d1bde3344a3d828924324964128d4292a6e47346f5854304a10a266688def18ca2f9c1db947b00de547c220838907ce01842268b61010e011ca5d8deb0f8a1844a3f924305121a04342884112221da2a3fd1cf19a151ee220945928d354cc6955459aa3e437c03b817116c246fca1495371bd6160c308924ca7f308ec9fc53e581a24f92177c43305dd50560249414a8a310cca5f5445846a523aa1fc21328d15076228947ea82308e4a8b540faa0e53b2910d2212905500e017948aa7bf1a1ca0753b98cfe5072212c42528a14ece325950aa73f132c9cf493f89ba52ba49ec74528891fa604787e892770b2ca6949398856532249ac23928c924a62129494924f1144a54492388a251ea490c7d70dc524763229458922b00eca01490d8082504247bc03d287d10fe212843e85c710ac17144a788aa129a475c21b27bd195e321865688eb114c23a447b88a611ea1b4c42906d1099e118826684c708c4131426584620992130c23104c10b9621582e489471154251436b88520daa1b2c42906c90d8e2148362878f109c1e342e788560b9a125c22f04950936117824c863708d418d48dd884a4eca21dc425087510e62128438886f109421b446788a2119a444c03d2771118e228846288d71144235453b88ae14ea23bc45308ed11e622984788a6f115c29b453f88ae14fa29cc4570a71175e32285d68bb719142ed44f38c9213ca411c8891045221e444888690f3222443c4859911221620f5c8f703d5207647b881c916723dc45948bb91ee22ea43dc8f711b9201e47b8806801b21ec006485b90f6216a41ac87b10691ff643d87fc8fef21ec3fb486390f6218a3f3c8eb0fcd239e47588e68ff723ac3fd48cb91d6232a45cc90d117121564868854909f24344274867923a219a488c929124d235e49488d6915f24a44574873925221ca432c92910c92136494884c91f724d447d47eb926a1faa46ac93511a922d649a88b490e324d44384869926a21a2485c90b1221239648588e491a7242c46948e3922a238a460c9151181229e48a88a68ff324543fc48d19246234245fc923117d19be490866e8fb724843ed48c39242230a3d0c93b0f4124de49f87a0926724dc3d048ff927a1e8247ec9390f4123ee49987a08cdf23ec337482991fe19ba413c8fd0cdd07ae41381ea904b20940f54823905207aa410c82303d51fae41081ea801b1fac00647e78fce00323f1c7e300191f863f0800c8fb71f6c006542f845e19fca1754f180a2163423743c5884e0f121e4c42707910f2e21383ca8bbb19142ee45d98c8a1762278c64909e113d632484f48943115425044a588aa129224fc455093d14f622b853ca41f15cc90754e78c9a544aa6fc42f29fd055e3268156a9bb192ca5d54cf885a533aa5cc22b2971535611c94d4a77b11649de405388b2014aa6dc23b29bd534621794d0a9af117ca6d54c38f9a5132a4dc227293551c622e9470a8e71174a3954818dfa5202a2ac45d28a950262289408a8331a0ca0c5443844a510aa02c23d280951262139448a8af1174a2b543b88a650eaa29c64d28a54ff621993fca7c318ac9f042f388660bca17cc43305f1093e11b824e8a1b1944286429f84760a7a151c23b05450a8611d82a0a93311749de45ed8c9a17b2237c45908dd12de22e84b68963117425844af88ba12ba283c6510a0d141632885048a171944285438188620e021c2c43107090e1e218838687cb10bc1f243df885e0f7a1eec42f07b909c611c8270854b08ec1524323847a0c8a193c23d064d155622f85548a9f117c2a7426b847209aa2dbc64f0b6d16d632785b48b67) (q (ReplayFast.packedGroup 6 0x2d84055820f000e1f5c9f1844703da07bc0f8838917ce0edc43c8d7b27fa09548e7807701f2200c421828a90f301dc0038303018e4fb407c87950f8a1ffc6f7885105c624e414682550b8e1704a638ddf10f2378aac5c20f2b0e5252ac4c0c7060a03d2ac3c4031a55561630887c50cad560e39f83caab031a74150557f857e458aabec7c72af710f43b29579922221faabbc21b061602b449855759b9a0c2c6955573851e0f2aab8c2f105ee1b4c152556f8a5a45daab6c835112955ae42887feaad314b4a1955678e82126c2ed55658fa2545aaa5c0cf09e9551e287865aaa771d4c2fa53b38bea17cc2a0863ea4c3452c8b182a922ed298618280c71261297602480ba926310f4a7480f4908b034c08644e98eca11ce40f8930848b0b348b1417b830e1d041e54007848a05ec9d98deb19a20f9c6eb800718ca105c6e68d2b043e0c1caa54007848a05ec3e78007276637ac66883e70426183c2398dcd0f9a525432b828111f2221c46e4473a76637ac3078213048a05ec3e7800707ce104c6958dc7015e05fc0d688151036205c438880511de195c3c983cb051a0aa41478d7b0d9e0bd406280d501ea2d820bdc245276637ac0bd8dcd043e37bc66883e71bae18349309494848b4ecc6f594ed276637ac121cdd703c7143c2888ddd0d9a035c285847d2a8d05ee6f7884502f610449d98deb07ce371c39f8d2b1bae54eca2e417b94ba29841f393b31bd637bc4228c650fae001c6958cd1048a090c6eb87c50426184432b88ef122222bc40b88ed116a02bc35a945d09d206b40d884e50ed21e6c39d873d0e72078c0bd817d0afa1c4c48788970cde1f6c253847309e9558e030826e908b4ecc6f594ed108a4ecc6f58dd7044e14446ee86cd2ac3035c875c50b091a0432422d3b31bd637bc1f3850f108a14c45b0821d21d631942088d2b1b8e1cfc6eb945d8f8a183435a9459a8b2195a875d3b31bd608743e283e70c22195c47788f3102e20148759259a8ba06b2422ccd124b2143c3eb8007276637ac6f787c507ce089ca2f8dd70c1a21142088d2b1b8e0aa4160873f0eca24bc49288f510e2195caafc1d9079521169d98deb1bde183466887d7000e09d414087c507ce3194109865711e223bc4368817122234ac21080af108a0bec16081ad1af61d940f081810d9e1e646f3944106d20dd46e053b38faa557caad8cd11b9a14b4a5f93b31bad5576296955caabf1f542969559104d55763ea9512aab714b4a4354bf844a18c433053b398ca08441f3951716c2473c0558be72a3a4ecc03b8885100e2074a5f5559844a4fcaa5fd4bf01dd555e0c785f2820f07e408355558d060b34a0c941fa83e1afaaa9c1350355554623e850b2a9f1ed42da554d87960a3417a554ba92a17e43038de71bbe1934aa4d3e10a82551e6f185c117cd54ee10c8be6800f001c6eb54e9900e2212097c21f0f9a10f443f884d05a20b4c26f84d72929001e1f38007025e105c6e68cd11a560c1caa18deb043e1f3421e887f109a221440394e916c202b428b80f505b2032406386ab1bba54ec6bd54e9844253a2a8fc64f0a824f82a74ccd11b9a34ac18385312a3e02145f383bb04a653a2aa2c0d505e9550e3189510aa831f3421e553b8a4650caa9ac0d529c552563e6843d289f513c32b412f98ca52546f5953519a2001c63294951bd62f9c0978b611bae473c03b821307ce145c05593ed01f21f344008dcd102e104c0d6817f1b8d04bea4a8deb18ca04bca9ac60f1bad04be09795350a62375c926933b294251d4a9bd32309a245e2a9ad4951bd6319466885311bae093c695928f05f60c1c05785111af637348a78ddd28c61424020952b812e0302097cbe7000e33443c2812f0a62375ca9582271b9a0eec1d4923f26164c1ca50947509ae54ce2679172aa6306b4a338656aa57001c63294951bd633443c2812f0a62375ca8f80851a56094c057924f249244f425e80c1012e491aa8fc10d0212035ca3a8ddd0a224922097c531286604bc6bd549598ca001c66883e717ce547ca958b61239e4ece03b85f7041a4ecc1158dcd2a3a221440394950cb54ece9d98ddf0c2a375aa95c5f72a4f08a432f551f800e2f9ca8b8b6119a2547c1158dcd07760ea41869309247e1e0c31694a1261a377c2b89300aa3f2f9c6329517276605446ef813516c231946eb80ab1a5602fc184912caa3b0ea41868436aa2f14bca89c22927e55446112865ea92b143ca4a54ff916a1ffaa71c6cf05e9532636a82f4a92b43ac07c548f8d920b92a14d50729c549e6402881a90bb1f9444842518e7a1762097c2fb1a55017e2629278800f2f9c02f8dcd000e2174128405f800e017c12840078776093c1c48251000e50a409742518846094463288271bd637bca648cd1291e1844a2f8227292953265f38cd11bde0944632948f104e5322a2cc765239b2444477425197ce093c128444b8b8e377a128d1cd0776110421683b7071231940038cd1025e112c12a8def04a251628e6c3bb239a33446958253008a54ca8e6c3bb0712001c8e6812e904f209c21154e9875248fa413c827297310b4a5c482787761104a6e400797ce53fc4138dcd000e2176a858deb1bde53a41f387c7042e33441d4843b10fe244444288f50cae171c6ef824f10b949861838d2a90bb0f9c93081cb0c5245046f38dd70e7a) (ReplayFast.packedGroup 6 0x1972ae7c4010f8e0e7c21d55cdab9a2e442888b82ab9b145c2898e76ab9710bc0c68208ab93189433055b381be1b34ad955c7831a0f8aae2c74d0ea219f2ae1c6d501c2142aae0c2b31ed156fe920917105664b0aadec3eb02f70a3c0bd5541851e0fac3a081872a820f2c439887eab770254adbc69d054556d6a3682e2ab3b0a8c04c80950215242620a89089097087caa042d5851e0fac16a884b109e214444182e30f2a10f2ac9c18d29a1561e379871caa7f0c24054913ca4b3083c403881d24b15486064820f0a2a53e6ac293eb01e909a606e826905ed3b8e77180f4a9db15042d94ddd8daa3772a64c1ff070d531e3ec865ea98b1a9415254958fb2510aa42c133041a06aaa3fc73d0ec951ee19e9116993b51ec64e86191cb551ee308860d1901516645c88f2a39b0c4ca244fdf823a0c8a7eac1690b6937be8e687629bd71f14a2c4de785ee09a41db4de3aa1e0bda6efc45f08ba17ba6eec0e105ed375e284940100b92f9e00d814c917b208c45e4b6183260822531c81d0355297e3ec866089d31e8c3d3844b8be6090e0fc883c83c711cc0d641d582fe1cfc27481ac83a701249fd418b88e61d8a0c4c1f90be503162a0929680bb0384a64400780ba37ac3ea80c50a1e001ca898b6080bb001c5b082430189001ea3f80c50a1e078c02e8dcd1bd6001c5318a5f1bc608846eb8ddd01ae1b34285847f031602d405b802b031207440a4844b17cd062e06b8221290a07549e681d3008607ec0c58dde9baf078c062850f00ba37346f585111bad378e062850f03c601746e694ed1bd5377e328850b041211fca7c4dcd844a197202ec1e3018a143c6eb8de716c201746e68def297e18cc6f58ddf0a22377406b86cd0a1611f42dc8de29b9b001ca4995211b9901766f38b61000e524c0f180c50a1e298c52f805d01ae3f7a02ecfd11faa0884085810d016a02dc0dc805d005608240b083b529624bfa7efcde716c2078c1108dd7018a377428894dd1bd5379e6eb80c50a2e37aca8581e29b8f10bcace4d2b808601740154cd180ba021a632c1f90219078e6eb8c6503c655746f541e398ca078c0624c65818a143c5b08d2b18ca375c28b8deb0f9e196a632c0bf19a2373463295871a5603145b08dd70a2e37ac3168ddf18ca02ac0038be702a204d48984d2b96c233446e68c65000e37bc2038d2b1bae186498b4d2b9b8e37ac6328cd11b9a08448e78885103a101c2fb8dd7015606b40d881811bce2f9c310953e99a334ac6688b609b8f51ec0624cd1818a3344115947b1bd533463eb800727c5031606295b719a134ae00394928def087ca4a40c58dee56d411080c5000e298c52f8fe31fbe4c5469595b71b9a10141f58def1b8e06343a483e1298e531405a80b72b260a8c06a810d04120174090802aa98b1d240c683e104420424a6281cd0c66010cadcc11d02a556de00394930ded56d637b80072b6a56dca2d8cd19b9a334469553a9a7524c7aadbcd2b2b6a319437b80c5000e516c98a84031b9956d663286f7000e37bcada8d2b29263734668c30719a156d637b80c5000e4c5420394931b9956ce23f850a8e8b1d1415255b1826a06a2ad7c8d711dd56b621e95ab835a55d640e8884a917032407a46f796c203140038a6314be55d46e68d2b06163f8c7ef9315080610141f58c651bde371c0c68749298e5344a4580952b260a8c36787cf28661f0437b9514ab5355b423455938d3a51d4ac8d33d05964922a45c0c51a560c2ca459176a97f1f44a5f55898faa4fcaac1c1f127e555d6003959916c234acaba830919a155d66328b611a5602a406280bf22ed031629880c4a9271f5ca4955438fa2550aa37c0b728dd525e0bf9496aa9306240c5802aa9ef0644104549787f6560aa2dc227292d3b8e40288249b83235c45b4909831a531a43cc6bf0ffa2422062c0c516c221e400395992ae903165b0959110f203141128d2b0faa149c6eb8ddd015a032407a8801115e197c2fb86250c62379c6f7849b27b935ee8bc9173098245d20f3c8b509e5031643c800714c6297c6f595991b9a564c6958dd7018a079c6f787cf1af6181c2fc8ddf1bce19349f0945b0a8e54526bdc7cf000e56646e68a6314be4c5c1f58dc7031a1d24a68878d0f161bcca8a41e78c1a101498b40c596c234ac0f380072b3237343e695910bee06e432b949511e60fac20288051b8e37bc07a9589085e1d24a6887cf298e03140648d7b012a4ff46ee86cf017a19443e0801306f61bdc19341e7800e56646e687cd2b223b8c770917129ee0fac6f78dc70f9e06343a494d10622375caa485f70cae23c4479886d100a03d4ac480c503ce35ec9fe86cf04aa1f04391837b06d63702aa4d54922f218346f755a7851e4b0aad2c4c52649568e39587c0ab43126cacfc6c909e556763a683e12b371bdc3e055998446565e3eb93e2ab2b1b241715549aa9245e2ac9cb61291634aaa7bc40529ee5252aa4c6070bf2377caa48de6ab23001c10d821d1b9a52746f5558fab1e136c264931cab1f4c8c2629332ab1b1d441f154f7800e17dc9e694f70c1217ec0f68ddf1bce2f9c2e08de30a8217c43d685b2a9ef001c2fb85fb29ee074aac5c7470c461e329f6c6ed0e3921e62968878a39f101c3e3843c90f3375c6328deb0c1e2d8466888791b9a0c34ac5487999a2375c6328deb0c1e)))) (q (q (ReplayFast.packedGroup 6 0xec19a96572cfa597c822905b0d1e19c422a86831b4e20ac41a810f1afa1d5c44c4d7d998208c4219871f20c21ba43ad88290632097c6be489980760cd466086830596369c419882f0fea240c7078fb72cae597c822868f1fae1afc13a84bd2096122424a88992c7e3aca707c6930d7136ee34d86c49b4f3304125824d04ea0ac4b138fae9aeb0b747934d57885e355c6d38f2b066a37141df8d749b4f1a2401f842f085a0d346e28dcb07d658d26abcd570ae63caa6abcd570ae635d6b138f249aaf0cd41df842f086236ec66084331ae6095c66147bfacda584c7b747b38f9610fa3d5c4d9124d19ae27b80970bbe12c22cdc6710e310cae131866b0631080610096171dae0cac2178431086610b41918fdf064a008433886f3054e3d9c6ba841b1f123ddc78e85670f6610bc3df87ab086610b420c81cb27c23e3c2cd87872c723e042e98e0f1b4e0a3c6ab4d75885e19c421982a71ece3e5c7c48f771e3a159c6608f7306a235d416e8f689aeb10bc219842d1aee35cc6ba859b07de0fb46be8633189d414640795409d4720dc13242018622080434486872c45080610096871d464144b4282012d0e3b441958f07007e5a2c66082751dc15a1e217843106465986009802101791aee34986baac97006405e50a380263cfe01080ba9d9711aca0986ba876311a442e853a840359b4828803f2d0a0cac1d882011e0e3b44b458ea3ac963c5a100c03f1d460804765857d06a65982765d64b01ca0cac66090a31d96159cb4342019d460404195964b04021eac0f987b90b6616649f98f3ead170d4cb46824a9e7f15cc67c8cfb0b822eba751c32b04021ee47a5964b1eba1594b458ea30b66166467c848d1e7d5a2e1958f4b2c963d742b280e519825a1e02b96708763330413a8431085a0ec47e75051ad0a0cac1888cc120a23ce401d968b2d0e5a34125968f84ea3f5ab46c6e70ad2045441588331062230c407890b0a76050c2e18712ad170d4cb11540b8ad21b9ca0556898b8614eab43c3112c455a1621784311fbd0a5e12f82970cdd5a0e125827504ee3f3ab2fc42f0866597ab40cfb72cff0b747eb567d885e10cc34e965eacf70b349e353b98d264ee2b10c5d3094955060b98142a07f0bf4aa04efd9dba595c77e48999d66016481f48499132128a3fdc8490ff65882b3cc6f129995966b2c824aacef0714060567582ea599ab39c03f2b524f1ab38c03308d251f403d566f807e5982b36c431085a52c2652c86d104132866508305194959ae0e4814eacd31a6ca2b55238afa548ab33c05900f95996338871aacc7003c00d8152acc356a41255623885e10c483096231fed597e04a82a6acbb003c05e565b811602c2b2cc833294e119ab2bc42f08665956353809f054d049e9e58e53024e2ffab29d3cb17fe172c72956518d2a128ab27c00f08dd3cfe7a585a11e7d59363ed882b04954f2e2cf93cb0b7e170c601563b89da2dc2660d63b1981592e21784312c45592629d96478fca22725c8c5c30b962e325c7cb8f163e17045c85645a86a4f1ab21c5a1183d590632480cf03d558fe0b8807cac7b01ac135563b886210cc13656398d365152b1bc17500f958d6ad4824cac67177ca2a5631811e1a54252562f811a02cab16c58b27790cae217843102521bf4195562b90b224dab14c52b0219589e21784331f3d589621784332b01588e37983249b930fb46e45621811602cab0fc58f2c3b071c0a8561b8042054ab0cc7f9105d583e378871c9f57071c9dd4fa18efe1c82633c6f118c31dfc38f4c5f98c2317c1f78c669f3f025414f4f638dd6045c29d4d718b12047c0a94cc19ae23e7c7d58cc09e431c4c6dec90b106135c67908f63086210b4b078cc188623e842168dbd198210cc6b85617885e10c41918f9d8026094a790cfa1086210cc2168f211b7a33046b8cf9d1ae13e86218842d07623e82b0ac7810835584637894d69f4358442168fa12c2a0e441cb8bdaac2b2e941c98cc4ac2710c421683b0ac2358447908f62ac233eac7cf8431085a583e197960e9e433eac7cf8431085a522479083312c1f0ec47d04f9d86023e727d5c42f08620c941918fdf0de6004c79082531f560d4c7b154d38a56534ab06c4011251582e213873f11f55826434887cac0f55b49e3559b847608e417946fb8df6566ab02c73f0ec9580e055820f0359549e3ea9526ac031e942da55ff83ee17d2acfc0cf2b3d57f647a887b0cae07642ed4def8bf61cf43e282132b0a10346f755fb80fa50d412555f983321d4c2f854e981a2034c015417da9d210fa053c0a702fa06b252fc22b14bd57de3e285fb0cad57d62fc849b0a224e9aa45c21d0a2a522aaf9c2f72ae21e9c5f455f18c2206b243ac86d10e957be939912305064c62499c873126557b6344846883ab0fec0ea55eba7d216d2a25c0950476512aaf4c72707361cd28fdd12102e247eaaf3c39b02b657963938368abc7578c8b782c12281578e16682c7247d57868c482bf24c5577e2e185c91cfd35a6aef8d690bfa3132aefc5fb0c22311aaeec1690b6d2e7e2fd8b9e9bd71cf46f555dba36e4e7c9c884dd275d049e2e593ca8247049c0918208abb31cfca2e4c9b8c1a183c2fc8c9aa52b0b1c94a55d78a8216baaead5d50c1a18445ca55d5980e183c5cf55d3801e006406055cf842e573aae8c2250c5e) (ReplayFast.packedGroup 6 0x34b218bc689062d3dce326865128e53d9e325864d0efe18ea3f9c7f300f53d762e595de88f3016c34684789eaf172c73647e38fca1f8a7a8d3e307753d2e2c2854c9e8b13142354f3985764ee279ac7570e353cbe32686511e57027c35384b68c731e0c31c4f278de60ca2792c7950cad3c76327864d1da130a626d846a97332e646148c210c223092614c5fd0c0a30a278bd45f07153c4606795949e17528c09f4f078b9e23444464ef38f9a5134777c0cf0d9256d25bac1c7017d1fe6325864f0ca21fe45c68b750a222df23fcc64f0ca21fe428a85171c791fe6325864f0ca239ac2898e528fe71fe43f949338e8224cc8e64eebaaf21d8a772c02d01ce0afcb2280809dbb170c6f04ed78c9e193476b454d8de2153276bc11f0a9d3b4622f94809d970d4c1254eb38c9a1944707c69b095d37de3a9819907c537c63e3873d2af5372e34886811d9535eeac78d7a973f148c2854b9997322e7c5cd4dc58f9e50925c8c1130dd20cfc0a1948d0635041e0f68106971f2e445c74dbf901e232cb44814284cb016c1324da7811a1324b104d83859a24526bfcd7f067a0cfc8664d7fa1a60d4c8704d7d8cda14f26abc69d1aad218646588609aeb0f341b683229ae70d3c164824c9aaf0f341524d358e8e17b2696c69d0d89349634d84b29a3b2ff42e58e4a91ef1a9c25a48998c6a18fc41cc18f0be91efe04686910f7d0a6634982bb053120be1b6827090531d243c447bf8996128a35dc36d064d0ed626e846686571cbcaee4317807e093218ac03700624312153c02101810a5e42e846a852b0ad435d4263a7de20b212ec5df29ad096641994a7040300fcaf640898f7e0804044855704b200fc344825d04c60a547728ed11dde355c19d8113049a20ac419882f106a043c4078903028a068c1538f0b063616043758f06852b0a5414b833506763cd214bc689007e155c14b95a911310a5e344803f0aae0c5214ac689007e155c7958ff3069a0c52131c689007e155c1318297052a0c547f942958d1200fc2ab829520760c56ad48da6852b33042178433052a3cd4b138f25077e35d46b942958dd21a2401f8cc1086210b40898295113220ac087831906be0ed480a429582261ba4344803f052a369a14bc2630d1200fc7728ed11dde355c78b8113049a1ba414ac82b106620c4087880f12160c6c47b83fb0e29097612c80890f7e0804b09825d04c60a5a12ec689007e155c217842d052a589c14b8d1d2c2a097214bc2970d1200fcb418cc0852f1a2401f85572b510a562ab8cc11dca3b447758113067609dc12590511065098e6bf8f2b06a6403a12ec25d1eae0cec806425d8d1200fc12e846b112a20d41318f2b1e4a0ad4759426386760a547d8425d84c6097419d8d7c852b0ad46be42639ea213647ab425d856a13647e142598f7e08047798ff719823ce412c835f2c26406212cccc12d1e00ec19d81131982097413140898f7e20a4044825885271a1c374824b0632043c4154263852620ac12586690cca0c6441c8262852720dc087832a84bb589cb4042599de608047fb8f39067610cc12c8d772c4e3edcb3f8cc084b33ce42ba856f20c2347482a408990521efc10082591da215cc1008ee504ba3b74089833b0d1200fc2288cc1085e10c42198dbf1b8a35dc18b8257049620ac41a808884bb044c19d857304b90a463f5887c84bb33042178431086636fc6e2825d1aed096612c856b04b215cc7a88d1d0ae23d7212dc2112b590966b1382591e4a589c7d8833b086610b46e58d771a4a0bf47d7425984b20a5c795900f06a63f2c660843305ba35da12cc297052a35fc12c82971afe1a2401f84511bee0aa47f5425982261a2401f8451198208c421784330dd256a448a824b1a5a096412d82571b060a4414987e6852b35fc14a82a91e4d0a566968cc1085e10cc69a8d15062a097614a825c9aff0cf419d8f5c852f1a2401f842f085a0a5c6bf8f2b1a3a3d44260846b112a20d475982b508361e047ab4d7f811e33042198e0f1dae0cec0898d2d1aee0976344803f08a208c412b825d2c9934b62178431086637c46bf828f1a593b5e217842d2c2a4032707c689007e0ad4261846b112a20d4126833b1a3a35f214bc2970d1200fc22890011e8a0cec7079085056a37da707c42f085a585214bce0f1dae3d5c8068689007e0cec14b824d05523f9a14bc451052d3bf602080c09daf1e046dd4e0f8d1200fc15a8e0f1e563acc41588331186529c23584d91ea2072c3c1863d0ba2177c7a58c3b822e30ea759c689007e10c4216824d065e0ecc7974e0f856a1a2401f84511a3a35f419d8df7849a0a5e14b882a9afb1a2401f8431085a401c26c846b112a20d4126834707663fba68ec42f085a072c3c1841c98771bac29e48298f7e08044148ff3204e3cd401f86890676226441994a708d215cc79a4297998208c42178431086636fc6e28d77062e0a5a44cccc1049609d47e848298f7e08040f981fb11323b940e683351aae30ea153c3bf1dfa3b740898451086210cc21681a307f60fb4785825f1e221dfc6fb8d95062e022212fc4c30d221afa044ccc1046210bc219825f04ba20a43ed868f01120a9a61dc42f085a347468f83ed1875355e15882cb1dba589478848998f7e08046ab8f3904023fdc19a8cc1085e10cc44c8fb7077e59fc6b948998226)) (q (ReplayFast.packedGroup 6 0x2d4a8b4d1692d955c7609a81aeae3718acaab57198f260f2ab8bc0af02662d4a688c3cd054132ce2c78150994310243e1870916a71ad430c81af08e61da25a8c13316a12d06010801b01c52cae6508b2b16820c1c17d8b5296832d141808b40965732845948b2b05fa2cc2650cca106120c341818d109943328418582ff19655b960b4838696a31034b724b2d965a0c2417d8b50965b2cb417f8cb0ac43194c28b9620ae2b2d341818d16ae272c341818bb6ae232d0c65183031a1d5c3e6568b4f06063462a80c78514bd24ce2148932a4af540432b51f7a3ee4a4c8e5833f24ad5b262e08d02847f08fcb64515dae1e4504154915cae1f0afc156922cae1b34a43848d6cae175ab41324c9182663242b84c1ed0be15c1e0fb8386ae0b056caef544f8be617b40c994cc91bb1f34a2788dcae07478c15491d2ae03188c2f956ff826606bab7ec03f08d50f5e1eb82088c27184c3b456fb8b8e172c6ad56f9824a08229b3d3672312460c2619184adef130c49356f5833206442a956f38a42521ab78c16907095ad601f824aad435a845db5119807e44629f5d3eb01e109963468264ad6307bc9f95699ad6a5ac2b0cd6991959581e108840712514466b03964ca1b300dcb2d9619278d35fe0b89200847f08fc6bf90d906764462b77d6c50be506c646a9566835f06bc0ec81b0addb1e6439a56eb89123f52b74c5cb19595b9e0558ca6adcb1844ac2946703615b8e0008466adc30abc91656df8396108ab6ec06704e15b36143827b21b55b2eb6596ccad5f024cb5756db812e02f2b6cc289070d454693d9151098a4a22b55c0412d555b5e94882c722955b560cc83e4ada701ac13756d1a8fa0202b67c0572d1d5b3691c82ad22a15b2e16382af22755b266bf90f0ac131f2c10b9608ad8f4a441579236ad8b06640c78420ad870f3c19456c18b96001a1adc1370e160d6ab5fc6bd04115af61d38ca2ad770edcb5ccfd52d6f5ac4b5a8bc90b7e2f1ab5ac5cb0b86357ab59c33f24355ac65e58d6b0b823582b57c1b701713cfe0248f3ead5b20ec44f943aad57024c0db80c0ad5305a45e35609abce582421d56a791161f7423d56a581da59c2a77d4ef08d15a8e0e48150ad43172c68b569fa8be5a7611180bead37089ca2f56999956172c5d04f3f838a3cfc0a65697839602fab4ac1230aa94ebe24d93ae9a3f347c1d38bbead27172c624568f80665a3ab48c5cb16995a3e03d947d12450bc606a82f0ad1b34fc003839f17955a2e06a822102195a26b44927709964512b44c4dd09864522b43c09501794ec66a68d3307de34ea9d1d3a3276213148dc55c787c6571c0ca80c0ad070404b40c041017959fe27c9456acfb59f416282c322a159f68a182c724e530be672840f185d4f960fc93e49fa308d47e842d585fa0b526f3c0dd1bcd24c610d89309dcb0a0c772540b86a2502a149c33d0525372e2618dca9bd717ec6f555f1842657c2530c21b14c1511619f9444ac6b5914b1a567b8ae25852ad4c6812b514f46a7e93d0a89b17f4a26566d806e59ea7a2c0391e8937162178dc49b0708bc6c14c29807230a212fc68104bd59062159640ab43033cad05567830e559aa8ec2152a395936344964cacbf160463356578fae517a5cfc6cd173d0c5601f8314ab930894ae451cf8422473aac2c2132b0924fe228893e922b08bc48a48dd8f9a2372b08c5892c21534e06b94d2ab67148cad953e18c9a4f82b26c03f08cd4b8e15e82a925c5591618182ff13a5277e4ef82fd0602274a4efc9df05f62802b1ac94b05f62532b11c04d2a555886673851519d9585e2b98468ac2b1a1423456138bbe12d2ab8d571053d57ee027966a9fab1cbc7ea55b58c5256d2aefc72706cd57763128dcca8b3025404882f489eb195ca2c84f4ab6b1504aca55ad8042004c08181c3017556a62618462ab2b063c2f8558f8f6a1ebc37f94faaaf707dc0f781cea6af0194104520d8442034c10451f7a3ee0cec1a99356a3ef483419e91f69d5b330413c82751d59267637d83289337266c4ce867caaf3238c4634af195e21704580554d8c86191c7474c91973a04dc64853d1a7a2309c9e885bd1d1d0d661898358a98f1a9c04f862b09691b46368867c884b1f34212422b8456531aaa0c6f30e31528e04a82a496c319345b0548d845214cc085548182f207e4aa6544d83024232a12c21d0a2a57da846c21303593f268468f2f1f914fbe3748318a7730d4c19f8f6ca39b00fc1d850e18b423d8a0e9c1c503a5434e08a811320094316089833b29d5421637986ba9b4f1bcc38d4145a94605126bec5d31afa369a830c00108d13fbe32786511fdd416e0e28a5ca0ab15a4389505187ca106a6decdbd0495412e01d8142a08b19c4362503b812a0a8a813c1c52775406680c832f06823fd280cd017066a3fc276ec0572bf52f8e5f18edd17c92f8e2df85cb17c5405619383e49d3317e474c454d8b021532807c02102a94036010814ca00f04740a650018f0a18ea7fbc4ed08f118e60e4864b0c9a163c31c4ff38d3a0a9276bc5831dad3fbe7b2940d1efd3fae379858f18c13f5e3c1871e917b22f42794fd188aa3e5c08b87e29f5b193c3288fad281a41e27e5c05108dd3f0e15f8fe49f6f3e9ca0690709f6315342ad909e9f2f174c61d4f8f8de63e2608e83289f030db49e74f778f02) (q (ReplayFast.packedGroup 6 0x1804a3f46138356101436386cf2aba36646d486b50c25363e6c58d911b12314411485332a4e1ad4ae4959d095e363c24d92eb05560ab49c081cb2359335e36386cf0b96557410681ab1b2236dc2018929110a20746cc861918675bfc6bc46c798661b1c0d582ff05f62c2a619c6cf0d8e06ac587830917452d465a880068d8f1b3c595835516b606aa1aad55b05cf06ac1aa82fb0b96333c2e589331ba61e9cb4d8355076e516c20983e70d9a4f5c0d582fb08561b1c3da8cf51866335c32480cf041a04cc147817f19da02bc0d3881510a221c417383c506221fac12a916b82b20e1a6e9c3550b96374a499c6cf06aa172c4998dd29a17172472549338f4e524c36686cb03560bec3d7824f199e342c67a89eb13da1c24a7d916b17d25e4c66b828f12665d943628ced095e341c35a97309267333c67d8721126545ae68587c3199e1c241f397891865374e0d582ff19770bec59d4cb98c1a17ec6e94933a47604dc15f9703038a45aa40cc51128b91bfe5ab830919710d5636785cb0d9a368449993d718b635e409981ab08120e9c1068a390d9628dc33e87af0f6a5e645ac945b0826093c65d97931b0a09040bf97430e2e366405781a710322054433887111aa0d542ee83110dfe36c2ba1cd791b52054438591bd2e060abc3c091d09b0336048de5717896617b26c0c2af23a124ce36789330d96172c51c8a370cfa35e43668da118b636dc0d587af049e32ec1208ca12eca1b146cc84af1b621ad424d9288994317246d449338f4e24cc11393e307ce1b3c0d585cb1b6e35e43e187092e2e3662499c6cf0f5e1e9c36397432f2e328436685cb146e28e46db8c5b1b423604a7d87c317d2546432487272eca36146bc83e7126636c2650c1ab0b962d646db8d79015204cc6508d98af330c2465d57978b9628dc51c94fb0b865cfc6d657438d9e5d0abcad5171b695d0e2e492158b9636a26bbc0070d9e36e40d587a71b5635dc39081372e8648545f481c5291245a4bc9c6a105415d0e0a8974324295e462e48e2eaf1f181470c578d839208aa89bc2c1057e44dabc5c62d04552d4e3838b52af135c5c6765787a7ae25d2bc2c2af245d5e0e21183e0abc3578caf0578185820aa48f0572dae5a33babb2c6292ec95dee4c7839b14d95c9e2e5898eae43172c4a35699876e517a369c6d30f6a117cbae94bd04720e1a87ec04901813506ad088bb1109346e87e82832449344e0998006942f346c68941ab8356285caae8d40a89307bca6e4d418d9e2caa50bd55b03571b3c6a081ab2e422efa0d5cd410d9e5c9c6a086cf0f5e1e9cb4c85cb1a7a345c50a8a170d9a1f2c1d6821729f6354c0d58c492df618cc38b878b1a920f9c20a843b1a6e221443e887b10e217746b2854727c1177624d81870e825124bbd85dc8357285450b94fb075a1f2c0d58d28aef714d4188958e83571b346a9821707fe04cc21d8885103a22ecb7d8d49035605e40c08d652eef189ca2941ab8356069c26a84c92b3d284622f845b06562842b86c54b27c10116a3a8253008a0422b4ccd410b9634f43e58d6d1a525c34ae7888112365a64af48d2ead33285450b9698ad530e0c1c0816504dd06560ca82a29a833504bc0977b12fa25eca7d8bc917961ed4b7d85bf2d525ddab4cd4fb2df65cfcb4c577b9a825decbc0c7a72eff0edcb4d577d83fe0432bbdcd410d9e1b2c11387b50a6254f4baf9698aef305a42a183872da60caabb8c1ff02155c4e69185111a415c3e3d787b5063e5dc41c34d418d9e5c3c36797131a815dde2df8bc72eeb150c2d957138d9e172cb89577383da4f8a239c61708e55c4eb898ba0aee307dc1f2576f88fa16babb6c6a120755dae1449296aed311f4ba65767802e009406057658a8e565237fc5470dfd56aead5843aaec7117c22d85aeaec30c441f0575f82d20e1c94b975d847a117c37e867caa9f07bcaa7575b92f625f433e57599432286c33e5757942a285c33e5753ae9a150c244848d2ea616cabaac48100d20e1aba9c1ef02192f169e88bc485e308ec11c82f0add35ba45d056fb978a5bec5e585c71ad55bee2e485c517912f165e296fb1ab15d463c18720ae9f0f34191574d8a8616baba5c67d2e7f150c94b56c7ae7e5b1aba4d55d1a795d1e3838762ae2b038c1044d95aaba36d25adcd9506120bec5ad4d95997a0bfc59e4d41ae2a32aa68dc303168d33961cf8006997f02641514caf995e32fc17e82fb19c932fe6ca8307197d32be68d8caf060235026e0d5671b825682ba2c5f503ee16dab9fc2c12e7d5d0e09b8135189d11ce3b18473035535de6bb8dab2e831c44003573fa5da0aa49484d778e121c1c6bb4bd197a214445e7573d97660bec5ea573b801e0064b9cc22101815cbeb9c82fb2e5d5ce66c8830719750f1e39f83c6925310141d68928ae5b172c10c8cf70a22517439f8cd917d25cb461a57378b9633bab9ac2190b96368c288945d0e7e361c5f4972d18b95cce24d873d28fe57f449756ff815e5bfab98c49b25d52f36b98830705f62f32b98cba305fa2ea2b97c2fd19c15cb60578b50ae575cac18382fb1b255cae65e82fd19c55ca61d383ad19895c9e6568d3f0602346268fcd1f075a0e845dc5725880e3122b91c3011a2d5c865d08301176d54f6ab1953cae3f3524b65c5cb1781184e3e187070c252d4e057840f026a) (ReplayFast.packedGroup 6 0x5b0e3419437806250dc1255621924600ccb68541f807a15f4a544e35859a507a69ec6fd1c6921e634982bb011621e40584c759a7a31d2af5d6d7058246cc15f96d6a76b492416691769c0f4ed470355db897a133c98e55c9a58a0ad492152c7a48a0ad496353b5a76a4b3c158924e9c0f4b0c98c82b5248134f670383f71a79396e0bf825a9a17342c72d559dad96352a43bc87710aa3c42685cd0b1805554e00a80230181364610b89a08f7b36443de54fd898a3d7634491189b2336441d6977a98d73d7463583eb1891306674085c118313d7620183ed1a6d31467ae94fd18a2305a86cc2b321b10656a6f819529a154c609485988bb31cf40c086050bb1539e0a68594908356144209496a87353b431d4d79832635e23dec7bd134d4fae2a3863ea6cb13149b244f98d3e13e425743c9abbe07841e453af8c4e1e1a9cfc21d275d46de8db95db273e137c26d939296d316fc5b453af8156183ca9852eb8936469a971c0ab0a264642133c05b04cd48ee30b9552a3c30fcc1fa8c76a3bf5e3c70f51dd8a5a196a851c62d0f193a6e2e58bfa9d334fac32b4e5fa14650b271cc47d1fa938d609485529c5f188c3c34e27aaea363a27ac7c509e936e60f686609b6f1ed4bb486d09b5f172c2e18dac9b47047c2c94da185123e3c2ca4d9b86de0f926cac015004602ea6c9c7af0f6a5d126c8d77b072a261a3decaad072629d2090c7bd0f761ed41c382092d861ef43dd81212df1361e11480d70a52042a64ecd871939363e3e5843a993b327474d4d87993a397c64e8e989af335e42fa4d8581ae141a3f4c3bf0fd135e62f985490c7d01b6069806c852700c41494d77806250e266bd7632bd532865248aad0e122ac2636c3e907fe10046364c9183de5df2632c6190c0a395a62ec6812d1d316e34f84b298b3024c0488208966f588462c8b348dff1bfc17f8b3698b314445994c55801e00440714c538d420a8a627d3d70d892f4604e82088d8f0b0497346138366030209bc6c72aba06ac36781370d8e2f34a49973d049e184c20997930a621b345e887bd0f5e1eec3da94072d8d184e0d586cf026e1b34b9e8bd10f4e1b1c5e6824f0d961b143098be92f2614c4b634bd197a20bec5d585111759184e3d386c7035604dc3678bcd2d36184cb9e83b729261b2c29881ab179a089ca9e959d189d31462df8c14989f1ed4627842102d25c3c1c3823d2eba19f422d832a989f1084b878c338b7e266a309cbd705f62ed2173c1ed18c9069e3789296826f06ac09b82fb0d8e1b3c3d386cd0d96069c173972b29264f5c5f483e71a1a5e4c00386132e5a34221aac6f10e350b9e0d386cd035604dc17d86c70d9e1e9c173972b186a33dcb4d9493000e0edc1f3813306aa374c2098d0919de3364057860f2dfe1444147817f102a50fc438971886ab27bc4f894fb0f4e1ed4a8b84211a120c7c2e097791a050b9e0d386cb035604dc17d86c70d9e001c0a88c9105ce14c4b958c3519fa093c11394932b3a104c66c828f237a0b048f0878519de18548ef42e7834e001c64881510d9606ac09b82fb0d8e1b3c39085312e56343467e824f044e1c44ace9702834f1b1c0d382e71ba60d540d586cf12652d4e5548a950a222a625a8c3a719891776971926d055648da0d3c6c705ce06ac09b82fd034e0d542ee86cf16a224ce2e5972e8bbb1e9ca8b85cb18e90b9e36382e70bb9184ea9385332926072c02286c522d11776363955d035604dc17e85cb2f21069e363955d041a067436586cd035604dc17e87af12661b140d385cb1c722a9c5548e1b0f861864a7d80af0d6a075470385dd0a8e06642fa86c108460f8a2eece1b1c4e18ec71a84af275d069e49981ab026e0bf42e58e391c5e069c70d435b847608f455196d514f5069e3e18b52826f1b1c36781ab0f5e1b34365813729260f9c1ad8a3d1476368ca7d861327ae104c62e80071b0e0834099817f1b3602bc0d3881510e223546198dab0e2e17746d986271b6d30ce30a95671b66171c6da86232a4d184e1ad86c7026e524c1f386cb0d9a1b3c0d587a71b721b146cd86b50c2631740038d772e6a36d45a8c62f2a4d184e1ad86cf1b7206ac3638d9b0f4e02bcbca820d16a10d6e363813705cf557417341378d8e1b3c0d58613026e364c6ca8d9b147a28eca7d86cd1b461b2c1ad8c5d0b82171c6d78dab2e1a14c43198db3095e57d21adc6cd1b4614443e682170806183c32b88ef102e5bfc00341378c261b3436386cf03561ebc3d38c3318a21f2c10b83ad0b96314c1ad843b026e221443e8dd310f621c451b8da11472316ca7d86332eca1c5c6d8878b0bba10546c2435b87fa313c3188d78826f0eb410b87cb0876220443381370c62328209bcc530d961b340d58c5518b6315c11485332a4e567431184af18b2126c627813706b6054415491dc98a7314c3188d9898a330cc62885cb1b2218c63189526986706ac1068cd70f960eb4201843b110a20742e58d8f1ba628dc51c8c3329f5374e31695269867100c36586cd0f5e36646198d990bee180c6d88db78a8e539cb8b4d8faaba328266bc5cb2aba3642309c6cf0356184cb954b518d9a368c2888b50925307bcbb846138d9e32bc36586c519ae1b3436386cf03561e9c3e185cb1b1e085c202892910fe2444309955d0f5e366462d8a3714721ad4a7d97651b62))))) (q (q (q (ReplayFast.packedGroup 6 0x11a442e8f5f8c8a191c37385369e33191432386e70ac63c64abc85369e33191432187590ac6186a74fc6450c8e15943738e9f124d3b363ac861a9d3f217429b45198a323a7c7af86450c8e3b34831803d09a2133426784b91e3242b4858908b0d3658cc85281150ace14e43f2889108d21a24a3a8f989d9b3a7c7af84931d9a41dc78c8fcb2fb141de2498ecd0c92191c321804d08de12142ab817120ee5f6e2e78059119e1f7423b57d9a14a5f36323864302e2157c2e797cf1186233a7e5c51909ae12fc26a90b1211642b434d857f2c260044237449f8c921914348849e8a3705c42e74519afb23b3432486430a32226c46097cd0a351466bec8ecd0a32418c32486471f955f6628c849320c5146674f8f5f0c92190c28c8888afaf234c2e757d5811a1282be9c1a10c395f3e3228647022a14e2bdcc89711c13f2e24297b89d3f3a7c83194f11d3e418c0288fcb08dd404608f802a9f973a7c8318587202257e47e586450c86143c72b97bb8faa196a808ce9f20c6161cbdd88c520215eee74f90630c92191c3ef8493090a3b34bdcd0772c73016423b50118aae429432286470a7214dc61d81110dca0ca48084fcbac723f2c84556399d3e418c25d97b89f975f4c78c8e9f20c6014422c86470c86143c04b96392f9e42b426990b11f96349423e847f01820524ae897baaf9f5f4c78c8e9f20c60144be757d39d3e418c26a97b9a9e242b2b1cce9f20c6014422c86470c86143c04b97b9038e06cc85684d321623f2cb1c8d250292161c2f895d10f5a56cc2d797bb95da00aabdcce9f20c601440604e9fa9123e6474f8ecd2f765f34bdc57d1838a54aabddc4d1099a12e478c90ad21160124be757b98c92190cbdc4e9fa9123e6432486431fda3a7c78c84d101d65ee6b2697b90a353a7ea448f992f76010c74f8641099a133c25c90ad2162422c0e3869b012e515c05d80d701fe4fd4a1657bb8c92190cbdd57cf838e54aabe6c0ed1fd90c663758318af971f4c22348dd843e2372bd9c7230f6a0da4a46c25505ed518618597b2a6c31f54a9a8533291a50cca30945926c234b247bc09f11ed5f2600a802301794efe9df826a9193232412654c587aa5312bdec6cf27fa5ef417957c78df60c92533d7c715d22c243858a66af8f5d04573870914a55afeb5f93fcaf8b006406c827127f95d063839740af871b04bdf84b28deb1be437a87c0af831cac3e086f90b6d5efe06c82f4af7b036415257bbac9a146628c97b99182223abdbc6ef0dda1f029f7c20f081e02a40d648618dd2045c9f788610a755ed63a483e48ea31d4435383e2af67086cbd8c4050879543e0a4814b2a1d5ebe03b8c1ca91f033ca4757ad8d92095c49c56d98e5e5b62bd5c62d0cb55ea623e94832f4f07fc285417d843601dc186817d01ed5e9623e95c2af47105ca4957a1804612d2ab0c6cd0a560884ab0579f84820b62bcec58508dd02063eb86cd0a56035c3718dbb107901fe040800100fd523606a948caf374d242b59326ac57566c015950f00c20bda8f7c21b08792036324842b0d9258ac172413d901a04f22bdc57b26464d242be91eeaf2f1a8c25757758c661e3ab6cc1691faa4a5cb6996d8aecb1ebc3d186e2ae9b0eec1c04eef9e22567c45d8856828f3bbc4254141828e00140a04e2b850659b2702c1f127f906960d081a523d131c66388e0507f638aab9ec57d04b1585e0179616a81719fca05503f843e40fa8d9d16923655c5e0e39716ae371cacbba57018e8e5c02b82c39b2e095bc6395974caa971b24aa5567b806659eab36c6832cd959fe3a59764ab271d1cb8d53f98e5e5bc29edc69f2cfd4e6620a9592a6d307cc9fc48bd8c9222f26dfc1151b7d4d860208101297e03028d1d3992313468c26784d7097a466a619d73d231230cc70e518987560ebc5f94e879d0e462426784d7230546268c384dd26b93a1e9b4936109a246226bdcd7b024d30ce1d48c04983330647434af198662bc44d24c33986626842e18aec9867172c61953d9819e02bc16a52ed899a12ec98e51b3a7b25d149ed82b322f5091612292ed23660acc9485719ae3215c42b991f298eb19f4bad97570b82283a421c84311010ae615c8c74a7271a7c25751a3a34612fc2689392a347468c25c91ac85730b3c15c82cb227531d663a9143056a457a63ac2cd18e95e566848d010b862ecabc8d24904b24c7aa07c5c31ced4846a0795070ae6156c908578f8f5e1ed42db978983ee17c2bbec61b2ef7238c44757798982469ab2cc689007e5962bb8d14b0972452289cd139056e485abb4c4d509b64c7a2bdc57b23e615dc8f5457b8af615e499352ed848a4bb2b64d6c9176a16fc5d856c98b965b22122d769056a0912bb4d14b057648da669cbab19b60e4c6695745a7b20ad49ed4c7585760b3c9174c6b98d631d2b28c08f2ca15d0e13c807aa2ab1a1cb6b47e785920ac48aa431780b61f9a12cc259062d5cf65d58cef075a336a879c28521e553ae08a856729d55cd618b956d2c9950d60188079286a0932b6bc2792dad5cc63748714ae5b133c62e5719a64e15d48f557178092160ca8d570d82e247ba153c013054d5c0e37387148947228c2514cb785fa32dab7fd11521be0ad488056c384f25b0ab7cd33d056a4b2a72dc3ed1cb55b5e02b9436ad87015cb6156d185d6314ab65c1712c41) (ReplayFast.packedGroup 6 0x7a428c865b0c461884736819303d2143c32d862108fe191c74081930a1e4fcc0f881e90a32141c73984aa8a0f38c4242850688ff064c0f485190c92191c287847f0a921c1c416865b27e6188c0f88e6f0b9a20f2416c7d5032517367188e728a93064c0f4850f0a921884bdd454983d2064c28786471c8e1f5432394871c5a07940ef87970cb6544caac85f70c462e1c6478e830156305420383ad2b5511fe0c981e90a32143c3d3865b0c4618843668e6c8327191c3218e27032611f423f85191bc21c2caa641938a1e389c28c81e9032611fc73985478d9a1412255c6cd107911fe0c98e2703d21464323864308fe12ac23e8e7f0b26189c748907f1d1d12ae23f8e270c8e190c2878d071cfe143c7138193092e16645cf804301ae037c043447f8326389c0f486410c8e190c287845f08fe125c2e68aed1cfe15242a386d10a0a142c25585eb0bbe07c41028d2b0b3911fe22f81931c4e07a432386430a1e11f45768e7f0a8e1b4433e84a9107a035c5c68e53091a3404bd78ebb09723ad20c9ce2703d2191c321850f08b240340c9882d08fa11fc5768e7f0a92151c236802b0da212ac06d883c905b116432386430b9a2bb473f85490a8e11b42bf86d10312142c25597e28b9b152c2a08ae31c01064e32386430a1e389c0f4900d0a32124c2428d071cfe394cae18dad0c92064c462882d1ebe3b0c836805908ee227446985cf02e23d342c695f904864274708965509aa3f04784828f28ea422c7c590310d0e00c41a7824c8327191c321850f1c4e07a48068519090a341c73f87df11a21734323864315da121422c874b2e0211b4323864315da121422c8649095212ac33e819300aa037c23b850b026e3f6a0c9c6470c862bb422c802b03265ddc748907f8e123782806c51903d2389c718850f090a14143668e26971b191c3218969171a11f42a58e009c63155c23780510ada5f7c2ef85750aba3d32713ce270c92190c56a8ad30c8e39ac0f48e311cca11b424284ac9f53064c0154e318c92190c7188c0e9ce715c42b6855d20ae177c8294e278c92190c28c81e91ce6389c7324e738c8619243238e6b0a8239cc2c94fa38626376a739c6490c86189c73c86490c86376c3848e769ca300448064e318b9239da713ce770e16376a256c5412de2575c2d887ad03ee4fa433e84ad0be9380636885051b6f12a433e4db1abfe16ca6cfc1711d41153e0fc85010be907a632486450c8e190c28781e90a9e3a2473897b91a0f16c42d781ff0f6a142a2a7c54f1a0e2b4632386451d1a1f542878ad09a0f143c0f48d070b6607bcac44d0783d2143c3d293f303de16c432d85f72ab2544c2a7948708fa192432281e503be1e5c7128c8916fe38fc6068e731cea0eb4203843bac0655d421d4b8baf4219f22a7c50f0a323a54a5f87d127e6153c6d8847d0c9219146db454f83e207a428c86490c8a191c7348e7d173e0544242950683d31914323850f1a0e07a46cf8e8d1d2a52fc3e88e7d0a9e324ca8980130042047c5c58c1b0176394409a80ab1da5367e2878d0703d21f54568d4870c8e1914718865b2a2655642fb8b8b1926306c2038ad1102e21fca8e8cfe95a3191432381e52c0639420f4c50f1a0e146432486451c0211f47138e632fda1914324850f0a32341c700847d1c4e398c56894871c4a16a422f864103ca077c0f48797297e1f44a328c890cb6544c9f985f716fe07cc71f87c1181a02acad886cf1036205c6cf880510fe0c140778175087d389e28785191a0e380423e86490c8a389c73a8e958fa25eaa713c6490a1e14646838e0108fa191471f86490a1e14646838e0108fa1914ae88c89290e389420394dd04522dfc0f8854315a216a422f81e50f2e02ac30c825b0faa53ec182936929c6367a700cdb129ba5744a4386490c8a07940ef81ef03e208a42da87a50f6a196cbd5850b0bee39d471f8e251ce630346448b7f080e0eb471396029b6319243228db103de07c42da87b50a1636de7318e730b9230326d8d3f30f4a1e9c3e885b52f4e1924322907f1cc5341e321864515ee192473886471d12117c28797b91faa570c7008db11d2a3a142a28db70a0a142c04d80df096a00ac1358e570d3611b468382571f46133c7d44e958a3219143218e950e163792c00c5050a0e1ed4bffc1ff0b6d5ff60fc85f4aff71d1c2fa41898a0a141c3d78188848717b42f787af048554ee0cc953aae0317d40fc85069cdb19243238e6c9b731f446dc507f8c921914bf64db98c4636e4b804d93ae2e41fa3a7cd930a091d2e3a5874f0cf95fe634385630eba0d3cb814e6d9cc239b43838e6e9f331a147cc57f78f6a13fc2db57f5802a009c0a7500f8022403abf9c72b0cf95fc63e786e2afdf39143838e42afdb39cc3838e74afd7134c26b846f009a3c32bf4c5750aba53c47a640038c92191400157e78ada415abf2c8e50c395f8e06f802aafc302bc6af57df8aea3d4abeec69b0cf95f66460889aafab135478957d18c9219140478695094d5ee632486450c8e190c744847d1ce155e624f97b91d99535e45f88a4a1634284b8b8f58a15b50c481450a588fa534a845c0492fa112860ce80be8007226c3ee88a7111612840018466a0ef192432297d48a372244469851aa0c7160ca6b425d8b060972766c6450c863b327ccc5651f313f2e42e84689f33)) (q (ReplayFast.packedGroup 6 0x190c32486471cd619147388541252e37ec380879d0f2e39dcaf48917123221a448897050622141c0cc8fa31c19141e56a8ad30e9617d42f894db0bee189c1f28e791c1a0fec3b1444b8c92190c22545038a062e0c82e4197832e3ea2274c051029d112e73b85c91cc910ee28384e90c92190c0c486451ce2112c720862b0c52399456a8ad303261d2c33e86f11072515c28186c50875141e32181890c921914738844b0c5618a42cd81928a07135c2678ef489d3062432486450c8639c4225862908de011c00881930e0658b47208ad515a61d2c60784a91a4a597c41c44a9990a12a426b8d9e895305c4764444b88961924321818915aa2b4c3238e6b0c8a39c4254804d08de1d2cada44a98326112c3248643031239043228e7115aa2b4c3238e6b09521d2cada8b8c895332340c78ad515a6090a225c1930312192432286431ce232340c786490c86062456a8ad30c8a39c4720861704871d2c2a485f283c7078c3b141898312141c12181890326112c3e787188897191c321850315da2bbc22582430312143c2548db709d112a632385030c862bb4577844b048606243d387a30326143c2c08db70951140e3ea818888ff089c222444b8312191432386430a1e112c2558e888897112c0c487d115a1112e2838188883b08a432e42438312090c3e8841d08962b42121c643083a191428781890f4a1e9c0c986f10c8e090c744441d83261bc40c487a30f4a191c321847f2bf217c4aca81ed03ee107428185190b6639fc64a8615213a157c2ad8f530e06415a28cc50303121e8c0c986f108fe17c40fb87a50c8e190c2d98e528a07062428787a303261bc423f85018be207b432e441d8a1e19740c987170de61e9432386432e363a447298c951bc2384430c840d201240d4189841d1bfe110c1c1447f8a1e06240c985f70eea11fc310862909561e740f281df0c8e190c7488e53192a3784747840d298224bc40e97e1035912a6282854f107911fe0c481930eea1c8221dc43b21421c0c2af8f58889706240c986f10f4e1e94287824388fa5ffc28541898326143c22582430de2062423e98008313143c23f81890a32112a121c50f089611fc2808c150486190432184a915c615042e6450188be117422d874e89531b44700874b0cfa12a441e8205105a1f0223fc1890896305412181930c8a190c2878b851d090626225847d0896064c28781890de2341a0c4c50f0c8a3054321818915ee112c1218e8508fe064c68385850a92185c72b447f982a190c322818915ee2be422581930a1e11fcc0085050de21b4223fc47d08950626225850f08fe11f40c4447f8896305412181930c82190c23f81f9040a140c28097b70bd21eb42f8854115c6234223fc44b0a1e323c3d7847e991f143c225845d182a090c0c986410c86323c23e850b2f1e15042f58ae319e1323e37885f103ee07ecbfb97b68897305412181930c8a191c321850f1d122bbc5768e7f192e323c74887170e8e1b446db844a991f325c1218c150c86191c73f86451d12323c64a8aef15da59fc0c78cf18e9619f425485f2991f064c60a87570d9a0674647871a992f090c60a86430c8e39fc3228e890c4e18a47488c95192e10346f04c978326305412186430c8e39fc3228e890c4e18a43668c8f192a394c748858b0bee2bb4380879d03ca077c3cb8763125e20740d684d109ae12fc82e8549208d323e3238643192a3a443228e890c821bb4bdb8de1288210b4206841d1d3930562879547182a323c3108e9515a1323e28781930d9a191c1218c150c8a39f4aa386230c821c6464797b6982b143c9f981ef03e255425c2c5810b9914662ef85cc84872e1428785190486305432286470b92196c3118c1a991f07cc9f94bff8b922ffa646c6ef0de25652121c243182b155c39081928487191c32185190c8a3a2428781930aae30541218e530c5632543bf8de102760544642c1931eb2135c2678ed32c5a3cea121c6450c86191c744874715da2bbc2ab82430952394c6428c950c2a40d464695f91c220fcc6f04c8d8aae583a642d3e10de219f260ac6450c86191c74487470326143c3c187810486394c30b9499171b5facbea90a88487513c3788242970f06643a983e0970b1464aa6851903261c043ce864503ca077c3cb86470a1e521c32d95591d16307c7198c970c463a4c0c5c4070315146628c81ff0aae064c9f694829707134478948d188ba143c700482d8f5a16a42a745e9840a07fc320850f0f8211f42db85e90a09185e4169057099e42a20c5c617031648ea416c4cd09a641722e6c47d1a0d152622e97dc8a33143c366847f88fa142a21dd05d0ab615ac85085df215107a62e69087097241720c9c1e90326143c41693f303e211fc23e8b9e83d3064c0f4850f105a196c31086230bee5564a8994870c9207943cb843b1c42399c6428b7b1c76101c055825b061a33c221dc1930a1e20b40f4865b0c4617dcaac951308fe521c28c864911a23f542a497ef087639ec2e48c12887719240f281df0f2e1c1c7148c8d182237f420383930875234628c81e90326143c416865b11a24fcc0f981ed0c4611fc324864108b62e143a585f50a9616a45c14b8595ae1c1c56d4b83a9f61f02468c5df2fd239ca2e6c4bd099e411a2a4cb850e0e2e0a283c50f09571e9c3d297a888ff064c3ea850f0326) (q (ReplayFast.packedGroup 6 0x2f2c5fac00718561f142058c8d17ea1d923ccc7370e7e2fc40c684112ec21e62643c8ef122223b443888f110da1b3c6428b1f01aa0bd414680071856304c61387c50c22525c2068bf117963234a3f8765184606646438798991b1ad460247998d9e035417b8255044e10cc3cc873d18461934104815906d63232643cc2b0d9e321458f80d51796001c2068c13184e1844477881705ee089c3e28433190e1e6439e8c230c9a082464781af015e3012647c15911e221b412a833106d232365f683731231321e2068911102e1d943b182c7067e06ba642cbcb18f30c245da4c67a8ba301260ac52d0dc5304e5ff8b1f2ab62fe41858bca97ff1b3c9b04bf58c1a30125e8c435000e52c4b064b978faa55625c6c30717692e162c5846e83bb1a1c6b940f980864042079c0f303ba03e25c1ccc11d5209f47b44b7f8f8e0604302825a962f17e424d85da95c71cb4568c3bb0709176e32b95af0bb5217e261885e959b090486f4a6385fe031c07a44478fae111a4c9c517273d247e19f925085b302bc35a82d892331f5cb4d41d7a8d251d40eb49178446595a0c9c3f50325234614f809917a120b618683ab29851fce13b827922111e7687992a08c834924320913c8eeb2a54549802a8e9f264c4c8802a8633045c18c405f8c82017c9414641897e134493b46178d3612d22f4c6750d8917362e69183230e12e48c245cd8b9a4d7425f935a8b9b13449b2454f8a9e35341f78d328a9f10141f58e0a8a9308ec8d98a048a0f156c2b891b48a07140c2838e550b7a3012283c5bb17fd140e5fe8e470b8639321e4c4ed079112a694b8df489473f54b6993f8889710cc3ea86cf0f81069634986be8347069489681a322e110ee63d8e4f0c22392a18bc23301161f6a058c0b1049e3e42121c231062d02c60589059040e193c0fa82430d061a1c85590af09261b747a584851d8e42547f2810d213e41c414180ed0b422ce2121c0b120b2090c21d848f212a128c763803108964f1c41987f500f603b47f244a38162140a21dc0b10a9e4162058c0b104861a2421d8ec70946193432884a928e6425484186dd098642aa251c4a3223112a63268651097212a221dc495091a41c4344803f212a10ec0728507210612e427684670a33223445f851c8a0f3dcc058443b8ca202c4326843b095351cc841443ba12a123483880b100821a2401f84b909da119c44587dd08f2433c7d340b19e1e00dc121843b1d8e125484a851920b2134434484a908d222543fe85070162596c0468fc51e5e420a28cc43b0a91141e0758fe48a07124c82c44a98aae15c47d890ae89470a0c7f2443b9e1e00dc1218fe50506039c21d9083011a128c82c84a9016212fc24790948953112c3f944a3848653f221dc64d0ca23cbc21d8fc521b21a0c70790aa8897193c328805700b23eda21dceb32156135c26e9095091e4162121c44b0876090c7f282bd1eee40da121c24308773f141548fe4879312e4251964c8487090c7e18f0e848742bc2548353048610ec1e480950a06146480585cd021e0c6c1de85068b9b0d4c01d86871056092c2a7cfe5050615262498ec68a33025428c4503812a10ec82c8503201614661e685079fe6112a281c4a9215e090c1e4844b0afa0d4c01d86871fe60ef4a77831a895310ec7aa8fe5057e12a2280c6871b7a5c0a254cf0f012a0124b3b444ba1560b047f2443ba06e0af47f24243822a044c12143c98dd21b9c121d00b1e3a427a0f4c1150ad21b9c29e4193871e0c4c393873f0f861c240c989170e69064e43488710791062685f90cb067a42da0abc43b0326143c0ab81e90312077e2cd865d03da14640c5c6f10b0a1c620c4c50f087607a4aee859b0326521c0c4879d0c9207940ef87970c8e18840c58e230896321a0c5c19302ae10ec0f4862108de00440c4850f03164fcc28387a50f4619c437884b31b61062e0ab8193087607a4310846f008e0054008962d0bee1c0c28795dd0b361164a4381890e021e7432481e503be1e5c0f6822904861404254818a8a031d2c6928c670be9090e5cb8b1717ea304c5fd84070156078a0f4c19302ae062432486450486162cb168e3f08de1c0c02381e90efe12a460641e98326090c287879703be079432286490f3a062421d94871c4a1c0428041578a1e10eca43818903261c043ce86490c8a07940ef879702ae389412181e90a0339d428094dc83d306240c986490c8a1dfc71f81e928e6140a280c225191208a45bf85f7080e078c0558e3e8487143cbdd843a82af143c21d95dd0b36521c0c481930f3a19240f281df0f2e191c0ab86ef0de2090c7118c8708961884280444b9cde398438085488487064c37686f1087651242d9418b889631e20abc50f0876166ca43818903261c043ce864903ca077c3cb86470a0e08940ab8243159a2b6c4e18995152e15040c58ac88487143c32386490326062421d815708be141c0f6859b0a9e18842a082430c2e38f22cdc7d10c46196a2a7c719032515260c58c0a889738547228bfb031638ea0abc50703da055c22585198be21e8c32d41578c46055a283d3f30cba1dd4225c6210e3110ee0c481930c92190c21d8c8b0a0e112c60745078c9219143218e710c8e39ac38081e503be1e5c2a092971bf6303c28387172e36376c73c8e7703ee04cc20695e928a6247c2fb8a628a0f) (ReplayFast.packedGroup 6 0x2a6428980c90c4a18bc5528a9d0936559c46d88d5116222e449284f30f2a1384355956889c7256473f8a99152a144c33b845908b6117422f821d108217dc2728aa52a7629f427188ad15621f1439f865711de205c48888af09de2ab453689bd0c522a7438c87070ec2130c9c64a6d815606b2457c8410bee256473f8a99152a144c10e88ad15621f1432b88ed08be11742728aa52a7629f4324960b155a116c22f87270e4a29b41958aa0915b117c22e84e5154a54ec53e88410bee256473f8a99152a144c9f08627137a2a74055817f155a1f24a1f8135131d138e2728aa5108217dc4ac821d1cfe2a6454a85130192009400b845d08be22b445784e31d3a1f147594e9d92b239fc54c8a950a2621042fb80c9043a22b445784e309ca2a94012801708ba117c32b88ef102e3a74759cab127c2189c05d8a9d0ab646a274ec45f08ba54ec53e85f7035a26f43148a9d0b8a2ab2457ce7f153225640648a950a26087442085f7115a1394552845908ba117c05080ab137a564c314883915622a7439b87c50cae23bc48884e10d5613748d1931d092a039c89344e188ba117c27087610aca4eac36e93a489cb21042fb8959043a39fc54c8a950a26032424d88af0d5622b475484e4915b22b445888b511e63c9427948af9cfe2a6454a849b108217dc4ac821d0a26032422e8acb1d66195c47688ef11e622d446a88af100a13ccab38a0327ba1e6c53e80ad156224748d689bd1d3a10548c74eb38f922ab2420c959152a009400b80bd1cfe2a64289845d10822a942fc849b23563aa60568a029083117422f953b1cf6377c2f68a7d137a07e43a394e315620a344204e9d859e0b14a45447382761c442394e93954a2924206944c9d2316c45504e8f952a2564012801708ba52fc6dc89bd01762a9405592ea8c4b189473d4e8b87f65812742c215131d3a0e014801f004a005c24d87749cff1b5473f4e81aa762a9273fc45b08ba03842864e7d8faa477273dc18f1bbd39e64ac8a0305fe28a273bd48b2ad63c423c8c45b08ba031c06487909ceb172c5734e73a7865462565c025002e02f2518c4c5156d1e465658791146139c629695dc9c5338a459d4e6f8fae0eea736d68922a1372620382d698db0b5c6368dc89cc34804939835327151de63bc834f07951de63bc91d3067247023bcc33706a2496a3b6c7790eda1f0272ad4390c7d0c361868d8906062d92713ce27166539163ea95109c67084c2fe92569c630fbcb02452b81ae14ac0854e2d9c5a452401c92769c5b00dc01f919a8d2f1a5c34c87c09c530c2c6704e2799b60c1465a4e2598b25c52711d72b0b962f32710d55d2c31323664693e29c231a24b394e0f8e5e5d7a706c2e929ee3fca705d4bd0cfa1a7417a4b6d86120c2c67143d796da2cf41838b4e86f30de41eb4dfd8b8a37f2700d5490442082408580b527cd37fe34b869d2a8933ee5d98d090b9233ea6fecbaf0b9633f26fdc4cf097a49da6decddd18b636f26f0d59d1a91376ea6284430f8136fe5fa8129252d36f636082f29b6f0d1c2b98c5e9b631bc42a94dad8452042a6cfc40d1c1135ceb6497949a6733b4b9b8baa9a571cbc1db48298fa620a2683d35f0aba4d8a678d20b0ada4822233c4d10072119a652d5250e29325e31f863b0bbe1662647cd790c75319e34e8c6696d3116cba54b5596d22daa186c30d06022d52646c1f105ed321e2898cf486371ba418d4c85994e34ec1868b4698f351640604c698abe36fa633cff30542026417b4c5f8d1259ba5a2cb4d290e2d120a2c03d09b615e40a2846698571b342404c29a67e15c498f4c2781ae1b34295883c9847084c2fe865698271a74a514141aa5e050249dc3e712760af4b3e493b9276493c164917a97eb1cbcb724bf1a5fa0cec8f94bed8bbe34f23fdc7fb053121d602b8874895312a4a064b9d8022021a43ac27f2c6d17962c08874896b1a8c2f284b4971b23dc02e84b0934b5f5c44e44fb813613ec258492f8bca5e5a496c27104da018c17a489388ae01642d0800d119a14ea43ac6f10f33177c2a94765867a0d3c1a991f487970f2c19d834d26a10f2e901833523f10f160ad8ca52e0906b60bf83fb03590d96a55871a86c7162cba842d798be31b48f08c6883c315dc61441db8bbe58420ecc64f2b45075e5e581d7171a2fe20ebcbcb03b21f3c9eb8b9d03b6516ca8295352d360f9c2098007051a2fc40bf81e1176a075c120889317961f3c36784330d861dbc60294a30f8202bc76d41e187120954391837517da0c4c1e2887506c9076e5e58c79163d07660ec8bf9171a2f2a0eccc2b1826309c3678433190a2c7c06a822705ee0bd43cc81d90e7e1cf45f88c23053619340cc820903b62e74ac2850f02163bf408641db844e104435e844483b31b3c06a82f5051a001c17b82271856309c5e5840b191a07845ce8bf512562494496886d10e2213c16b850f18ce09540ed81d907962fc42088be9088a1ea49e183892b960c441bc836317d90b5e646800708161b3c06a82f5051a089c08580a105ae09045da41e188161b3c06a82f5051a0bdc12a87c50866269c4d286112b0a1d94287892b125e24b4085810d10da207442780a128b2010403095f1289a06bc16b802b03c2308c19d834706c62d849f38bec8f33321458f8c13184e30ac47888ef10da24446438b9d0f32)))) (q (q (ReplayFast.packedGroup 6 0x1dd2239c45b08ba13920eac67b154a075455884ef03ee1d843138a9d08e62aa422d845f0b723a4233dc47316a62a6455481d51562094c51480250ce617e424d95a11b8222dc45a8a7d11ae23b427989bd05462422279c91d0f26308a239c44503aa559455844458052007c01280170eea11cc22244ef88ba117cbfd447389de2aa44ac8473043a094c514845d08be280c73c80ad14c639dc3ff828f116a29f4ad08e8089df0754558837909de2a62222ca990a461112270c1c90b3111ce28785151532111622d845d0a8d07560ea8aa92e4e2ab20eac1d52a1626f20eac1d508e6117c22e81d506f22a64270953b14fa094c51480cf152a186410780ab0a2629b440d880501ea0c0c4f041d5888a1aac54a861908b6117422f8aa90cf61f1410994d312b202ac28b81d50cae29f4477953b102e3a4a222c45b088a13cca69867b9552084c3e28a950c32094c514845d08be2a645a9865711da23bc45a881712225684acf8aa52a7629f40d684cb1d1513ce2228aa904261f1454a8619033a1d5c0128459002e117422f89590176145c8db86570c7623bca9d881714da29f2272c5251b0913865528a950c32094c514849b0e52236c45c95a10a2611ceaae8958888b2a540ce802508b2005c22e852d2346557405d437988b6117436685270a09094e270837909ca292412984e106f2139455889bd1cfe2a6433b845b08ba10342228ca10e36108c9c184ed26f51116270837904a613944de845f08ba1114a9d8aa503022ac439e84f315521f14206821308e62a7430292571bde04b438094e489e72ffc2704445888a1382272c5312ece526a129c4e104a6516c2098445804a19cc272425389c20094339845d08be094c552953b09c9094e222867b0f0a13cc73f8a9909c2005c22e8a9516a6126c298825326624df450182bd250519ee2798aa91cfe2a64270845d152a14c4afa44f3aaca1382222c37909c2009422c801708ba2a54060853123450de673f84e1088a2a64012867308ba117c501837915621b3ca9a9361054a2a54362950d15522d4ca9d86b509e618343e28aa507ce5cca1bcc4e101aa111422e9593154a19ec5018e7f1532088421980250ce62a5424d95052a6a0a944f0950d273229241bc82411f0519ee270867b2a0913ce50180250ce6117422f88b109e649cc9c082a9102a4b9a279c45d08be0af41fc928909e629f2458ca03004a19cc22e845f1c0e4cd440ac2a509e754ec7418aa4888b00943398445082213961529534888b035401295f30442007c33993e3088a1e9c4179545102a0a92270c4e109e6139240ac4111ce50f2e3b283ca89e70d7400f827127fa07c41db965689cb13cc27084e5004a19cc00b8815116225d44bc81cb08220a9412989d912f926b61ba827092f319dc00b825312fa26a44c18979134e1c6c2058709048249d2458d787102b205445893d7139d22c640a845b08be26b419593d7116126b69eb89b6902b205433b89dd13ce1c6c4d689e493b31b148d949ad874e005c12994d9135a27f44ec83b700ee090487149ad88b6117c19589ad00ee278a4d6c709002e094c33b802921e227a42058241224a26b40e48411065208fa4f4c5c31421279622d845f14f20cac4f249e793ba2054a6c94e113e2005c1298a1b06122b324eec45b08be290c19589dd14a927962e18af49163170c4e344f389c2139427988b093c7170c4f349dd8b86001a4eac5cb15b1263e32489969163205445885f7131e02ac503498f93aa39fc50580c9143e083c33b86732ab65d5c28a87c51d3201dc4be48b1833a009400b80b9102a39fcaad950d116227b4a9f824114b522c6a86819d004a005c05c85f711622794a9f824114a122c6054820f0ce6116422e851511620c248ba91732a422b1c36284c322f522c622e845f13ea103cac288ef102e06b4a2689dd2a7627a2279c4e109ca06742794841a4f25132279c0250ce613ccb2b844703e2104c15294e289e71f4c012867308ba117c27993e308261dc415288412ffa538a279c6cf086607c40fa84f327fa1f041ba867a915f093c8d944e589c2139440ac96f2ab65c844b544e589c2205427248ad8cee116422f871b0b2521c61118417299d205673d82230cee007c012867327ae1b3c3eb8be928be0a943aa97bd0d7a0bd413881f9040e2052272c4e1004a005c05d84e48c4b4be49a4833d249913ce01286730f5e1d2415282f489cb13cc31287610fa6007c27288410826138c2239597105e3812420c029003e009433997bd054a066c13894e303e2081c0ff945f102b0dd417744e5804a19cc3a4876f054a1394acb476188ba117c69a46258ce61b12279c45908ba46dc4e089e32a1a281ca9f8241149913960f894e289c71f4c209977329a113863678e7f1532256422e845f152a144c2718aa909c229f4a9d8aa509362b2c754845d0a5a469a270c4e31552256473f8a99152a144c27084e51561138627084e31552256473f8a99152a009400b845d0e7e39144de80bb041e02ac30c83fb14da46ac40a849b10e252046ef8aa489c3138c55489591cfe2a6454a84ef15623a1427044ef92b22a5428984e58a5a3a3a270c5f7084e39fc54c80c90c92116c22e845f0e7e13844de817f07f629b440a887111aa1facab38159154a52042fa87ad0b6e2a840ae898e89c31cfc2fb87d51cfe) (ReplayFast.packedGroup 6 0x57f443788ff0d92260412983952f650de622d845f0b6207dcbb187ad09e60c4433b845906f2172c4e68ae50c661c6c52d8599062607241f08a8a86f3116cbb187b508ba117c2d881ff0a1a07dc3d685f506562b9c58189cf15f62b6410c8633136e144424d8b0911da23e445a88872b3e28f45e8825283c719ec33b867306f2168c57989bd15ea1f0c1f385f70c5e18844e38ab915d61cf40c0955d12ca083c05581e30e1229522d1c45908be1e0c4f1859886f30de42d18af486f30de44e381bf06222ae43ab8af30cee116422e8a550e36103438493c526ea13149c145a395e619dc339862d13790f1620394852aea573a1bcc62f15de0dae33b86730b4506fe33b867306d60de41e289c7037e18bc57785a390f62bca0dfc5a30cee2b7c38f86770ce6116422f9211037e266c2e394dd15dd19ee56f86770ce61e4457945a38cee19cc319954313d90f161bc83c50a0f235c3de8b02878b0f142d185072a8625d2283c3c50b4626a41e285070b76542c4e24507878a168c33d83c50cee2b9c38c8507102a5d0443445a38b7a27821e2c62f12ea170c4e74379878a1d841bc89790b46170c33d43c594061d841bc85c30b760f143948a4d0156266431689a9128e101ca8b87d903a90f161ff840d04a60754a43850f0a5e14844cc862d158e17dc3168621148225cc56e8aff041e06041e24a038ec20de446bc5bf116f170c4d145a38b4622dc26288d693fb1c6ca7243798ec20dac4bc86770ce60de44decaef10f7172c4cd43798cee19cc1bc8af50c5a2b7c3c8c5c913350de61bc955d12c90de63c88ab906f22b3c29692e28ec30dac3b08af28f23103452a47618ec21e42434c45908ba117c9d684c52739205622c845b0ab615742d0938c8a0f116422f8507233e15748d24791934e16f457347618ec221a44bc862d0f2221ea3b0c9790052007c01280170b4622dc46b84c5137a20542c78a4d0ec2116c22f89fc937b067446b89bd1462168a4fed1fd0b4247fa4dec029002e117c2ab89bd0ab605548ff45b98b7227d657289f19cea26622dcc5b90b7a268a4f6cadf15de27062e3899a937b116422f855f0ae64dc2394c0250ce6116422f87290b4245348cf825908060ac412982a322c91ca6012867308b2116c8cc914704b20ac4201872922c1205622c845f0b32067440a48d788b2116c22f93710b424db2434cb0306d621a245bc45b08be46342d0919290d32bcc3dec5c1134d1e4620387bc8b47116c22e845f26ee16849bf43c5893610acad086c9019e22dc45e88d70b46175a1b5c9790bee116c22e845f06565d8c2d887230f4a1eb43da815903ee07bc0ff85f50a1a13c4279836710de21a443e836b134e2bec56c89bd139e08340c09641147a094cb038b090f222b0c581849b0a220f124dec45b08be16c40ff845d2ec61ed42868ad903ee1eb42fa8afb134e1c8c0ac84f306ce21bc47a81ef136e537458149b78b8e086473a863315862c2428895f686d725e422d845f06565d8c2d881ef03fe11743da850d03ee1eb42fa86770052007c012801712de26f42e585c5133e265c4cc836b12ea07343a7858f064e26dc4c1436b8bee06741b549bd92f225bcbb1845b08be0cac2d881ef03fe11743da850d03ee1eb42fa85f713462be456a85c915ca0dac33b802908ba073455f858f064e296c4dbc49b26aa4d341a7925492df116c22f94490b6123c633d88f10c5e2702478c5c9156d1e46316879090f752740ea47bd8806287a279c45b08be16c40f7832b130e29d42e594dd14e513c61c487bc878b23d443d84f286d70dac22d845f0b6207fc22e97630f6a14340fb87ad0bea0cac33b86730b9627345398af915aa08340c084292e0a0e6c32283c510d2033c43e8a3904a6363c201975686d7116c22f85b103fe1174bb187b50a1a07dc3d685f502b21c8c195859f0052007c0128017133e261c4d3899712ea268c3a78511042606043e4849b0cae2c5c47888ed0f3621b445a95df06d6568427883992e151e4622d845f0b6207bc3c88961134e1714a6e89a292c3116c22f85b103fe1174bb187b50a1a07dc3d685f50f4a00a400b85c90b8e2bec56c8b032a86545c0a789cf158625bc09a80ab093644d23c8c45b08be16c40fb845d2ec61eb42fa81ff0f4a0cac5378ae713322b842148e750c8a2b94aa19517138a258410681810f220f124bcc5f708b2116c22e845f07ce26dc4bc89bd06565d8c2d887ad03ee278c2fa89ed0f0616645378ae713322b84b828e7510de2b9440e9543138a0604a4249ed8cee116422f871b0b3229bc573899915c22ba453397050e7a1f0c3b1891110d526f64db89bd15ce26dc4de8adf0b8626624f4c27904ea441a4f3c28304ea43d24f2c0ab1dc526f633b89e3137a53924bcc97913c7072440a49d9850a317a4bcc9d9136e25e24f0c5c315cd277618580a904b5276633b89bd8f061c6a4dbc5570052116400b845f136e59ac90849b78aae19dc7eb497d83fa1f0214bc03f0d120a5a4bcd4e514a50a5e26082971f2d256634496b488cf13b423388a30f7d23be0c683dc8a7f191c322853e8f7b11243de48b19b9231b240ac029002e05323b0c1330e9d1ca612982a28cf700a400f8025002e1d3a277c689278d1396a0d846884cf1a3413344738d565d12222c5f91b8107562228029003e009400b847303aa)) (q (ReplayFast.packedGroup 6 0x289caa997c90396549c51b8769073e23723b4c1952aa6072cbe49527146e28ac01186750c1a17e43b3ca3f146a558425995928cef28ac0ca850f0cee554cbe481cb1b9a28dc2889561145919de4fb814f144e19dc18389d68cef005c51589f7029e289c33c86750ece1da451b87cd0a2e14444a78a2d184e55845c589b1033202bc33b4769832a17a43c287cf2a8d1d9e4fb86c7846e08ec8d94195843e27dc11b823b0cf60654703876705521b1a3b3c23704761d96bc292728cf708dc11d867b0e321ca68a182ad245d1c6615482bf22bd19ee11b823b2b7d087e4fb814f144e0ff45104195829e289c11e80230cea19ec4d88a2b0bd25f240ca86312ac2289451b8a2d09661f3410f85112b2628d40c38741162d19ee0ce9552873f28841acc14f144e0e7c4bf414f93ee28843b28729144625fc51d839b0e32053c33d8a250626064cb828a3f10d6105c43289b102660d623b2c72914461c6433d8a25047a08dc11d8a210626494c96a82a925e11d8611c92a28e5325fc11e823917ea28cc2e18a3a8e3319ec5128a2107e60fd438c8a3e829f28840a78a3f0e1228ea0a7c14f0e334f5c4d8414f944225fc0ce8701047a009c11b823b002a04cc0a6814f0e3227dc8df82ad2aa644aa38cc23b047a1c0411b814f067a27dc15491e48cf708f411d80cd1362288433d813312fd19ee11e823b019a19eca6f83dd03da07e40fe8761147e1c644d88a21081a1ca23b0c42d002a4fda394c6790e36480a38cc9b11442103411e8027046e00544bf814d02661d948e2467b847a08ec066841313ee08dc11d955308b317a48d941998332116233bca2b146e26c4512860f1cb5073e112862f039d19ce3b487930ecd18f618e83e4820f005c08380b72a9118de59e8b390b7e2cea2ebc6892dad16e61f083dd0d4a40ea2d1c0d72c5114360e38507812e2972279c03d1e1611a2278c7c71dd610e222fc2b10fd1117622e92ed266612e4991445da6624cec260931e88b74f0498d41a3834654221fdc3fb1b9d116611e823b0ea60f92227c2130c1e145c0558e98888b45d498e84dd26690e5605e936686f302a4147915a86d71fcc3ce43678d1a0454121432b89a215948d74253a68e217c99941e3a74653cc9ca84cb234907563f3913882b31444222414fa37a476419e91e2819b10444774025a2ba0092065d2c1247e0ad4985402987460ebc0034025a58248fc159916e803f1f5429986e2802f00a422c801708be007c0a780cb13e21654096814d08be007c22c814f019627c42ca80251159032e1ca814e804b032c22d845f0656007c33b802908b2005c0a983270b264e643808025071221c4a584025829e116c22f80cb0b6207bc00f97630f4a197c3da845d03fe143401287ad0bda0564391832b019a269c53a8afb000e2a3c10c818706260d9c437886b2c82219451e835907d2094a066c14f08b6117c06585b103de007cbb187a50cbe1ed422e81ff0a1a009432487ad0bda0564391832b0b961f244c3899f1306262c21487410626577c435886d10ca23f41ac86c907d203320a7c45b08be032c2d881ef003e5d8c3d2865f02b20cac0148459002e268c5818a730b920e6c1bc85930b2a1c0409693cf029e2c1c0a68a5b27322a2c18995df10d621941ac83e927ae07520a7c01f08be1164065845b0b6207bcbb187a50cbe268c58185c906f2164c33b8f34826b483c904855f2735032e00f86770ce6032c227899b15de04d4aa188ad15e6172456f4135803e00a422c801708be539c065844f138e19cc33b899b003e00a422c801708be2b7c0a78135241e48240dfc559240d032e0df836a803f032c00f850703c5009656a89d5132d007e4b7801f09e2009400b8531017913c622c845b08be16c40f7832b2ec61e9400f85a3039613c43da86730dc64f8c362877f077218cc27989f48b475d9c00f41e3803e009400b80c10b46007c57781e30cee071c31989fc8b4718bc33d44f39a0e15c42ad936a872b171c1ca41e38ca619dc33985b913822b7a00fd50d03c6007c227c0cb116e2c0a0f1c01f037f17042df89a6819b094c4c040cb88b2116caae852d29b2125a00fc1e30196007c0df88f11585007e22d976308ba117c2d881f70f5a17d40ce801f12de18ea00fc029003e009400b81bf0c5a1d3c0668ab6837f00a400f8025002e06fc3a743799cea2b920dfcabf0b962b0a066c45b08be16c40fb845d2ec61eb42fa855712c218f2065c45b03c6117c2d881ef29ba06fc0f18379033a116cbb187b508ba117c2d881ff0a1a07dc3d685f509e610a40ac85f7089e116431b85570b4608340668b0315f62b64288849b1c5a032c46d88d5117223b4acf8657147a1f3412940cd82b2116422e85cb15f22b5424d8e2d019a143c289892912d503360c08645041a10a422780cb11b2236c46f886d1172208caf3959f0192095451c950512d5032e0c08235123a175c3cd81171ec622f446680cb019a00322d1c235089e116422e89a3134e267c4cb898f0f92084c0c085110936308c71688ed11aa1fac2eb80cb019a045c3f18f6286f3116c22f85b103ee1174bb187ad0bea25bc1bc85570c6a25844d183958b8a269a1bcc45b2ec61ed422e845f0b6207fc28681f70f5a17d4279842902b21c8c2fb8379134625d44cc89a7133e265c4c787c90c66144424d89a90e7a) (q (ReplayFast.packedGroup 6 0x7ac05c82e305720a444fd835f82b625ea148c67710d605fc0f5814f060a0fb410780c701ca10ac11e80230472005405c89fb140a02ac8bf91591de20d7c148486b81ca008c00a80b9057107ae33b83ed041e039411e823b03aa537c0a78023047200545fa80b910d621ec0f586471f6a2a141478a0e90f70b8c15c815d941e05744bd42b9841e053c0638237047602a415c82d485c7075411e823b29be0b8a435c1d5047a08eca6f817f05c719ec4ff41eb829e0c14063842b0fd607ac43e885723de1e543e582e3151a0a3c50c47618fa2562a33bc0e5047a08ec0ea94df14f6008c00a80b9116e28021f6c4010cee0fb41fb8a008cef08f411d81d529be10043b38a7a887b07bc1c34401a93a0b7a172c84b28da0b9216fc43d047a08ec0ea94df029e08e433b876113fe26bc50a817f0426205420092a307860b8416f886f13f60ffc500945b10d6274a437c31313f1205611e823b03aa537c40a43ff8c86053c215823d04721f34425888510fa07ac1ff88fa8ec308f411d81d529be2054aa9867a8cef10f433b82ab055221ba33bc14f03aa19dc4a6945b13bd19deb22814e887b07540a78023002a19dc21e945b129a02e4b1a89af0476456c0558a04887b19dc11e823b03aa537c11b8a010ece4b549178027002a27e419d814d087919de11e823b03aa537c33b887b0ec229ea43dc23d04760754a6f814f0046005446480b912aa21ec17f915a8cef08ec11b867707ee48bc46b95530e31235e11d867707ee4b0a464d45b03a922f619d91da8cef22f411e823b03aa537c0a794930cee26ea45ec23d04760754a6f8023002a02e445b8949102a08ec8af88b9815a26fa45bc3f70cf51d8611e823b03aa537c0a7867785fa1d9c9614211829e0bf417f895683ab053c10881d5051e19dc11d85e9116e4b9a0eac761042207540a78237047629ec17e85e91c0d22de11d8237042219dc0a7828f245e0b0445c47e9916e18443f448b98d56381a45bc9c90bf6272a3f4c60515ed1d863b0823d04760f740c695528ec319dc33d82108cef1d8410881d5047a08ec202840f0cee23bc4dd47618422075411e823b155e1d841f58403152223bc4e847618422053c0ea8aaf05fa08ec4f9876104ae29dc3f495a715211d86108814f03aa2abc17e876085230a4421b48ad8c0a5212438c7370e7a1cfcada8a8686c321f442888850856031c10d893906c207aa437c14f046e08e411d9241245e0b7490f443d829e08e411d91e923b60b748eb44398faa510a200c14f047a08e411d92d525e20b7495943ef8326291a10bc157205d08460ea8a01029e274c180821103aa19e411b8675047228744ff83ef0f8e4a8c7e9924104ee10e4442887d0802085cbad43ef87de2802200c14f085608f411c823b25464b0c978825705c20b7c1e089fb2c1607ac1ffc72322d50a6621e884b1b21084610889f30fd229dc11e823b07ba06344e8814f04ae0754557830104724a8c1ff8a64842308f411d83dd031a07541088299137610044d944f1a9ba18ea14cc1d50422101c5004211829e0a64108825713a50a663f489fa842308e411b921f047a4acc11d929d07ba06341ef873703320ef40ea814f13be28044e98a13135e0e44302821116fe13c46f88037067a1a1c464829883ab524c0ea47e9847a08e411d83df07ba1eb4b8343f593f228640c989fe83ab52740a7823d003a08dc11c801507ea07544e988ad010e1fa443289fb04ae436c87a833513f1219600b8679047a19d411c8bf518e91fa60a7823d047243e412b89fb14322fd42e18a0e83ab21943f4814f047a08dc01182390476005406683df07ba02e43d681f703aa0e1c43789f304ae29da437c14f10e2103c12b89b487eb08f411d83f5129a25c445b840f07f221ba45bc8b912950fd645b8977293a0fd42e589ee916f08f411d8077115a22e445b8a650fd2102406689d09173053cb1a886a916f103c20589b3047a08ec06687e8915b19e433a975a90f726e4054895490e308f411d89d3081e0fe44ed80cd135521be4aa80cd12910fd6582886f14b208f411d83f5081a2a2406689ca90df219450a486b803a08dc11c801524824a8c043886984f2442a432c023002a5664411c0b90cf5205640a882313fe10244dc482387e20fcc4d7481593f229141fb89b28fd31fa44fc8a4507f229923f4c7e907ea102c4ff47e9943a0fc454847e78cf219d457847e38b4a258a3dec9950b962b5a3cec3e913f11e6e3e394608f232a9c4c685c1153d1da64ab895507da25221f7c3ef13fd1d9e3b389af07da27fa3b3c3eb080626e233bca01155e0fe453d439f92ba02ac4e143598cf21c6a0bec3a902f9053e0a7821f847208ec8ab41958c8a060410789e4829f28ac10f814f144e19dc1ac8195146e1bdc307860d0c0e17e44d88a3f145e28d4a8f8a330b8225fa0cac9f7145606544a780ad06b20e7c33b956e832b0e7c33b819513ee08dc11d8767146e14cca9382450f0a17a23b3c3590cee28ac10f814f144e008c33a86f70c1e18342fc876713610d661cf8a2b032a27dc0a78a27046e08ec1859169129e17a43c29527146e0d644d880af0c1e459c154914e86b327dc0a78a270616253c11b823b073e45a40ca85e90f0a549c51b86771456087c01186752ac2288425983592b2623742fc8a34873f19dc0ca821f029e) (ReplayFast.packedGroup 6 0x47bc442887f11762444ad0959f1426132c2648199102a27fa1acd7c903aa005420b87d90bd20d643638a05143a27e4388949508dd1c460f194430e22283224dcc5127a23062034c06926ad0a8e054830b1261027e04f86a70545079e064830b043602b4abb849b01ea1e540f387fe933f5b24aa18d0093370dd43984999a4ea0cfc929499781be00aa4c7c3e504120ba4a8145db8302084c2ed498d8b12583a0a1c0010012050a309c0930c25262ea2b953a930f188432f81ef29d9260e028811f0b0e054a4c0d6ad04cd25fe3788585299925f6017963e8817102ca604017802e382a4bcc0171c0125d600b8de281f3005c07c474b802e1d2a256c017095925ce00b97f2832f005c0cb496f802e58aa4b5c0172a1d259600b946e92c3005caa446d1802e1b424a7c0172b1d251e00b94e8926b005ca25491f802e52f248ec0172b8923f600b941091e3005ca8a48ef802e53ea46ec01728a1236e00b893491b3005ca3248d7802e4f9a464c01727c922f600b93e88057005c015467d802e19f245bc8b7055255fa45bd237055a452a427c84f27a922c63608b8d27265efa43dd6b7048221be5f1800690d71be42f0855490cb1d64333484f857e0b048dc42d1923e48f214cc23d046e08e41a996b282bf1a04a0e412f877252c401240cd82be0b44287812f03aa008c33a85e9019a123424994d30966213c0e5845d0531213e8c48298904700e4232456183f625f216fc21b05bd0a5e2b08296902b1f1c71844678d02119a3f9c43511611de61f38778880f101c5bf4549846e15223dec2750fe51e763a393ae8ed30c0cbd6463d832218f2277c03f09dd1d9e7568b8283bb00dc0ee41e18d0a0782395c7d72865112e325844a8cf758d40a7467793be053a331c0952989055e0ab8f488c63055c7f0462382ae4132303c1571d7d17fe0ab90928a67055c801443f82ae407a200c1571f7d0ff60ab8f8487e3055c78143ed82ae425a1f4c15720f50f0e0ab908e8783055c84d439382ae41a21afc72b2ea50b961f491e085c30e4cb04415f819a0b440af82999322172c560415f844214442d187bc819b057c0978237047611640af812f03aa053c11e823b0142072ca9385e9157a2c1435a82e1109e220c14c8aa7019a4b3c1478a88853307541f387c705310b860ea83e72f3e2962168c15f025e14c416842d386d6486491f827f21bd0b462f4823704760ae6b7c924882bf057caae8a1482bf07541f3814f047a08e40af8bf513f6095c15c884b05a60b4215cc14f047a08e45fa89fb04ae21f4428948f214a28220afc2b902be053c11e823913f6095c169c86f253d057e15c81d507ce053c168884b110221b450789fb04ae057c1c8866285a308f411d89ff019a280215cc65310c904be0ea83e7029e105c09782b90c625584168828f1402285450486c9019e0b9412b886513f50b4615c95610c6208f49cc81d5082e0f9c0a7823914f62a2454086c9019e0b9412b8a6917ea2a142e089888573075411e9399025e051c20b83e7029e08dc11c82b91402253410d839d018e10dc442887d100e214416882d311d601bc13c80c3291e148c50442d38a1e52fc50a851714090b460ea823d2732105c50083e7029e27fc11b8239243248f4170825707820f0c4fd83ff06bd0ae60a7823d273204bc0a3828f04822554be48237227a02b453f41eb8d021ada0a3c14f148a0a3c4fc412f803a08dc11c823b002a04bc915929b04f2021c880412f847a4e640ea841707ce053c318956103d60ae40978a01028e2822097c1d5082e08f49cc86312ac207ac15c8241025d0ae60ea83e7029e2a245538ad3073a3c44429885110e621f414c84370f26557a097d56103aa105c1f3814f046e08ec0978a971e22214c42682d305a21aac0508531048a1444549412f83aa0f9c0a7884b025e21f44288f11156507ae0ea83e7029e29645238147149d07560a7823b05720fc41fe828f2586053c1f883fd03d60754011867505fe0bf49eb895707da2a9cab08a9309662a5cac9815915450ff600b82b903d607540a786790cea0ff4ab083eb142a28144a685172b32280418286f70c0e17e45068a132a3e31d21fec1d503d619d401184b32b260ae40a78239047628145048a1309364b8495c82dd26250fc611e823b03aa537c1f889ff05725f2433d43f1847a08ec0ea94df14fe0ae40f5814f004619d431895612f462a2425983f113fe29ecac982fd150e17e437b43f195122a042888a7e87db07543e781eb029e008c33a94bf0a4e2a4c28784b3152e564c5518dc10bfe510c54d43eb8a4e52fa1afd54314290cae8ad82b122790b8e03b80ee85bf0c1421f42b983d607549eb82b9047a08ec0ea94df05be29141fe89fe85bf0ae41f5879c857308f411d81d529be29ec52383f1140107ae0f5823d136608ec0ea94df1372205414882b9029e0a3c4d742b9847a08dc11d92d5117a48ba148c027002a05320f5c1eb047a08ec0ea94df004600542008291129a1da4411429188020b7c11e823b03aa537c0a78679004e008c33a80152aa60a444ff8a01140a1d9c6c38a090966374ca938533141a11bc2fb86232346284c2a9877f093637049b7832b26fd0a460ea9553080208f411d94df116e29ec3b3867a83d70b7ca4e81ea82bb08f411c835f13f62fd40ae41eb8cee0fb40728023002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce8f991e5067a46fa006c14f019e031c059800d02ba07541f3813102f604e44d789bb0f9a55dc4df4139843a07541f3814f027205b417f80a914c6201447988832b0a212c5578a7b0e920d6a09cc1d507ce053c2fe813914020c1437b417b83aa0f9c5698a1515122a9c0cc8af703ce2af2098c0cf016600340ae81d5029e04c450a8a89139602a40cc8413041e298c57b8b05100206043f4881727dd04c6011800d002a02e40a780cf016607541f382370476087409889af13720bfc0cc8413139227442398dea826308740a7813102da0bfc0548a630ffe200440288b5102e23ccac2817b15022a445438e772b3e051c24c81830c1e29fa0c1c74703aa0f9c84681af02f204ec2f98627150505ee0ea819908262bf20b6c9ff0332284a098c21d0c86053c06381d507ce10ac0c085fd027227fc504894308261b2450e89f92b0a1f146f5873d09ea37bc47685db1c661a4447d870f026104e610e81d507ce053c054884114c5033e059800d02ba07541f3814f085625244ae894112d225541098649019e1b240cc8967030217f44a6816d082625c44a895850f8a37ac39e84f51bde23b42ed8e330d621ab447d81318e0a0a6424e813902621a2c121416d83aa0f9c10886f712ad02ce33d80b3001a05740ea83e7029e25244ae8969129a084c0bf828f1dde3c4424c885710a623d445d964110e6552cab987930e6e1d0432b89670bee182c2d385ed12be15044b140b3801a05740a780b315a628544e5828f041e02a4788956b14c502ce011800d002a02e41de814f02da02cc4d9814713f202a473b416d829e08ec4e18379141102ce00a8027003a02cc4d789d3029a25ec043813300ee4342059c14f051e39dc05488b8801b05740ea814f0cf605b42088417001a25c450e8a9115b62c141478e77015a2b12006c1d502da104433d815d029e0f9c11e823902f600345698a15151229641478f1110a621cc1e3831314e22fd457689a10b862c02006c1d5082e10440ce823d0472003454089ff03062a145fa8a69030a02cc3938a8c830b21c454185c71311060e0ea8411033a105c00689ff150219e401380230cea167c0c180b30e6e1cf454384b32aae20e431494cc816708740ea83e728ba02ca0c1c725151902ce0a786c90f8a0874321842b11f624dc47f88ed0ffe216445d942529161c340168184801b08740ea83e70e7e0034504945d1565003639f87c50c86053c215823d04721b24006885711fe3c4414780b3141e2fd40ca40b38cf219d43929758801b053c364873f0f8a087432180c7085623d440388bb284a195ca45870d2b3e552c306802d00b2003405985a5126e21640c240b3a87611ec345880c801b115404681d507ce053c11688a111361ff400688a70166060cb1888772ae505ee0ea83e7029e10ac11e823912ba25a44a6895512a2192436487c50e7e0a3c788885710a6215445d88730f42552c1e3831312a62fd43f1416d8cf605740ea83e7029e05b44ae896912ae192436487cd10961bdc442887d0bee22ecacf954b093205ec4b886090bf6257c4b3818f033217bc4aa85410fc6582a0bdc1d5029e1054ac98955129a40fc4b3416d83aa053c122817b02da2c145698415151228541478eef1e221264429959310e656f457b416d829e031c0ea83e70f9a05b45049577156505b60a781d507ce1f34530884b110a201c475802d10fa214445d86f7033a1b24acf954b1e22523c264808d02da17540c2c29104cd05b602c845503aa0f9c425888710fa1f3410e8643029e031c215822d126e1694a1d88a1113600344539631030a1fac1ff836102da26120bdc1d507ce053c54b8aaf082a29ec500828f1dde3c4424c88532b2621cc0bd8aa2848b091416a835914d608e411e8bf50f210d663e2819d03aa0f9c0a7884b0dee2984442887d0c1a17ec40388bb10a223ac5598267805a01bc050814f046e08e411d959f2a963c44a47808f2c6222ac3f687fd04ce02cc06186dd23650b560ea83e7029e08dc11c8aa715a61f1c53091ef0142221443e880711762144475959f291e01bc24c89eb04f2030c24786dd1cda2af2122c1d507ce053c1228aa715a61f1c8f7887d10a21da44f54245829e07541f387c5048a212c37b8a61110a21f430685fb100e22ec42888eb005a2acc148d59f2a963c44a4787692c6222ac45287f70fbe599c2e0943a848b08740ea83e7029e2a5c1228a7b0332280455195f71bd623b44798851100a3c4415d948a848b0fbc555420b8422082c1828a00841708444a64195943a0fd44fd415d86b20a4411d82370a5a008c00a80b902ba09144d7894d08b22814055917682bb14b40118015017211643ea81d5029e08f4013801d0cea08ec355876f0f0a12cc3308a5f1b72082c0f683e502ba0654559895b137e1dd453f80cf01520b520cac14f032a25244ae895527b2255a0cac1d507ce053c11d80ad22c60a3c5408a7b03ce2a1a0aec14f085625344d78a051426031c0ae819488b3008c00a80b90a5a1f540ea814f046e08ec45b894d03560c14371950114010a461ac829112a226cc532800708b2556c52344598f8607541f3814f14c202ac52542918cf21c6c11e8237052214b48fb4359846e08ecbe483592a8611621acc675004612cc1ac894d140a282450086c72a862872363c14f060a07541f387c714c2) (ReplayFast.packedGroup 6 0x401a198c64b0c9e126a167c33307de404a10cc18301620e2410187b706620e0c10c812d06861e0c6d3421987121edc10183310706060c058864b0c9e086478f858f0c7204747f58f751f563e5476d82cf17890866327865107121edc1018331070a50341c186f3030602c42a6864b0c9a0d0427a871f0aae163c2c58f4f1e863cf42d08d011a0a33cc67f8bb11c22086439e881919d513d60c180b10a9a193c3c18343205a40cc2c785a1133e0542198c18301620e2419683430f060cc478f832f093b369c7964331865a060c058838906861e0c1a3833088f73c8c1a38f6486630cc46d38f6c869711ec7cd834b1e3d11ee1a383491ec111e61c487b7040609541c283890f5207d478b432d8712060c05893cf0c7240647b6832d1ee911cea3a8ee888b30cfca914455912e230c6be442b80620a1428043ff856a06921a1c34307fe3ccc1a08f3687ff0d1c1a6901686873dc478f83431ee90fd6327865109010fbe1a48f6c86670ccc1978f9a87d709f4b5243c78b420de4b238f62878b3fec19d8f3c86b70d6c81e8335202505160d08144873f0db41db438b9e860cec7ff4141807a05021bcc5a128750d86325864f10f635ca1adc33d069e3fd20f3c64d0c9e066476881e71e9d0d66343833d2e610c4e37386e91f1a3c747b6430592b21a24ab696fc85ab3cbc80e4299a00a16847ff42919e360cf4774428fa14e0cf480241838306192c327812684cf090c64185fb18f9091660385fb1801090e2fe86111cb108de00e8dd8842316fc6a3420b8b7e001a0f3d0a706a63e320ccc1991ec23c7c19e8f2c83334ee4809833b1f35060e0f386510c9a060c25781990422082c8249089099a1b7483e42119fba081c325864f03ea124c75e848f20fa0434a3a80ed1f060a0c31b419983323c0436e84d520f9079e328864d030612bc10884c1098e079c247905e84231b7426084c90976192c327904f1e0a3f8c24994751d823e1c1418d728307081c32781f50c9a19c433a818311e208dc12184bb099213048278f0509261214086906b2cc208442aa90908487060c34d8fdd03061a6c11b907d099a4124103864b03ea1944249810d1d7a1fe4ae680ed0caa170c58e42378dba060a116c00f2c950846325864f0c9a174c2d08e8d0c1a3a220c1c18303ce123c10590890982417a105c4d9098e41220f3c1e709a6131c83e41e7a11212ec84c419983323c5426490888333137c2638f008307193432894730306066426984df091e3c120ccc1831e2a135424790988307060c82f84df1ded060e26c84db1e2905e606b852521d505b600894ae82ab01046684147aa7a5cec137413982722f4c2e58daa827317142e38bd6826733ec6fe8cfd0b8e2ed2098c42d0fae1bd2067c389123252c203ac075019e30442df8c0a819f17047ab40759cd6503c6074071822a159c29d40238d1200fc2b28ca4803b32e46ea86011bc9003600e895100e2007400681d5004608ec00a807513f229940678a470826105c0a389b3017202a48ad40cf819e1f2c00340cf886a27e40a780c703aa0f9c11e823b23de221440e80cf1366106405482a303325ed42878a5702f207b4a2689dd14b217dc3e88660819f27e40a780c703aa0f9c1f58a591496145cabb4075829e0bfc4fc4071803a5f243ab85e9046e08ec8d989f8804f02a4a7c401d8272003436680cf03aa08f4013801d046e008c11682390476005429186e3010e19ec0b6813300ea252c4bb89ef01d201c41d3815524a248fc05c87090776105c4f9407580ea075411e8027046e19d400a827f04f204c4928923d07760cfc8df814d082e1b1209cc0cf047a08e43d287d703065d3409c41838416053a098c14f047a08dc11c813103060b7490e92b5067a4ac20cac4df2649061628b860d0ded060e11e823704764b4c916833d25b505ee0c088ac82db08f411b815da5ee4cfc19e924882ab08f411b813ba27a45b419e917c82730ecc1c5813080eb08f411b8239027101c603a807109d604ec97e92d117e205340a981c50392155c8be934901d20acc045933f1c224c9c2c39345022e3f443758893266e13dc997413b80ea0cf41a98687257e4a7c8f2814d02a607142ab916d01d20acc97b93c71c2220ac97987dd08f2120c97a4133847a08dc09d4131847a08dc986923f067a4bba067c00d0d9a148c0ea8679294a5fc438d400d801a033c098813302d904ee86f947b220d04e694f9219067a4aba099c50f0266521c54b41338046143c013801d002a144ca438774826304c4067800d0a1e008c33a801509665f240b694bf2ba217a423791a3027104c6067800d02da033c0a7830502ba04c40068027002a365409d815502f62acc1cf8995029a04cc896417b8faa143c013801d00460054289874f1d2a196c56285f70c420f140c08aba82ab2ad42898ac88277053c1828027002a155c09d81550cf208f411b91bf23ca0cf438e8bf082bb033c0ae800c82db05b45598515157905b6289851715a504c60678131001905764e18513137d04e62f485488263293c2898a4a819f25440a7895d001a08f400e8237004619d411c894b019e25540cc84b7129a19ec1209247243213b412b924512a62fd424040cf8262033c4a941319296053c11e801d046e08e400a825706264a7c90d808713cd033e11e823917ea258c4a285c312d9)) (q (ReplayFast.packedGroup 6 0x1c40aa447980e25f1a239c0711c1911660388e24889301c434b43f580e21db21f7c0711bb50f160388978876301c446843a380e25f021c5c07113390d9e03896be86c701c462c436180e21bd21adc0712f6d0d5e03893be869701c4906434580e237121a1c0710df50cce0388934824701c4091433180e2371a177c07105dd0cb60389414862701c449e42d580e2501a14cc071288d0a4603893f684cf01c49fa425f80e21f02104c071041109263e19746843301c437a9694840f01c40d993f683fb326c13341f58e6652a20f3c6e706cd008e3738022834b0c2428e4183806209e476e414d8d0a1162082c7f712f902c633884b680e301c4325864f10dd01c61278219020a01c4058814d1efe192c3278182829b02c40388219020a192c327814d030712140fa414d820a3d0c1a99078816301c4148818301620724167814d07ea3dfa0a6c14d00e20a440c180b103920b3c0f380710522060c05896a30b1a0724167810503fa06941fa8fff20f2410ca159007105e59ec77d80111f4a225413c8835065a092483a8d571f7901c61b0807083eb166424d407184320414148818301623e6c1898f8d0b4215740388f7b03ea22743f2853b022a3c7c101c58d2d4507d610c8f8d034a3db414881fd0f76081c1bc8f6506da20bc136801b2e9e0bd2038c14d1d5608647c685a1034a3db40828f9b06260a440fe8183016259ec44587dd11860de40388f651e3e20bc0e482ce83cf0fd475c419980620cccaf6414d840607d408281fd029a06640f38f611e3e1574246827f1e863c8c02d868d09263cf401f96a72bd9053610c8105052206940c180b10392010cb51814d200e155c2c6811120263db48028ffb0dce1a1c8e6420384320a440d281830162080c0e48043200e123414c420383ea04140f385a1091a3d0a0fac219020a04b4249859906610416148818301621e0c6d38701034a080c14883e704be0d5c433892b05aa060c0588783040e192c0fa864d1eda11cca3494751d623f34082817101ce2c8458d8b1d0e7a1f143b14333a8fa01f2196c2cd09ba3d7212fc2d500760a440c180b10f0618e42a681a52ea2369c1b1871b0aae40141e290d30dca1a2412f848d05320ec212fc291030602c41b186390f06369c1e2868904be069477482d51d6205c47728fcc84bf097c14842d58522060c05887830c72069424e4291852207f2147d597077509fe030882e80fb00c402b827900f908660c180b10a6a153476b81e683fb080c0fe90250432405c1a78351051d086610181fd204a06947f881830162093c7b883531e6604740e48219203616342744219840609fc81187a903ea517c10c8fb3030602c40fe9025049e3dc41a98f330392193432781a51fe23b44810856505aa3bb442383bd08310b56101824f1ee206947f881fd204a0d4ca158f3284ff080c0c180b103fa40941278f7106a63ccc0e4827e8433080c0fe9025049e3dc41a98f33034a3fc41e68183016207243d481f528be10620fec203034a3fc40c180b10f62192c32781fd0432369c24d877f0f06049c2c590230686406c19684c305aa0f8a196cf9d1e4d086610181a51fe2060c058864b0c9e04747f582190b1e3eac8118f711dda0b345e241a58406069419b8335065a0a3e1478f32865b0f9c14841a58406069480b82918f5207d47a841a585220692188d61728fa25f2148c24f067604b41888183016206642a697511f1a155c2c58f7b04be3b6c148848d1efe12548708f870fca1344448882285233b6c103864b0c9e07d475581711ed604140738277963a2c642df8b1e84bf060c05887830c9619340e5863a834b0c440c180b104ee069412781991e3e1534ba88f4f0aae162c79e825f1d4e0a4476a8f2903963d9c1418f5b0582384212fc03f0d120c44246825f07150a460c180b12ea2162c79e85571d4e3ca415f82831c210a3ea448f70834b060c0588639034a0a3c0e48ed729123e342ae82911db65a8c2c68f7b0d0a00e416783f504be3dfa167c00f17cd0a460c180b11dae52247c6855d030602c40e4827f1f2a3b5c7c6864d0ca25a8ca16858d00363dec1fa8f7f21c21f9444895a928e63e0a147d4891f3506960c180b1039218e476b8311067a0a3cb5185570b1a4194344803f034a0a44a16801b07ea41e412fcfcb21c106960c180b10c72163483286890aae0724325864d0c761d5c3c290b3059a137449f888f1206097c0d28fc884ff060c058864b0c9a400213bcf3704ee0d6ca448f7484ef3cdc0c180b10c96193c2c7849a8433013c2c795b88407093c0c180b1059e153410c83890406193c3db8651066609dc1f7827f06820cb431c9033070a1684a06902c84ff060c05882cf0a9a0ccc10c827707de0d1c327865108f650347a785a11e8509de13f82771f1a3aac2d0848d1efd0cce10c839d07460e243d4864f03ea517c5fb42cf86960b3c1998043071208641d1839d074a0d1480343ef9f1a16847f74345830602c43d481f5039211245fc433384320ccc755827f1fde060c058834b1dae3e341d283a30c9e590a199c349050a3b3a10cc2190696060c05883ef1f360d147ba81c908f23fbc76b8f8d059e193c2d0873306663aac0ba8c1e87df08641a582cf030602c423c834906823eb481e81c90662155c2c690650d1200fc23488950fee59d476783338086) (q (ReplayFast.packedGroup 6 0x254344831d2246015c076968f097236f49c0406788660ba4a9c91232bde0c3c24793730d1212249bc8059017e019c1889200861f0ba4a9c95ef224610cc9c2830f065b1d049b9430f81da0c3c04a84b9099a02fc9c0938900ce1a9ca2a9401279212d4a63832d0c5255041f0430f8d120254b2c9621061e019c6bf4501ae7204321a3c56718be09fc1a39358865b16949004067812a0cb40de806706650c3e05c8a5d00264804730834706764d64842934e85bb057c0ea82dd0d3a1b3c1878c130db614049fe81f90ebd140636e86db18261b3c34e843303aa152433e833105ce063405f447f8a6209ea1f5c57d06a6317a187c15f0d9e0b7434e81d5061e0f8ebde93fd03f21d8a187c15f0d9e0b7434e82bf057a10cc0ea86db0cfa0d6c1a18361232e4f148c986c50eae236c16a878b0e5a53548618031050614042b28569231653c489842fd8ee60d6a16ec2a9057a1c640af805d2cd24b8416d86cf2a6a538c36e945903e2177413d959725ba1a2425c964d112a216cb409103050603b418783d72c420eb41dd92d684f7013405e427383aa0f8a0afc3eb04f611fc13994930a62042417382dd02be0aac16290ef24724a4404f903b012a0a7c9448c270ce216e435884ed25021cdc914827d0bad057e13994930a6204dc16e86e30faa5cbc3e78caf08fe0b9c084972b01ca0fac13d90e524e649b415786b5245e027c04a829f184e16e43588729090a1cdc933921f0b96015c0af42dd84e611fc2988c910212524c1f5827b03aa56ec2ee87490e9e309c35882dd0556437490b923504fa13b491984850eda12e466d82fd19690b76139949303aa09ec23f8531021232443a4874f184e1ac4add85dd07d64394917921f04fa0b7465a926b0972499c24287288e9f1a6c33e8ae307711d26139853108fe0424add85dd292609bcb6980630f21175e877922900ae07549488c9105ce16e42eb927b009a1214940806d1fee00ac450811d0fee25f48e8427387d62cac13987492cf909ce09b8b2b07d609cc3a4872684e7565c0f6869d04e61d3c63345d781da175a3a0c04d2d0d175e01984b900f65a3c3fb8685112a4a6423285570e3911fe3a094930e8211fc2eb474187d62cac3a0967d0e4e05b4adb479585560b1491c4791ab760fac5cf96690d621ca4155923309da48d2394d26b09da49a2393c72905560b0c89d45d7891a0fac2eb94d30d621c9c15582c32276452c8a3809f09da4522393c3eb24da450c93482ad09da48bc04f926a8d631ac4393476da4ce0aac91843eb87d61db4a4987488edb0afc16082bd0e324654adb869d013a0a843a7c1d50fae1b5c3af4749ab3202fa3a0c0412b3252ea385c22702150fae1f585d78a622caa1f5c7410e920b0415e8b2b01ca04dcb9583eb013e56ec9c08c2722464e14af786e30e4e1f54276972f26f2144424293730d12172cb1043eb81ca0b0415482bd25ce177488180310506051c94e805700f61fbc3ee83eb25ba1214a6992df2cd23fdc97043eb850600c402b807b0fee225434485d707d659342ab870b099a4ba47d092e48e9311fc59547418e8204245954741857a0afc38c82c1232a09cc8ac82750e822caa39bc36d2c7909ce0ea95b70d3a006404e82a10cfa09cc3a683e0863b0104b43426b80820184135427b84f61cdc18e4741857e0b0404f848d0a62309c39387412b764e049bc84ed27091d068c7918d09da4642393ccb719b909ae04a826b053d0f8e48e83e288ff5cac07f94dd12662f3213dc74f08fe0aac15e87490e4e5cac13d82bd05561d243a7872721ba0a1c3a0427baac6485c5e6827b07361db23bac36301791db624695632466485c2e189808e931d2434e82a12b6e027409b81d50ec71b143e7833111e11d7e198867c8e930b1439382bd0ebe0c763a4874e84d70754015826b03220c742dc475f84f60a1c914956321dd1d3e2238b2a8e931d04393c727057a0aac16282c3245a498cadd91408e8311fcb95972917991cde393828104f60a1c90f956321c91c9e92e82a905820afc96b93592b76460237bc7590ebe4c6a168c6f705a11c9646c87868e3f49449e9934a8e2357ac9da933c8e1f453c94a924c8e0b49248bb82c926291bf60f9820502151bee3d287b50dc51bde1a98bf08deb4b1c99646e9a49a4b3415a9346804b51a4adb80248d8f578436346c98d0e00ec76546c7abc64c2a358c30705f6362a356c94f0dc50ae6b6382b88d2f498405088b724920acc965432786860c9a1edc3db054917f61c882570bf91a2e3a585f28cf72cb4b884679a50a4a2c911927d0b420454373964906f119461a6834f23e505be0b782872c41193e32e865b03de5802326c34b2ba5192e8b9931f097e4c7231cd3a92bb64cd425c93248c17058409546098c5223221e5c3cb133247122fec28b1086530a2f8c5bf0b96306a2f6c3cd0511176e34496fc8bab1b7c494431980ce018c104412982521bf435d427fa4e60c6419d827f269d0c6601e84691116043ca6a835d06da0c649a745a78d1243122d2d38b1cc215f462f454d8b1e3eaa2a4d4d50db6247429dc67d0e5a097a27ac0e1173d0dce216837506e60fbc274c09d04110736111818d08220732259c3532e79127625984b10d4617c223dc47b02ea05c48e1447ba1c605cc866407180e2263a098c071026101a6038806882ab) (ReplayFast.packedGroup 6 0x44bc0b990b487eb012cb4343e3824653321bdc77d04bd0d1e89790c08673072c9fd432d8ae615d42b793a0863b1064211877b064e5ed218dc72d0cf909de5c7827686235e046c042c78d46097a162c29d0cf90af689b912b058e4742157cc6705e50aae34e867c84ff1e14211418981d603b40c4423587a602747f941c383e6081408641b98132038a0d2c6c50e8619f2030c24f00c105be22483f50d89057e0ea87cf11b21e22087c25519820d0c1bd80bd889219f203dc27112c2235c104401b803625ba033c681099e1464491406180c2057c3679459017a541413d815f017a4ff40f895972a0a019c0b7807b0a5a12240d28fd529620ee492e82c524c501ee030815f0d9e516405e816f1b7a043c03382db03720b148729267243e49b403d926a837349ec8779229252201ec944416f82be02f48ab869d04fd02f6087806102be02f402686cf28b211fc18740bd80c2057c367945902de14c42968489017a02fc007959904e23f540d2c1a506160c246708ce30b7e337a0d2c3d70c6e0c1c5aa416f8556057c18882e900c21b3ca2c810f00ce10ccbb2816f046a4394939926724da03b401984cf2922223445f851d0a3e13ac0d28729281a37d40b4865524e2070c0dc8208846b05bc0af86cf05561b8c3e7872b00c251640878067058a43bc94880ed061e003c05b82bd060e0a1c5b7926307f220bc9e18b6282df057c36782ab0dc61f543e7872b2eca0184a2c810f00ce0c3c05f804901ca0abc11a90e524e6499c9368681099e05bc1dd925c846b018405f82e72ba6019c0af82c5046a43bc9488307050e498c41783e11bae31ac638851118de103c70f41a58d4e12dc0d285eb0d4e50040d2975d07c10c4603387950ec90aae030815f0d9e516408780670866075436e86db061e003c13882c3017e0c4407082e92cd217743b682ab05ba503433e872f08910aae033831b055648d486e9233097203b4b1d431ba1ca49ac39480ed09722dc2188c6cf03aa538c00b8c13031a0cc2161c1d501aa0b0c00b430f817a5a2c06042c38d9e54d41738331182501ee13e84b901da00cc02b807a820b15cc0b8961709e622540048104855f019c8e882c5238901fe0b8888928fa01fa087c06100ce057c020810f058a0abc8ab95052d0d0abe3679459008225bc21981d505860354a9a810101fe2ffc091848d2b86069413292910dc64a0494487a509da335c03a42658d9e5164020896f0866075423988d729a9043e030815f021e1b3ca2c9682821f0184020806702be0754936810f24e60abc91780950d9e1b8c4b7848d0f4a1f5400d95c319ae0994a82808684cb123404a80410d9e25bc21981d505d25354a9c88d701fe2d8403a8f2b0e51069604a86a72802262c25b410f80ce49b4030815f08660b6c0ea8493091a499cae192692cd249ac39484b9034a487c367810f1bfe54d42a48c12834b3fdc450889b0fda23040d2826485871b3c087d4592d010186087853100c1043e033967d00c2057c06a81090e1636b43938493091a570c18782c3228a043c8a3430fab861a7421981d524da1b3ca8294d50a923f54a00872900e908d66178403080a30da087d14b0d824524bb884ed19ce0c1c70a406180ce08d4161967d0e4e1a740af843303aa01848a28485228e1b3c36d867d06b60d841a19153229a44fc2d0855d022e0ce48708861119a0d7443197c506360ef47f9406180ce08d4161967d0e4e1a740af843303aa018485b80330d9e1b6c33e86e506b60d841a19153229a44fc3428565022e0ce4b0a888b1122043c485831b07f21c5203dc07b2d1e1fbc3328ea280c3019cb3e87270d3a057c21981d50d9e09fc2a48061173a0a92175d7d90a390af659f8405166108d6033967d0e4e1a740af823504ff075436783e2846b019cb3e86dd00ce09fc87282bd00ce49b40af95c300ce49a402c8453228600b4073967d0e4e1a740ea867d02be0bac21986db06860d84929926f0d8208d408b926b0e52023425f851d11821f8215ec0672cfa1c9c34e81d50cfa057c17582bc85bb1b6c1b084a8857b10cc6fa872d0db60d8412f84a90e9a375a13fc495091a5354033967d0e4e1a740ea867d02be0bac033914324da03ac0af95c324d21c9c7ea86c10e522cd41838b7d16ce1684098926e80cf057c0ea82bd05520b0415f82dd232a4b9c03380d504fe4aec17b8275123e035417b87af012a55c495d80e5061e4dcc026848f09260b9c086912307c208843799007271639848aa430f812a4aec6ee80e505b61a2401f830f2246015cb47807b0fde36f441b938104ca12e49bc848927090c3e080848d270a4de4132883b113e3fdc188427f82be019c06a82c1057a0aa416e92e7057e465404a827f26e6013424784930a0109fe072827f224657bc187868909124de402c96710ae215cc2ad938b240226349c3430f84fe57bc89180d505ce043411093850d120bac06a8095061e375c41e850b053a01ac060945500921d4c90083e11b6e20bc9ac43118d824e02187c0e5012a030436080492702480425c96ca84ff1a2417580d5012a10cc020806101fe25bc199812324024e1c1a38567050209fc9ac406785820af415482dd25ce0afc8ca815f05b6019c95d8275061e123c9b9831d224600fc244937904ca5c2c41d87f5294e01f42de95ec861f4e1419692bb04ea)))) (q (q (ReplayFast.packedGroup 6 0x114157801b29e90abe1838061008a00340eb814f055e0af40aa86dd092e53c4bdd82fa855f1a7433e84330dae1b6c36e82af00d60ba416e85b907aa375a157c433055e4ff428083d682ab053c05e81d700c20afc24983072942055418483b90d4e34b215fc307057e0c260a794e303e20af402294dd05f7172c2ee42bf83ae1b6c0a784330dae0114006869d0cfa01841c082bf0036021c00894c50b7207640f894dd09350afe1278045001a075c34e867d060e053c21980bd0dae1b6c36e849702aa0bdc1dc8ae306ea0b7414c8dd682ab11ec15f8473068d053e0228b2a817b075c36b86dd008a003403085490be2053ca2c850904f602f4b408496817b10b436b86db02aa07c4b2b852b22ae37d416e83750179055636b801705ba4ff20a7c549085a011403081551e7e053a0aac041295e05520a7c54903ae01140a782fb04f602fc00c93d704de1b14338832885f7053c2a4842d03ae1b5c36d86dd008a125cb69832902620d6c1c092110dfe0c2417d8b56865315240eb86dd008a0184b4b97bb017e59842088329076e2fd420c45f18d36313c05f414f808a053c2a4c061008a075c18386dd2d2e5eec2ee85cb057914ae21982350d3a198c034867d0b720f5e0ec947885ef07fc35e82f686e712347ea94d4857b01145b683d683af0af41b9872b2ab610640eb82a9add60eda152d7c50549075e154824f057a0dcc39584952192556c20c91692bc2595c0ba828703de075c0998733091e1224b8d94db109e2eac2d88581236d10660228718857b093c15482bd07761b1a15ec24f06e601143678307055252c40ba817304d24324a7a82bc86e7093c030804516560aa41b986c708821f5c09b86e30616537424483b71faa35cc1848b8e86170114185830905f62c3a1b9c2a9008a2cac3eb81370dc61254864828702ea0c2e0228ba305fe2c2a160d4c927f90aa60308045026e0c2ca2c905b05820aa422186e32ab6123c24480bf2d2e4f5c1db83651faa167424d430b80c20aa41608443088204dc0228b5b0dc6123ca6e8489017e5a5c0e293d7076e0d947ea859d18a10b061dd82a9826e51d40228061055210cca2c905b02aa0b040a7830682ab24340aa4307860e0c2c1848ba8860f0114589830716150aa60228b2b029f1f5cb4f407b8d5219f2022c07b00c2011421980d505e25414367814f0dba37fca4d8109021615243588221083d053e02286cf01aa01ec030853129361b8c08587cf0442108a022c07b06e61b740228061029e0884494876d0d2e0424246852b09260aa408580d12aba106448c83b71faa01d46b984ed10f63494093805f2291053e03d83730dba042424689290dfa0184042955d0832089c38587290be21d7c17d814f17aa36d44a38daf0b920e146d4475f93d615144a347298ede175436182d50e5e1f9c18d45f186e61b7403d81092aba106438580d1010a1234a6989290d8a34942f48699128e323c6bc854505f604e41c280750be2049a2a2cd7302660e162a285b086e714c409b807b021224a449086e328d2558c3d283bb070a033caf043118d8a0a9c3388699202903e6141827d244d01ee03083110866035417895052a6a025407c86bd06e608840db80b7069601ea1b9c31101f21b3c03095352a0a0354ae9827106e60eea345d3eb0c7519de0418844862319dc36d86dd01f2018418881cb036e37341dd83b7085a4f5c04086c50bd259a4224868b0e5e35cc17d812700ea17c45ea8daf1b6917c6afa85f11b650c4633b86d70db61b74add80f900c20c4421683b709e6554c1f284210ede1dca1f2c50105320dc41f246778a620c4409b892086230eec07cc91901f20354219867700c20c4411080b5036e02dc3949504862303e4a9a80610622198c07c8dff01aa1b3c36d95d30b710c4607c80610a620c42394c31900f50c46394943281f301845e6831100920714a1580c12ba60254137972b01f21b6ca8b893281f304dc33b94750ebe03e4a58431180c20c440e595270833388cb9743118cee018415383110dba1b5cadd84f3063b1064217831c89e75aac1734311979a13cca3a831102e61d7a279cbcd28ea02540608041058111fe196921287030d6c1b08598858311ec160847f23f503e61bf838111ae1eb418d80970d51022607c808902450a66217825f053213ca3b9c6c306360b523b6d5b7046a589406882088ecb02d42f489648ec712e48d54755816a25923a0c6a50e811d4e3a996d4855b11243aa42a9855a0aa415f91608ebf1d7c96c82a924c51d7e16096e082ab0104b5781548e9f0d8c060474d86b61c6a3a4c2090e870ddc12f4459836e0d8cb2e84588e830f54150473786c2533231ec63d08350c762118419063a1b0c18d83448e531f3c211437b8ee20dea393c10301fa082238ccd73061209da358d4d50d4f1b3c16d814f086618de36187cf0ede14ea2eece29060e0c245b5429b85e60bd4031827080e30b6c0a78433079a0a6c1e988d700e1006e00c801a86e711041b945d7816e01ea2eac7d32d3116e616d814f0866097c17b831b04e116965d296c1199d0df636782db029e10cc06a82212a0a082418c827111ae0df405b85d504bd113e064844e855b451c15692328a3303ac07690b7055242ea280c69909e71d3433e401b801e006a25bc1d90cf912d66eb940c88ff05d40b990d688e7) (ReplayFast.packedGroup 6 0x1c6298806d092e14c411a80952da2248412a8cc1047251d402080ff01f6558ca6a801b2eca1b8c1fb80710bae1f3c20f406d846a51d42988089009a124c24294d300da0bac157846f011e588c04b94570962088433a86090219023e026846f0aae023c25e84d3250e58b4a78857f0cf24722047c04d08de1abc359841924fe489491b928308a6023c263928f2c5a53c42bf929323964a3401781e6874316d409342ebaa0a51d402280e5013e491c9249219248a12f4175406d811208d402694750a620ad4157806d008a0ae470384d3097a4b3496481cb2a5501b611a8089009a0abcaae848509265414a3a8531008a08ec04a809f0df6324466b806d00560e841fc84bd06e64a9a1fcc045018615121d0d10f097a44421b9c2791ae50abe0448493090a14c464886fb0b6a55740934233917a0dca044c23528ea02241d084730a0208d4a3a83f90742022407280451c0e0abc90c868100ae5cb4a0e8233211651aa119c04524320abc02b972d24561a4c3408923111e240c35b888d117e147ca0e888b112e00cc22882331c0e491c04796310fb617ec088924d28d6072ca1645018742022411a9475055e133c1d083570a010dce46b873086af08d404b94750a621bec1b98041091a5574a69835712421b2ca2b435786ae2b447ea87e711ad140611a947507f20e8404493f1008a48ac1b9848d0a010fe61d08089046a51d41fc8473899e0aba1fcc3a1046a51d415783a1011208d4a3a80e508e60ad41d0804507f2123488043f9808a08d41d082b525360224b26947501ca223445f851f0ca6222c3ee80450dea4f2ca1d43a18112541411a9475013e0e846fd83a1011208ec11a9627012a54147cf976d013e0644a3a80450a92490c11a95052eda14c449094750d02248c44a87f70066011490c88752a51019e921924500ce491a175cff709da0baa1d0c089047608d4b1380952a0a3e7cbb6809f0322039416583a109a6133c25e9391224e4af49b781cb2d860f34060935300920cec90243a1811208d41fc955d0596541404f8c270a625db4490903b2c4e0a3402280e50df60c4c2ee96c304f20e822eec68301ca4a949518923111a22fc28f86552dbe4aaa1fcc531046a0224a82976d124208ecb1380951f3e027c0c8903b28ea0114072910d07f21becb268313111a22fc28f86552dbe444a0c8cc270a62248411a8045008203fc07d848d01061bec00f8cd70056064410488d7077252c4982930307a713b403a4089846a51d429882b9046a51d42988045249214c411a94752a0a3e7c04f903b0d1e02240228639008a039488885dd04f2015c62e931e8743336c67783a107a5177602292a88113025411d80a1008a010407f80fb091a020c924931f25524ca41fb8639005608bcb26868308a21a341e68089111619bc97b86eb2671140602292190dea1404923454f844e54f22a4d475008a437a295c4b90a331a54280c08f09da21247fb447b99222b441ab4473856a011494d82af00ae09e4b964419a20a0ad487442af808a0aba1fcc04521be4454165910a87ef0114924931505964cf21ebc05900ae4ada18dc4310cfa0c6c1a196a880cf13b403343d399b633b46738ef3196908d6298810928d246cc11d82bd0dfa24a41e98083010a0f5c3d287d70f9e2b44ab180d504690f5ea1986e32ac61ed43658d11070d0f4e298810928d246cc388892929aa541404f848d09264624067955d0d8e049c1dc85b50f6a24821d8d2ff247e0b2c98542a1854210c43a083d30e910a8621882a107621a943a143d5974a2ea41d08bb4879309bc568439bae1e04821c1c5d706570cac16b42af855e4c921b9c0452dfd0d9e435859886af52c41dc80ca868f153c70183f91c3d0cae201840f07ee3822194c7cf0f110c2e8f4835326350c26022931524824a8c885930f00ae1a24b38968f0aae133425c931726263e84b0e80970d36584ca14426b85ce095466082212d160d5a132c26504d50c1e0228faf05623da217fc045247e0ac496042fb808a492415892ca8593011438242b7808a0bec17f82c9056e48aa17fc0450655075eb1281d685f70114adf42dd808a4bfc8b782c9247d0afe36188d90a750af6022893b248245c4166931885771dbc34c86c4855f0114ae442a58d2a0f22065c045019508d61e284228327301c5f7819317d5075e0228faf2b823b820b9c64b09a212e48ba4155808a4b0498582bb22dd053e5f98e1d0b86385a06ec03d237d02f6b86911280c305cc0ba90d0808b01840aa814f03ae1b74022948708320dcc8ab830b16b60a942e582ff2f31018611a8155017a075c36e824f0d2e1464030814f0882055421681d70dae1b6c022800d29ba1064152805d29c6455c17b80dd135a11242da82dd0cf90a96022830b16b6172c152423582aa053c0eb86db28be07c4a71823506150a9665d8b58846b05540eb86db029e517c0f894e3008a2d6ca5c80bd0dba093c34b851922ba2e3c1d7839b09462cba0aac1d7029e018421682a5055e08d42208367013205547f942a583ae1a740a7842d0dae1b6c022800d2cae07bc33e8343054a0c6c1c142a5829e0abc03081d70d3a055415242af83ae01840a7958102ab104c696414f83ae1b5c36d8045001a01840a783bb02aa538c8ab81f903fe037413886a7021e0e0c3d6905082ab05540a781d70dae)) (q (ReplayFast.packedGroup 6 0xdc417f80810a89099602282650562490c92292470a564862132d2c509724b22095c0550db61b740f381c3032e01b4a4982e7058656ec139805b06561b14224869b19220d2c05b81d5016a00ac11085a3068e41140478045090a120422e8dbf0b52071c192812a80b701540cb806d03ce1b7436d82c32b76324402280e52482442c9619315046a534c98896692626016c25c84bb028e4c3c98b92a3277a15fc13c955d0b6235ca11ac0452216490424296d3061209e49514233a9620ee417f41e783a254d4ab1819700aa124c07d80ff00821b5c36d86dd00da524c0228083091a05e4b3481d7060e075482286c50d321124ae3832b0eca0f1439841d7a5864c3c98a92a3262214ac98941d1832e03fc03680552b760994a82419783a21f3c02a81d700da524c0ea86d7057e065a0e8c05500da34b415b4197877252c416e4125832e17ba083c1d5020e074203fc0b5016e10c446b802b041204941c3405f80be01fc8a24191a5564cec9669333264614ac995416389aa12ec266919a82b3095ca4741438fae5dfa097ccc7198633246678cb102b23332085c3a30cf9034e01e912a810300a4040839d074a2fe2040c081000d033e0b18384818318ec270863481030ebc1d58bda80ff017cbb840758d9e558a038d25105664b42036c05500e201fc03680812cd21b6cb4d8227085a1b5c36e804501820434a3180d304de042c05b81cb038a0aec2f4874d076e549c16a894706ba1cbc1b88111019e1204093812f1ae601d443d946b0a22532c91e91bf067e2f92085c05500e21b74036807f0182518cadd82e70db65a6c36b85e908420f9418840c1844e10b402a804101f6030405a81b705761b142f4820905aa19c411940c180aa1b6c113969b085a010402a82bb0e9e0b541bb83b680db01fc03880550dba042c05a80b7044206dc0e582bb0d8a17a4696837d0d36051c33b802b018218f4036412fa22612ec88740cfa4924444061933f05264bda05ed221221901b602a86dd008a039406783b9017a442491f930726124a8424292ed00d90306038810b016a01fc02a86c5036e0aec1be869b1a5a072c02280c08217108c03fc07100aa1b5c36d807f085a089c20b955301130afc2ea407f80aa1b0c03880892ac2515c03f8909038a54d436e84f30f0a1e0402280e50776030464881c30c9a09bc08593bd090a165c05e828906fd042e22e8c33221248fc950806d80da4c02060c3bb0dba124c246956308ba30cc960930725424c14981852b260102f602a86dd008a0ee406792c126124c1c9509305260612ec28c408980e201fc02a86d70dba13ccaa982a7063901fe02a8c132b76105435395052ba609c2038c0550db61b74038969b0e16034415d80550dba1b6c36b8109091a534c24986fd008a097c1db955d0e5e35cc43d8d250c82049a038c07100aa01fc04482bb00aa1b74110810b01a21a5c36d86d702121234a6984930dfa011412f812f2aba1cbc6928173024d0226038842280ff34b402a407180aa1b7437e81090dae1b6c3c2876f2a4e097c24694d300e2089c3944071aa4e015436e86fd0dae1b6c038812f0e5e1f9c15f4071aa4e015436186dd0212124c022823b0d8225cc6bd406b9a3a3932033cfd5024d015611a9475008a019c9278055091a121403382350a62011403596d31bea54d439594332d165d9488a82e70f9e022402293250d1214c499e80e5184e18e4254964d112a223440888bf0a3e19549a3971723e215cc03f81710482050ca0e406baa0a02f404f823500aa1234a3a806b0a621b3449086fb08f501ae0388055090a01aa05ec055090a01c4613806a80e30394022806700aa12142469325222a4ab4036c68904f25b3a02dc4ed0a3a535cb284055a9a6019c11a94750a62011499e86fb249e4cb402a805b00d70114033823528ea14c437d8fe7267a4c9431c84cd012e1b04a2b8c5b268e381c18989212dbd01560228067265a08d4a3a924f0a621bec99e94d300aa016e2498c912aba16d402d92ad011e588c1e9933480b70dcc88a4055808a019c11a9475249e14c499e80e5264a593444688bf0a3a13b499a805b00aa1b04a9a4055808a019c11a9475249e1a2429880e52ac609bc2a7809f222a01540f3968e80b701140338531267a039411a9475249e593444688bf0a3a13b499a88950fee00fca8292ad013e016cba1835680cf01b403396d30a6250cc3e7848d05ce5d94b45953528c637d4242804500d60bac31c80711bad01ae03680672da614c4a1987cf091a0b9cbb2968b2a6a518c6fa806b01135004038d4db063e5e0a035c06d00ce5b4c29894330f9e123464886fb2d1608d4367945917fe01ac2428c27090201141878e5500920d942ce9719087602f45fe406780da08d429882af00ce124c11a804d00da02540604067a9a61b04298806d046a0254b6886e30f9e01c4a3a80452492248412a8cc10472039403390df01fe03ecab1801b03220e0c04442eb846a14c402280950d8218e40a3804d09260c3a038c06d046a14c403882afaa6a051a0f3c2850776032a038c06d00e208d404a8493046a0134060c531011e0302038d4d30d8214c403682cb00e2022424b408fad16051a044c531046a0254b68892129a609546608239008a03fc07d956329aa006c0c886fb003e3f542eb94a30626107c98883d32625) (q (ReplayFast.packedGroup 6 0x22e0b9864b266213148bb40758b9a01d49819307260a4a8428c92c080eb0c347134043a47e45bc9809303260e4b04982808b0549006e00d87cf0dc601d4a348493091a007c0b696810f9e50cc3718c53003e003447786fb2eca010c0e191b306520b9c37983b7087a565a0e1c7cf0dc604dc149943318a646cc1739487088217547ea81c2808750cc37d8043013e46cc1739487060d0abe071820883ff490c99282cd22e5021e02291bf23e20b34896401b803e006c020964b010d006ea348493091a1bec00d82bd055e07fc17394870602565a173c01f165604ac14983bb247e45bc985930106124b02157d46900360af4249848d0df607fc04f91a30086352c5e085c31a8e3f542da829d877207bcacb41ffa8d2006c15e848d0df65d9422596b929aa4ff40ff82e6803751a4249848d0df6007c00d91b3053a0abc3eb94872d760c1a184c6892c9a504ca0b4307a8be0c060f782e78b6a5ada157d1b316560eec20d842302560a4c960923f22de4c2c98083bd033a00fc3fd429da8d2006c8d98493091a1becbb2844b0e56455c1dd812b29aa3a1c033401b8926123400f801b013e010c1dd87d702da314c3714043a3461bec00f82e70fae521ca2f81ef0741006e249848d0df65d9400f800d08961b3c39584f50036106c2118087053a010c33e86c1055e16d42d796f10a9618d4abd42ffad6e5bc4b7d42e7a34630cc59582e6858715ac16142f19c9638ec28a8b7285d70cb467842e7a2de4c1c98093032616119c98242e5a48a491c90c92490a3248aa170d1eb24860cec979407b803e003403d42d18b7e33aa161c57108fd0ace2cc859d0c521552157d1a3024d089ea1e8226855b136499d42a78afe18fa0b1c05b274e46c4262939680b7058c02d4293852645eca99917685270a4c98f84dd26790a4e26b84d1264908ce119930684e74c1c135d11f0506497a132c01904dd08d6a0986b884674c2c26793008327064c602422797e60e445f54085810a3302110c3010bf90846983930109a245ba105d575035d07de1fd8dc283cf0b946cf41d98ce21a94398825e83a322f42d9407b91de01ea0d5c0f922264aac13c924c831f0d9c2ce41478c7e17842cc405b80b652dc3b1412b9a3e5a3202ac7cf11e223640ec401f803e01547104121875a3392083c4310f9e0afc37140fb825a0b42068c0b5247e438c13e921c819b1f3c3c640b7a48221a495140b586d61ef4141828121ed02167e782751edd01fe18c826e803f557400f81070a62063c0848c9100fe1b3c0a38107003e14c40c78109192201fc36b94750d9a01540d586cb0f6a10c404183870186089c11e867706c619f4190802b009a515c31c812b1a9101fe3e784310dc60afc11c823d03aa554c1bf84170775007e00f810700fe0214367853102125db464887b52926089c2a78677070e08f4477970f0642023c2104085803e1b3c298807f02123244083814701071ed4568407faaba020c00f86cf2ac601540d587af0f4e1ed408380b529265a6c113808501f65db403f84212e1e04840fb8d9a80ff033403f4085816a007c083808501061b3cab185310d961ed4494870b070e034411e802b064219f205ac01f020e02d40b4853112521b3402a81ab0d96515c36b84930c72049a05ac01f0d9e558c3da810715c60e1c11e88ee803f14c400f408f816a02dc015401f820e10c4047801f0fae524c49082bb03a2097a047c107090a3f54047401f83ce007c0c7810904165a2c63c80492d160bc437d80551922041c04796fb092e39545b496650b39082e0f386fb031e3244084810708620b9c32683c881f303e487f827521d9079e08384310db61b1422481d18e5e023a0e1cd4b042235220c7c0552aba041c24696b8831b5c4c694415987a20e2a0a1c18f02b1041e0a1810700aa2efc69f80550b965d220bcc1670ea9041e298817900aa0744047955d214a5bec0e181072e4606320e1c7cf05e20354a19835f11e1063621a83b903a209b4083820a82f314c4aae817900aa0744b5b96fb214a0634083c1070602088468c418d85e20354a828df52de2005cb6e86fb0b6905e60c6805502f2070a0c6d55d03ce54142988435077201540e896b7214a063418096a11a3108862e58bb6831b541402a818d04174a8469782571a2d079e29894d504d507461d483911775070e02a8bc91ad634bc170825504ae541468b418d80aa4c1c095c18d0b9604aa0cbc35b0e3906366aa85111a9504ae5e085111785041ea61887d10a2041c2e5812b176d041e68c8d3104ae041a0bcd7251ad905660fd8561031a0ab2095cbc302b22eea083cd19291e355207fcd290416349a047c0552aba5ada036cbc11a8e170c6a54055849e015202dd397296e468202ac0ff00aa016c3e7819700da524c0ea85310386041c36b808f057e56ec119410781fe14c40e1805500b61f3c0cb806d03aa0114072924122161b5c047823511e2051c1ad834325460f5c98d82790d0e4f04a1b40ff83a2016c3e7806d2926075402a80ff060e1b5c15f823281ff0744a9a8197020203fc0368055008a1b5c2499563091a05e4b3481d6811f1b6c36e82c280b7015436e81e70386324417386db032e01b4a4981d5058656ec139805b05f60cac11080b5016e023c1a586c5068e00ac34d8449025609949de955d029208cc083857f0c16) (ReplayFast.packedGroup 6 0x33e03e800f297201141498c330197093c363407d80fa003ca5c94750102032a05cc4c1266901f60228271012a003c03e848f009a007c19c8dcd017101f6007852d28ea025400794b9092e007c82d8081260248fc119964d112a22443fb88d326024424007865323ce52cc1ab85a700fa173c97792a10b3e0f3406742d38b5a0f8a161c0a922e109c600f800f058609c436d86dd2ab10b0e00780bf293e093c1614273863a30ca138d49f049e020416e40df8a16037c13740d1a49244441429306816b0b4c06880b52d9902be05780ad1645038636a80e105f1091eac6867c82c70c94619413382c6049a087d11521be0b3485e4105ada6125a07dd6dd0b69033e25a96d280cf019ca064029808a5ec2007c0292c325becb5b835f003e093c06785230dba12242478de101a23f541d7810504e25f142a088b1001e0e52067c01f005203ec5868bc9049e5864b7d96b706be033c5e1851504e50416251826c81f703ec12780292c325bec2ab96b706be007c2e58d29169a01dc8718247020a00a4b0c80fb0b960d7c00f8b4d00ee5becb5b80cf223e354c2898de081f7093c01496192df6155cb5b835f003e001c5e58d6b169e01dc871824701f6041629186dd0912123c06891211faa446c1d78dcb04da1504458911c81f7007c5a780cf223e14546aa4029820a00a404087d7003e003409983a501f6043c437413381021f5c00f800d1ae616941b3810f89461cbc94b92650d9e0a641444029820a02040148045003e001c5da8b1f0482301405687d7003e093ca2f969d22790416014810f008a007c12786dd091e0ec488482dd26164c043638f3f0d0602fc8f38357033a05041208104821f043c014824f02660e3c2e2813305d60f1c28a834710de2f840678bde85d7011400f82eb16210e3e02282eb17c904ce022801f1ae604cc5858bb3019e2eb428a9306821f001c0148399176900a600f800d071e020401487d71ae604cc2d2836727f23f542518169252e4994b9f86d3021e1224395438f849e011400f83a70792172c1a3838e87930e9c127804505d6001a1d3c24f07920f1c00f83a702660f2c2e58b3b019e33d42898cec819f007c00695b30d9a11f428580cf092e036c236802a87972cf468485171a650f26022801f0dba52cc16e8f3f0d8d0f1e0229306874f35cc13b887b2a590e3e85c8b5e86cf0d9c5da838f174d0d9e1d38366878b2ee403b8b428763093c91f43afa52e37d4b6e85b086bf0d7c0148bcb074a2ee21ccc24f068f0114175c241247d0b7602283b08587020416e41bf8da2141209ad20f026a15bc0df417385860baa0b1c17304ed016e02d816307320d1a1d5c5c917610ea61b783cf04110e8e3bc83ca873b23dc284439989b65de21c8c1d5038a5fd21c6c1c1036e0822177c2ef237d0e169fe8b2a8707099c0a9437f8fa21c8207dc3af01f50df669496c117710c2618496b6858f0b1c2574373ac2619c43cc436b8512164a1b3c029071a33521b2c34d06c906561b39173032a4c8a1b3c36709b2136c8bd4367a68e13748bc436586764bc218ec31d08890d7e65696bd17410d5e980857323cd0b1e34f82c68697011c5c24347a33a13249c742ef86a24942090c6bd05dd020604083d502422d44671430b8616490219fc11d2a610cb63458598865747b41a9933e81f70e645ec40b381f602ca18dc31b013d0c96195832d064a45ea196c4d7097a45d2195d1772662132c99e4325897e4cd2188c03f06210c86218853a863f2e1c47b431d863a56948bd431d8986132c8b9431bab861b02069c03901a50c4601b803b22650c3e0228de0861b5adc06796fa8613027c8d94227844e334a183d79b0ae215b49914301a5524ca497b83c726710b9e9209735261d006e24a801a85b3011464242bb808a5ada152c1ed2d8a565a151c84f0e3d0a6e02286e884870d24215421f88060a8a00bc21f002d016e287805a840b1a0c1ff41d78c1e090a0e1d59b12e901d620780748323087c46e416d8d86007c006867c811310b41f740858806277203ac04505b1019e28496d28087010c28a8e9b1c85010e58a85cb16f1009659b8cec8037007c0b69681004a124c246801b28d2010ca43807500ce0eda03ac01f02da006c24694690926009402180751a4a521c04580452d7501d621686d70db6007c0068505173e1a6c0f880890d89010e36b86db003e00341dc8431020e1b1434e869b08920dc41ba82f31656022c03394dd2ab207b421183dd056e4ec40eb4025803e05b4b40801f091a006c36d802528be07c45cf822303de07b42239487085a124c36b946902da01bc0068d25057601d40e186710d3a1b0c00b9563024e34cc9d9863b0216010c04281908217011450b408597320ebc64e40758b9a022c02f8045050232b45948cab195230b43e4844e804b007c246802529ba07c45cf801b2f76124ca34816d001a0a946928c3300ea19c434e80171656010a03ac01f0db61b5ca6e81f303de123400686c5021618b42814025803e124c246801b0dae51a40b6800d054a30cc012806729aa34cc042812700aa1b1434e829b00e9009624686d70db6007c0068d250c2e1a6c5cf84f50e96081401284b72d6d0a9636b86db003e00341528d250d3613d4595831b29620842152c5cd0116011409541c38216049a0b9c5130a2e573460785c31cd5))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc4a7407d8a46017c22094dd0fae10b402d807b001a0edc79f86d9091252247ea81610b260e5409885550e96097c1bb837501c6052caab807d0611038e79f8e51059e078c07185f283c717ac8db812682c33cfc1db800d0b06072431d8e51059e1d2c12f837706ea058416e80e3841236f407141618c76179c074c12700360c7473681e310de35cc19e89e680bf017c02d8161001a01ec1dd872b020a1f5cb4283b706e208643658e0f003603a424b4219853209ca074c7d72a3203a4371405f8776058402d872b020a1f5c00d86e3076e017c24b4161877605841ca807b00b60edc3eb852d2a32397ca5682bd03f71224b5c416180f62dd403d852d00b6522424483b71faa0af4b5b4105aac6041203dc3bb00b61f5c03d8599001a1b8c9ff86cb2eba03fe4778543076e006c24b940d00bd01ee1dd805b02c203fc03d41d984322d042aa40ff8fae1e741f780fe82c316743eb80bf2d2e546203dc05b001a1674296807b0c761f5c5f480ff8552166414487d7085a14b412786d909120e042aa886f01660114186407b8b32167431485410fae10b429680ff049e1b6403d829906ea058443740ff8512108412782bd074603fa0c7d44106e22e1a0a3c4cd264901ee36c852d0b3a16641c08c970c7619f403d854103b102f605e922121ce09d487d407b85d218ec0a3807a82c305841b882bb01650586218825f031e058416b41bf866a47920d5d0d107aa445a0b2c47d037d042e8f483652481022e191832680b71b5c02d405f8f6a2fd41c381651855016e02d800d00be411438d406186420eda02dc05b001a1b5c02fc1fb076d016e00d86db07760edc216805b0e5e07aa02dc6dd07c609541dd8441076e093c36d86c51a5a1a6c1eb915700c2521c02f81c91e7e016c093405fa90e411402f96610566126a02fc24f00be5c6404580b3071e374202fc0452c32042c33d805f050608fa030c421017e1d4c2788a5f00b606ac03043e38776093c36d9519293a1b1405f869d07c506ae0eb81aa871f1674b4b838e84ab1b5c36d86c504aa330434e844906ea24b21d5c75306e2510217cd31f0ae647b2135cc292f21007600e82f881f7190c32386491cd5034606880fb04d505561d58154869b521c1dd432d8092054a11bd249262a0d348f6401d846e00742fc8de883fb4a5cbaa41d783ae07f463f8c9f0c023262174c32d0c7d03ae0758b890a263992075c5110a2e2dea074c2cf1855039e07380eb01d106e617481b8874b120424b42078b1631820ffc04503fd07ee218820683db07ec0f64027808a009a0ebc1d7074905663d1815880531f1c01443ef882620a2176c6a105d908ee11d82aa857f007c00641478e8e051a0ecc6a103b1081e3e782be83db07b410341598f5e05621f2cd6d1aca181462441498296052401540eb81da03ac8634023804649221cec603189103861ce80e085f70bec98a43e3856e5ada176c2ed197d0f7e00d83dd8776003a1edc5f918490eae1d58d030b7a2ed21d5c5bb07550e9663283a4879f477c63743cb879e0f2c63b43d788620dc422443d586a6437a1e9d44525ed0f468f6933f24920d4c8f6933f22224924954868702e2060a1e7c6030c3238da1e6c3cd0afe193a1e6c5af0b621e94b5843cb8c0231ca074d11301d245e21e4c301267e4cec2b19338878f036c2854323885e0c8a0e8d00f2a3607421d8cf8917e90e9e92892af04f2445a011d33f263e008c99c4069837a01a21d2ce5d0c063a5a1ccc27d04ea43a2183c3072d465c621cacda30b390e3e045812681cf4cec8d880e722510e2eaa793f2866f0cdc1b2923c85cf116c173411ba85a046672f811902361c9a1c2c3852a6e4cea1c2d76922e613348bb43678ab24c821afc34702a6235c08e838685af0cfc1c341f7875e266a0f3c1f705ae1fcc0f341f78fe607dc16b40db81b6265a1abc1ef15c50d1e008961a86735014aca431b9bee34f41ef83dd0df25bd217cc01d1bd90bae3519456813b02741ed42dd8e9617d2168c42d08662cac7e74287969a02ac6244027843a009a140c6b50e2909fe04c84e8848f0cc41234273823a0e2a04fc753013e54ea138cbc11a8a17246a5423580261cda119c1370dc5084647786e2815f02bc61880a9166507ce98d93190eb24c5a0f5c4490d8900960128926838735246a18515168d01a60a481b300d200aa0b7c20f16390096a0981ea802f005c012406b80d6342c2e385c51809058e38b867c82ab33e45d785c319f903ee140828721d1033e340823508d1032e7ea80fa80fb1b3c0e1406199da0b446774017966e321c59d400f819e032c03e800f297204ac247801f0faa1b5ca6e97bb2ab207c40f994f1017e05bc3d680611656005c33890450b723a54b274061a60e0184a5a8b0c8197003ca6e81f3019e01f400794b90256007c3ea86dd0dae5374bdd9559092e07c405f816f01962cac1c280170e5a37d2067c0cf091e1214007948700fa007c3ea94dd0dc61becaac81ef025604dc2da930b260e02fc03684d722dd033e00794b900fa04ac00f87d529ba14b43718225026e02fc065c211260e52d45a3406180c252ca03ec07d04e2003ca5c87d50dba556413f97ba80fb003ca5c807d019602040aa40cb80fa003ca5c8045019e148424786c104e6032a067c07d001e52e402280cf29421214363831b02c5) (ReplayFast.packedGroup 6 0x323406c81b485af0154a1942d5803e556c16c42d38b9631fa0c6c05503190b4636681a4859f09dc3ba42bb823a153206fc6cd2b86037a083c01f020d0ade1bf8660854f493c92384bd05c9060e3418182854b1b8436c874c853b0c7ca0040d7809651cc04b80d70175063624786e2805f06348e5802f21d10a2e1cb825705150a163c996ec85031bcc7eb40618cfe01846c142758afe11bc008801306e5091634188cd118620d448782450499022e00f808a8233071c08c854c848f0254a1142458d6a5c0a11ac55d2e0507a61a9867f0dce15a40f488cd118620d4487828112290186418890b106600ec1a986e718d2018210cc58d02a1035606a953c841b09dc13a42078f7208620f9c277066506ee3e881ba83731f5410640798f6a01e2069c46101a501f6109807c80c7018c0dc41d988c218e20e8d7f503a101a60248068839b0754123411b84ee046a0e1c3e7066d06ee3a38e2e834b015437141a380a2161ca8d40af815e05f4b738b28831b00c401d90d482c358cc2ef867109f6154cad6812280830104b6d415983e605840ac40b989b202e20b6c2450c1a0f6a097c56b06cd0436022870f22f20b349a340d581aa0432083c04d2db5022e0e1808b169a14445a4408b8a26145c6a940798f4a0dc404540618dce415202ac079003e0abc02d84851faa0154030804504ee1b7400681a50d8a0b5434e837522ae06eca4396b680f30edc1574055803e1b7436b800d020e0abc03c86d704ee007c00680550576018203cd4870771018615783b7055e007c02d84851faa124ca5086d704ee018400686370dba1b6c1dd948708821d340d286c5208a34b416a869b07ae0dd42a38191031a53c4b4b81a3113205b40e680b300f218a4097418d8a8e007cb77818d03b20f220d1c1e30afe08d20c6c547003e39f40994061850a124ca50800f00c21a74361818d0776260c36e801f290e566405f82a7034506361428493001e12140c68fd5053a16c20c6c01f050a124c00780610ce21b6c13b844903ee121436e869b0a8e1a74a50873106e20adca78820707460f441a682a503190ade030869d003e0a14249800f0db609dc22486710e620dc40fb84850dba1a6c2a38e7d054a2f142ab801f02660c02152d4a102660bea030c6d70db6007c00682850926003c0d28060850b007c02d82ae834b1a640d24277886210b400f83b3085a10c4a5882d084e701141418d7684971a1c0188349050a092a134c6892c2d07ae2ef88f6828305c42b981408377007c5954189861619441774143876e03b60c486dd03d610b43eb81370e9a006c21a824f008a03b4111951900f201fc1ba96d30376050c52f82fe83131f5c21682bf026e0d0c1eb867c81db011436e801f0cf6006c12780ed059e39441378a5d01862fd40c48b4b169e170c58640ed8dba006c00f8045047e47dc0768b4f161a172c5a241eb9a5a04dc13487d7085a0bcc4d681ea84635dec235417983aa05e49e641b5a98a0bb412f416d8cfa05b434d863b054a0b720d1c2b7034605f209fc2d3041104c636186d705fa19f205ac2d705d101e6acc80b5076e04c45fa81b5088601e2098c1b52b3202d41db841108860dc41b78289026212142db8079a88601e2098d59908220a249eb8da7036a04c42cc405f803e017a052d23d13d24a7a03cc1b50262566420893d710de5adc43d80452432437ca35807905120d540594079808a46fc01780570462155c0ce924b08ae045409f880910161f743ed87f106f201e492280a5090a44f40e58594836b566405a83b7082206d424d976b17e9083629393fe836b14b405a959908865562098d599016a0edc2088443044606d400f81c9001a09cc1a3966302621cbc115820c84e7566405a801f038a0edc208827304ee5cfc1d8427784ee5adc43d8045227a02b40934273af1a5662098c00d016a0edc3b382df04e608ac098427384120e1c13982ed22ae1b3462a42df86be0eda098c0b5076e05a424d40c38262030a0becb9318965a4c625817d0b8631120becc4b0faa14b4a8b8b2505be0ba46209487187a1f2c18480c902fa30b2174c52108fa12acac1850a85bf312c5c982e90d9a310400f86cf0a5a2c9461c831918863a5473e9487187e31343108c3d0a261f0c62383ad1a820b7a18ccb930b92312a184c513187d0ba6b498c4a85af148423e82b38f4e0e2a157c01b001d0aa600d8108821b006c0864275838e046a0f6c0fd03da1c9a069c31101a509563108541130e197c3d697088453097c1b88478841f0f2c1e741a9841e02ac0d44219863226b2106c1490935035e11480d70a5204320f1c57f08dd066e7208f111b3105be5de8d370b9634e20b0c75d0dee4d2a0acd3470eb64d220a5c7a70f5e1e22098c3991a3503fe3418e352cd903a66b2839d1a91038e6b483e480fb08340b7407b86e20d1202fc3bb00b6017c1f7842d0f9e1e7403d800d27ae394416788d90f12110403e833f1fbe09cc0cd836f0d9a1b3c157407d80f6017c3e7805b001a23643c385830d5a017c3e7805b001a23643c4807b1e7e1e1c9eb8e512f1610b43ce852309621b642449489076e0dec7ea837501d1017e1dd807b00fa0cfc02f80e308821f5cb428159200e0edc1cf837106de097c36586cd0d9e3154688839b0841038e0e4841106d501f61dd805b001a1f5c03e86e327fe)) (q (ReplayFast.packedGroup 6 0x3072106c6490c8a14a46068621181107960f280bf000107a608a97170001045600081dd022a3cec106804a822b0cc40ee833720a63d7c4668811009604540f4940303d7125475a41e983ba0004198835328ea3de20f2c33100aa077482e8001039640a43ad81c71e7615d41b281e50c5e550c6ae41e58c8a190c6b2862b1ad9078e7528f591e8e0c84261800283bb007c0ee41e1806600f475241dd828200040f081dd1d7614347528331007a012c7cc8ec30bbe148ca3941dd80960cc4019967b0346222c7cc87dd064207740f18f470cd63d320f1c50d1b250786198857100aa078401981a300c23e6485841e180aa3b2426182d51d5d0776833850d1e81000602983311dea000476981a302823a820d1c57d0c8e190c28d967a80c30c7c45196f68003014c0308ed900a600047848583007e0154789833102823a84b3d8895106a50bcb518ef082831254025400180a6012c198853500010186029833100c23c242b28f5f0fca2244a34967b1d4101860298583034605040308efe8283014c77885830096191432185df03d62fb412e84f91dbe0c6c77382ed077e196470940618662014c02a8f131de21d6c322864309860d6c7248e4f0ec2392a025c331009615d40ab805307e2012c03083310aba5c5c1e1404b80c2014c1f8805507da0cc40258623009a05041e18f5f118e230c453890f277a16340ab940b042e091c0e584012fa2588c1f441418096188c030805307e201340f140d78c8e190c1b9835e809701842fb833100aa0fb433f805307e219140f287970c86012c1fe803f01ae0f0c0a0846b1116225444b8835063e50bc1f482170bbe072c16a8c7d1cae096ca4383128283035c1e184c307d2177c0f59633080219c415a90630966055a06bc03f0c8a3d7c74f81e9048a055c19e834f0a6650ac10b404b80c2014c1f8805507da0cc400d86070066012c7cc83c28097181c019867f0c8a190c0a0804b08d6222c44b831f07d2177c06b8e568097012c261952b07d1050633f819d038e072c0ab821706a20502030c33100aa0fb42ff836300c2188c26c8ecd11ca22442ed940907fa52240ab40618bfe0d8c03081570c92191c3218493090a181c1c981712fb5018602983f10bfe0d8c02a83ed06621d643228643277a161c1e18f191ebe131c46383e911c6025c30f819d21f9014e191833100aa0fb403085ff00a60ff43ac81e12942188a029c053078615b41b088e911ca239c41a89051226077479c827f042e10042f6853280c30c8c198805507da19fc0308623007213742b8846b1122234c19982cd07f90cce03086230ae200e433f84dd08d6225441a80a1069a0fa402983c31b0650640ab833d0b060cca166c5710c8e190c2e794692912181c0b8815680c3014c1e1827507d201841bd41a3823e57ea030c6490f7e22ac41a87fd0996014c1e18037059a360cb1781a302ad014e1b3862306ee17fc029858d02ae01841bdd4a107f9014e1b3862306ee17fc2ae8f5f119a20d402983fd1b0607740ab96a3042d0dde26f8f1886e7392c05a8e4686cf00e41b3436f8c92190c07d85411cc90dae32286470c86394c2a08e56834706740d1436789ba3a7a1b2c0451fb10d8e2b6833086c3137c7664323864601541b0848f20b90d86191848f091219243239041092a3ad402c8477114220d41278f791c563f62191c3310ae21224191803900aa0cc4b0a888b0fba0d8426e9073092a0c8476443618a460d7e32486450c8e38f471f85411c750d6e2b8833086470cc401c8f9900aa4284191888b0fba0c9c1acc48920d90c9e19084951d85000632486471e1215947cc8f5f000200cc4628ea10fbe122c23b8ef8815b1924321801f064e148c2968e41015a2e021aac2d50c610d361f886230d0a15c41a1434791220684bf241e18c8a190c0f084db0aee5df217ec137008a192432386430d8a1b7c15f83450e8e0bf46a785271abd0d1632486450c8635442938d648687131483b88a31e890cfe1f885ff09b6188a19bc55d20a50cce5f6853284f704dc0d2412b803e025413d804500b60ccca5c852d025610fa199d5bb008a192432386431aa6357c36e97a486630f047f68045064f1924321852d0a46354a191c68107690c8632486472c710c7e261849e86330ddc00743138c9238543218e1b0c8e02d470b427f8eb215b41ac421f84fe1c8209ec03b027a093209ccbd3027236346d5955b242904e600f8b57043e36ac09c8da906322f4a10fc0c9043e144c6cb421f803e04e46d48d150a5a1f546d587cb16ae087c18943198b86367405a8da48627556462b430f8a4e1b343ea81a484ff1f3c0cb427784fe531208cc2770231058613b8160854b09dc152430b84ee0e0a09fc277027d09fe13b827e861309dc22c41ed84ee07b2098c277026105e613b8178845309dc114430184ee0ea2034c27700d1065e13b819680ff09dc03f42ff84ee0e32163c277058d0bf613b84b685f709dc3a642f384ee1c9a177c27706c50bb613b836085d309dc1ad412384ee048a148c2770521099e13b826684bf09dc12f420984ee0822172d4ed0a825e2216fc277003e0034a10831302c506b630882132b0a519c0d642c5a63245c426e930e839b1b3c19882c503990b765f9807719b50b662208d4b29ba5c7a0c9c19317b90b5616a830e836b09dc3eb86cf27fa) (q (ReplayFast.packedGroup 6 0xc841f487dd1116248cb0b84d902ae09742ff40d78002005400280d72c1e414a06bc0050006046476181a10ad6136406b41198d021aac19087dd1116248c26c83210fba222c00980010232585c0e981610345074e19087dd1116585c000898d03c5046619087dd111600140098001213a585c08c8f4c834726347a941a180263b0c76281611d75062e0188279278d05e634d82fc80071924323868109860c7c001889708ee222cb714015802601340008005002a12440a0d79d07850056000800500261c0c9de85570b0a3d340298ec2800b00140098001002a155c2ac855f0316050408081a10e06046482b4015800a00540a081790c463cec02981ea82f3123c00a814102ae014c0bc4141918a1f7c00280010e06050200ac0050c8a191cbe781010a7204440d180151e76123c0ab4015800216443118ff9279e00547c741a380260cb40c5c013277a3cea002c6490c8a191c2ad81a30a7214dc002818a8347192432388c50fca1f7c448847508ee199483041a18026000429982bb0bfd062e004866909ca11da0b2c5730ad63d4a08ac2871a9102b61bf951102a1012e12a87a50229004e00980ad0095005600086490c8a191c321858f0b1257e494b80148027012c009816507da13741aa4165800205940ab818b0b1e3e820c5c01308c20cfc1aa41658096004c01c86450c86062c1f684dd02ca17fc2bc83470f5505960098573000205941e185810096004c0c583ed09ba1a04322834307d2177c724418b800205941e186f103161604630418b8096004c01c84610c8a190c19f85ff0af2068430e88e5112211920b2c04b002600042b397cf0fca224449f83ed02ca1dfc1aa84c51b760fa20b2c0130ace5f3c46388e308c2012c3228643067e5f4c2ff41158f460b92009c04b015a004a027d7cd20d9011e83990a90ade014a00ace890a4239a2009c04f0096188c0ab81150026012c2ff81a1000219243228015008e077c6444047809617fc0d080010c8a191c05a81df192500560d086490c8a191c3218c8b1396326464a847d1736005402381710c0d0056256846e802700042c58157170a004c00a80470c0e5f341e186f104ea36c44bf83e902ca068c2cd818a8347000432486430c7e39043bf84cb07d904560ab804b0002191432181150bfe068c30397cd078609d4b2f818b07d20fb4ac995430996395a0d1c34b0001045608a81798926181a08ac5f71b9a055c2b780010c8605c4be683c30b0a305a027c001022a012c2448001009e05ce3819040809f000402781158e06188a027c04f0282228441a81150dba41720a0c32100363ad208ac04f03d6013c7ec8e2b29123de2027c7030001012e000804b1da6013c3818ef4809f013c77c848907e1013e0258ed30002050444d88a7009e155c2b5855b1e1a3c24378825d1dfe0c7c08a404f82821f74445889d0fca012c76980010c8a191c1008ed9009e35c478485370a7219a4002846882830c840b941018dd6045c29f404b80963bd4080855707e2050478681791116230cbe78f0903463c4c26c81bb86d614841af41a38dba0fc20bcc1411e1a012c77a803d0202155c1f887ab0dba3c4a0a0c04b1dea00f408085570002160478497cf0fca224402a8f130d0211a2025c1010aae012a080c1411e1a15bc1f88495091204020a0c3f10282123c77a41418ae60fc40a084951d4105060258ef50002191c32197cd02e23c242e786f111a62244b0b8681022b3184789404b80960fc2080cea100a63be2025c4831df2014c2498ea080030004247804a80c3120c7a040538c8e190c0b889a506410106b8b906e80030cc400080412fce0d6c020c0410202000402a833100a600cc0f4811500c207940bc9087098205020bcc0492db501860008053008200cc0f48101022a012402a90a900c2054eb6d908082830cc4342846b11222394445889700aa191432181e50c36421c3ae97d12072074c7e341158002014c02080330662068c02a83311ea607947ac4053820200040298055066219143218ef520ba415c3ac811511c2128430f411580a63bd4198805520ba000482b8153208e1d6408086450c86050430f819d0a0e04520a0c33100aa4174000905702a6411c0298ef5008204044748835022a522428381c5042d045619887dd0096015482e800120ae054c82387590082192432286430642410427b859d1cca398c0dd8e6680830404000805300aa0cc408a8ef520ba415c75a814102a601048234153898e55e20a0c1150002083208ac3310ae2000408a81411d8904560258055022a1254764411586621a1426c8ecd11ca224423141018002054c08a817900960154080417980a605ce00d8ea082a705cc000804b00a60154198864703ba3bd482e90571e76040c07e875900923f64133804502a60a44a1381ed2eea05e46b14217a15a3de2106d7e70661077610681dc83cb1a140f2420d866215c402583312cf6222c44887dd11ca0c84106848920dd083626c8ecc83bb01541988fe9008a59ec44a8835049e3e4c14184ee8203040475781dd05a907a6198868500a601547898f0d03cb13641188ecc82e704b4000804b0c92190c0b9859d0a5e149473241dd9d8a136476441158096014c77a81011d69000602583310c8a191c321800103ba04540f48f3b0aea07940808eb502e2083460b8c210a82) (ReplayFast.packedGroup 6 0xedc00740ab80fa006c00783df0fae04dc2098045028607ec371407d87be1f5c09b94b9293a0edc20980ed182900ae1ef8045057e00ac0be807d2ab60df203ec3df0fae04dc48b83b7000a03b4371852d07be1f5c09b8917076e001407686e3008a01f45e58bc90b7e5bac5e3407d87be1f5c09b8917076e001407686e3054a093c00d9599003e088c022807d169e35ac18180770b8e170468c8d5b1ac20bdc695825f01ba09dc1b682f512d608fa03ec01f008a5a441ef87d7026e245c1db800501da1b8c1528045060601dcb5b83df2b321f5c1278917076e006c11181371a5605a412f82770b96245c09b80451a2e379c06e82f50b920db406c8d59029208fa015c01f033a02fc00f83df0fae09ec296804502de0f7c3eb827b008a0b5429196b72df601f4287801b0056183c0808b4f179635540558077019206b486380f11ade189c3ff81b11acd00ae0bf842700fa06745e48115169a354c03b80c901e21ffc400802b102e056c0b58d2f03520314074410182fe011416a87c90b962c344c983f3177103f630c820b239d03ee12b89390f3e0da2044d1b305b100e66298088806700e4019803f216d03760da915681b738e4b2940d78c4239f2066d46d0f3502ee5ca8c8105a632045ca852d0b9231ec74a8c8302fa007caad8e7d164e31bc2fb86210f36101463e887f0e7a244464094c118c502b6992885f2639025608e8d748127297c1dd40918e361f3c0988210811f1f5431082c680d34cf492482cb0e223cfc98a4065808a043a009c01305c200940204061850609f48dd40538fa2428a027d5870f061e041ef84131b421bcc11e88ef091e1ddc3714049800a02fa023c8d90199010697d924f067647c2000c001104100f60008824805700043f54015808a5642009c01301ba490a009c03f007647aa005c10b038606fc8df400980124cf40a393468013002498f84d32645002626782ac800b006c9eb83dc80070ba433e40018002000c005848907f900060018009000212243034001800a00042b98171008d002624680038006002475b84950725002ea3a80128013000c1c98005000215cc01e80130c8e190c0b885cf119e234c44b889108d21a048398fdb025605e47dd97d120cd0006002800300260004004904107260134248846f1d6e16140274009801212243114009800a004c000804d0906121c30397cd0281001600180050012055c0308f3a801300140048013037a0004381802a8013001400980010016025c04980951ca207140e380090bde52243818f790c463ee481482b10689002e00580130092000400a8041005658b4241859129321974bdc8391089a0492020c5892a3500ae311811b002500560058013009200043248643038a06cc0e381d500d235c4185801520a6188c82b84fd0ab202b47324015802600042419499056e17bcbdc400b800605cc000400980021bc42c485510006004c17785ab02e500160018013000200143788009009216242a880150082002c17780530b5640ac0e2951a8017004c02480010b121bc42a8800b001a047cb31802a80a7004c00085890de21544a4480490006192404b80952b720bbc2d597171efa3ff48378fbb20ce130422f4041844a546a00ac0130002162408f8041002a06f49dd4041802600042c486f10aa2002c006811f2c220124001809101b600ac1b780650ad6010200ac0130002162437885510016012400a8093036602ea00ac013000216243788551291201240018643041204fc0b385ab03a25c5c0f98f7d20de07147dd856b20560ac46ac400b823e0124a8d8391036606f4047894702ce0822004c0050006004c00081571e82002408180fd024614bc005855702ca59e46d885e30b560bca005c52506de5ee2004c1570a5a0024752815708c21924321800b1eb2016c79881750a46303a005c0031e825ee40ab80050c92190c00580fb06de15042b5805309863902005c0031e82055c323864309ee11f47a384c31ca500260018f410916055a002c00500063d042448156800b000c00a868901ae0014100888b1186002c072810106b2000c32286470a72002413984891fb5040600080030026191432383c3072614e4080961f022214cc20e942d06725ee2005c015000a080444588c3112e000400980490c921914323800d02320f0c29c85370202002c088866d0dca14cc3099427094e19f47c7875107d1046600a80030402222c4488897118623941ac86490c8a191c29c85370016044433686e5094e004c02480010c8a190cb0f942d0e3606743ab861f02a5035e06b8003023212341c94119892a035e001860709123ada023c6470c863c1c1004015802a52241fe4015800652242448f7c800b004c000855b0ad6587c84e40038006001402a83ec800b0014001849500aa3b243248643002a14942978fe9008a354a00ac01520ba0c843ee888b1136229c0099661008e421cbe88fc72d0e0fd40248f9304d23d62023c47100260004b6d85e50092011c7ac40058006001402a90a08007006c001405380263d1c0b08f528007005400280010006035c2ab811920a63ad42c480531e7504662ab8003000a1a0408c84d908c6222c3ee81bb064d04662ab8005000204640f0846911161f741908ec30b023b1208cc0010b1e162484e4003802a001400086230786181c34080030de2)))) (q (q (ReplayFast.packedGroup 6 0x2f7401d9599017601642048bc080b300ecacc801f01762c5416a8bc1017e0b0a013c027180e2f7401d82d5088e5274acc8c030176575420693170c7e18ec1db80c5024d009e01d80272ab6300a013c059180e2f04329803b003e2c544c8805b17f6032428a802701761044093806b032659940b4971b0cf9016e02c803b0fae1b3417d40598ca601ac603803b0fae007c58a82d51782016405d80a92a422fec36685230349016601d841117de2f043298c0717ba007c02d85f70c525a5c600818700c6094429a80c100aa528402c82a280c71cfc5ee88d5124a102c602405b807610445ee8063291200ec329841117ba018c033801f1e7e016a033c2891fbe4a5c093405b9782301c5ee82d50c4a04ec0b6805b00e259fc11d82a280c70b542cb859d05125284059405b97ba01663848c04807701645f98c030f9a2eac00f8b1513220b546028c33105a220448d805b17f61454212812700d617dc02a803b0f9e018a01dc16d00765752031c8d90e4a0b7c38087230e69016e2918c0518062eac5f9812701b65e941dc8beb179e003c037822080b3007c58a8bf3180a30cc3e5805918022f0429687d51cfa55642fb80850175016600f8b1504360b5460287b310fe2444440891b0a5a2f0473880d701762ff42018e7d0b3617dc60382490e0e0a12019c12f2682156c991402d80660c54873802d228900d61889145006a471a028c6cf0d9a099462d403f81d60bc201dc74b2b6900c6ae8846e805f08a405940238056005601f8031267e008c8f694a101ba124c9249111005e08bc0b884852652114c02c8051015600ec00f805501be4bdc99e81130d060054126813d286a20ac41987db101e028c82591770ade58b499d4015807e005415c8711262a018c02682ff27f5014601f84932222008c8f681712942492406e92a90306025201fc01b049e008c8f6911102e20be498f8031267e49240cc85a725524bdc01dc6f304720242018c02323da093c92483530d0e00c498f803b007e006c88880c302e20534a7592f702524ce201fc031263e008c8f6824f07d6492201dc02323da4c1c12792490aea00c498f835313b202c2018c493049e492401191ed06a644440b8803101a22e92018c023049e444438083d1004647b4127924902e200ec02a803106ba0db41e9403184da1cac1d94023a91200c499c80230ab61564034931e804700c499c9249007e4cec011930700b6019c99f86e70d0e1ccc02887132222244c24994a704024c7a033d249007e4cec011930700b600c499c806725ee023498f80d926522764246911080cf492401f933b00464c1c02d87031fd60aec98f829301c5016e1a4832f06824cfc97b93150b1e0a02011c08d0046006c01f933b0062125c02d806728ee163c0ae405ba63e49241008895106a1a2488892a90186015c0c5967101ca016a033c3af095251dc03384ff043e0572046c03f00d353c499d4023807e4cec07493150392086401f933b01d24c540e48031011a006c924931f18be008c12c80c30eae108c22080d500b7016c03440e9a49200fc99d808d267e00c499c86e70036444407493df012903a648994a72cf653c498f408d8036163c3908ccb043e001406186cf089a09ba01fc0312672492401f931f011a006c074820104b203b498a8055002903a604680e9249200fc98f868900624ce48888201112a20d40769315066a4bdc08e8f811b4e4aa4002818b285a0b22076c88b1186013c97b8c3b0ba203b47cb92cb11ee4cc2076c88f12064c7c34485f700aa4cf4004829481d30234924803f263e4c1c00d911113b20cbc1a092f7009e4c52046d24900624ce499f86e7011a4c1c02880b180364442046c01b007e4cfc98f9249222259ec448890b011a4bdc13f809580aa4cf2046d249267e00c499c803f263e4444b3d889112165fe498a888f120617dc2c9811d204e0e14046933d0e222192046c11d204e0aa402d403f80aa00fa028c68706921ccc790824a807f014401f88a9267d00fe924933d0d0600c499c87010eb2124c8888243260e00fc4198913286208d498a815d023a0234954818b284e1c42046c11d00a20db404a88fd29c609b201fc0312672492499e87590926444412193070dce227c46584852652016487085a106f24bdc29b84772552047441785d10ba613ac35d801901624cc2018c055007e49244c6933f1306006c888803126764cf43ac856d263e002410088951122223c41a890b120650bc13f8205262a4bdc2f692ca807f023407480ed01e24cfc924930706920034a78931f007e30a40fa826b16ea1b94155869681e353c402d40ed80365c5c08440e9811a160ca789249263e00fc614933d267e080444a8835285e5a8c98a40e3860a006c068408da492038c381808d263d038e378858318c102360ed9331267a1a440ec96110ba259344458897094a0234b8b917681bb4924096832b249204b411b833b25ee013e0278da681b3438442e820081571af4157408583020212039c62d1cf9012e310804a806f1a4c34180370d7e03fc43c890100e60c5a03ec0c701ee53fcacf407b8ed220fc145402b87be556c015804519560114b74802b857e00ac1ef81370156111c1db807d00f6138a03ec0ab026e0f7c3eb8447076e063c03e824f17d2006c06c83750531036602280e30c7603e2055c01b0156) (q (ReplayFast.packedGroup 6 0x16c12f83b703220c6402b4005806e00140e580850382015402694750006124c247848500620054bb28059002e013c083804900a6022cb7780ab0536007400f803880b3015403a4039854e005200fc039105e02ca003c01f000d015e00f806280a7007c167404f803e08b200bc01f002d010e00f80428093007cb434047857e253a022c01f16b9010600f8b42807f007c5bb403b803e2d92006c2af00060abcaad801f001a015401d88d9284100ee01d803f0f9e1dc4367825f031a34ac02f849a807f01541f7803b0882093c02487cf00aa0edcb6c96b723660a7cbc98099054100ee00597ca80730e9c0d58353008900de00f80be806701543ea9432800f0f146514003801600dc3c18e7d003e001c05f8039000600dc3bb800d00aa1b8c04883b7034e00ca001c48f0056000a01cc523006e1ddc1684037800e007c05f824f009e015438d842108461bc437786ed0886097c01b976f0daa027cb79863b03ae0434b5b40378e361bbc003842308861bb412f8721003e00dc019973f076d00de0038826806704dc36c8032806b021c0b88064800f001c1dd80352ea2566201ac0550c66162c00f95990fae0a9411996970005001e02a8007000a1c6c39083bb0456110c17d8137076e007c15293ff2e7e00ce0998014805b085406382e2804b009416a80150a5a01aa012c0250a1e007c5b980331c7600b4674802705aa01dc0d286cf02721b2c55a867d00f637e4aad93f3011a0d5a019c025061e00b6287801f05a200fa012c7d500d5004e12980b90159002e12780550026001c015801f001a02fc0168485091e0054005846d004a022c366830d078d009637d97bb03720f34047832500d9002e016848f049e0154009800b011a0092016c01f000e02fc1278055002600ac001815f00be01c431f852d052609c2012d6fb293a1f54a6e83b90dc607bc041400b800e00b401286e10016093c02a80130d9e00ac019949d191a123c001803506ea5adc24480ca806b527401597c5007600d2019c00b0036015416d802b049e00cc8859319248245c41d9835d006e02dc951966d00ae098c1304037804a002c1278055002600ac247836d00060b14173403380660eca01ac05f0c7e01c2019c02d004a1b843678033006a0dc412f86a507b25ef201ac03327fa07e401286e100160154367802b05821eb40c683e100060ca40f340338d9e00b401286e100160154015848f06ea000c12f8095003e00340af81cd03cd00b636782f503e20a3a012c24f00aa004c01580152eca1bec225808b2b8601746ee850928ee0a72009c2bd0017007c05f8007ab320eea001c05500721f3c012876b000a093c00982bd02fa1d5c00f800d196600d400582e9032e1b8c12f80030aae014c2c084950d1e001c0fb80b7017a033c8bd819f23e1002e0028013004a32cc12782bd0db20164149958700163482012c013003e00340234013849e1d5c3c1804f032a00b401a809d006600dc3478013004a490caaa9172806f1e0c016809d0f9e007c006800302c61b643668015012600fa019d32522f64bec8f8924f268e01040898689028900b63e78783032a013c127898d003600cc0168037264a4bec9279347268611943758117052e01a44459335265a230c244853d0dc64ffc2e89392806f093c00d802d131a1e0c0198195009e00143ab801f001a00dc0ff80250d1e058c0a84037805a00cc0ca86671202241c46194a708ca4c8c921917325e64c8488684570dd6045c22a853d006e4c742e888f7258902762ab960f026900e602a8da70e360a9437886ed007251a424b8075095207f41db40759cde4ffa01cc055054a0a4c38d86ed0e4201d404e91b307761cac3eb8039076e006c9ff80192e7e0e9204ec2d9077501d61528293002a1c8400f82bd013a01d42c7801b1cfa35245a3865501cd027615e82931a410256352809c811b09bcb278104800f001c00f8b28800f03940be8cab015e02343e48006811b32ac6538517042600ac2fb865711e62014a458ca90a460052042c3bb038a566203ac00b1b4e0622024c01f009101c63c78159032a353202dc20700b501660ea805880df10340bd40698ab6036201ac0d30069019e0b8804480c70704184406185aa066a02dc12100fd011603091d48053570c6fa80e0800f001c684955b005230d40038d090a5a001c5cb8d08805332b400f8b3d19c6001c6848cef005233f45da80450a26016c67b4045808a100c10d861501525c7440b887f086e206c402817501e500a60148d0d000e01cc6844029803e2cf4677821b005221fc488884d110a22cc40e80a9008a101c20186b501fa186403a957d0ce6496405386c90e761ce41a985131056507c44b84a709cd01660a5871711dd001e0318c35195a001c00f8b3d19de145c6568063186a183c054802b0426019c07a8801102e01640d74067803e2cf432980c9018e33dc65e8d730a465e92003c409000d018e0318ce3195a00ac00f8b3d000a3434202806680c7018c48b4067830a33ba031c01f167a33bc28b821d000a343403187d717d254646568cd907ce5762031c01f167a08740028d0d0f8a33bc28b860d0cae23e4443838919c65834003405b816a055202ccbb51a2630d201dc7d307de1d143c440278076009c02c84170176007c58a8bc1015202fc5ee82d5049e44f41208baa80b3) (ReplayFast.packedGroup 4 0x154457400f80261b02002c01b001e001400540159cba00fc06680608003053c013800100720092000c001006e4a5c29a8015017600ec02580731c32083c70f81810bb2237c40f8030802b009c70e8015087200da00ac5c9004900066f980370076336c022804b1c32009c00a8227042a056c027804d005200046c4801d100620044368817005a387c70c803b0176083c0c08031a7de34ea016d443039e38743d381f9291a579200ec02719b6089c01d8df302b600dc022804b002a085470c80011b120b5400e850f0e1a02d470a401d806600da000c42905aa031c01880f70a1e574405d8181007a000442a886d003900a66f9802702b6089c66d803b014200a46c4802d0063200c3ff886d10a20072014c0a1009e387c01d8027042a005401b8045009638640148801102e0124018402980760b5407780f30192143c0148e14809b056c026404f806e01cc022404d8076085409681771c3e00c44098817006e012c70c804980de10e405d4045804a009c01cc5c91c3900de70d80270b963872018cbdb008a006c6628081077600ac85c402d860600b200fc0550df5007618180fa802b0b7401d40138a4601641574009811200160158037010a00140e580030af606dc0e0805500be00940098009012e4f6c24a85230dc20bac24e86c105da))) (q (ReplayFast.packedGroup 3 0x1f3c3ea8001011646cc146800d05ee0e82006c04300290026157800b000601540158007000a0c7402f83070049001e00982af001a003c00393930db2008caee808a800f126400780550d82093c002802b07760034a3887d7044600748ab80072b3200240018be9034a123c0ca892f039200ba00ec05100b601fc35197c2801b0eec00e86c1049e00ac007849900421b3c62d8007013639441db800d0056000c00580b3084211041804021801a1f5c005842107560eda00ec24f0056003c24c84af096222c40108e51000e0eec3eb800d058e599403c80b2800f2ee46878d230082001c69082150a2601f2007c00f000a) (q (ReplayFast.packedGroup 2 0xc942428001031a000c32d82b3004e080c01a806c800700241578001031a1b2c24782d70026008c0058003294200ac00280550116005c8d9806505465e4c6298d11077a004400c804708de09bc2c3855700ce02949db8b91010d00060048485002600ac02a8007000a123c192801f00460abca5087a70fae) (ReplayFast.packedGroup 0 0x1b055e0024a50802b000e001402a800b091e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35207 : (runProg 6 (evenMask 217) (s35207,get4 s35207 0) p35207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,Z6418,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4270 u86 86),Z7126,(R u79 Z752 79)⟩,⟨Z1513,(R (R Z5024 u76 76) u102 102),Z1513,Z1513⟩,⟨Z2356,Z5643,Z2356,Z2356⟩⟩,⟨⟨(R Z167 u36 36),Z3616,Z6615,(R Z167 u36 36)⟩,⟨Z981,Z4482,Z7263,Z981⟩,⟨(R Z1817 u115 115),(R (R Z5163 u102 102) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u49 Z2547 49),(R Z5841 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z392,Z3810,(R Z6779 u88 88),Z392⟩,⟨Z1187,(R Z4714 u124 124),(R Z7502 u88 88),Z1187⟩,⟨Z2016,(R Z5299 u84 84),Z2016,Z2016⟩,⟨Z2965,Z6072,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),(R Z4064 u76 76),Z6971,(R u15 Z622 15)⟩,⟨Z1389,Z4879,Z7710,Z1389⟩,⟨Z2168,Z5439,Z2168,Z2168⟩,⟨Z3221,Z6202,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z6472,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4314 u90 90),Z7178,(R u79 Z786 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5047 u76 76),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2375,Z5725,Z2375,Z2375⟩⟩,⟨⟨Z247,Z3651,Z6667,Z247⟩,⟨(R Z1071 u86 86),Z4532,(R Z7308 u88 88),(R Z1071 u86 86)⟩,⟨Z1893,(R (R Z5193 u84 84) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z5955,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z6827,(R u65 Z446 65)⟩,⟨Z1277,(R Z4750 u76 76),(R Z7525 u88 88),Z1277⟩,⟨(R u100 Z2061 100),(R (R (R Z5331 u86 86) u90 90) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u124 124),Z6106,(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z3017 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z689,(R Z4106 u76 76),Z6997,Z689⟩,⟨Z1407,(R (R (R Z4921 u76 76) u84 84) u86 86),Z7765,Z1407⟩,⟨(R u44 Z2191 44),Z5484,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3247 63),Z6246,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,Z6535,(R u65 Z62 65)⟩,⟨Z875,Z4368,(R Z7204 u88 88),Z875⟩,⟨Z1644,(R Z5080 u86 86),Z1644,Z1644⟩,⟨Z2401,(R Z5792 u102 102),Z2401,Z2401⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3691,Z6719,(R (R Z298 u86 86) u102 102)⟩,⟨Z1089,(R (R Z4614 u102 102) u124 124),(R Z7399 u88 88),Z1089⟩,⟨Z1929,(R (R Z5222 u84 84) u90 90),Z1929,Z1929⟩,⟨(R Z2779 u56 56),Z6004,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z482,Z3895,Z6905,Z482⟩,⟨Z1299,(R Z4784 u86 86),(R Z7553 u88 88),Z1299⟩,⟨Z2110,(R Z5372 u86 86),Z2110,Z2110⟩,⟨(R u63 Z3140 63),Z6135,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z711,(R Z4156 u102 102),Z7040,Z711⟩,⟨Z1464,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1464,Z1464⟩,⟨(R u44 Z2249 44),(R (R Z5519 u90 90) u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3263 127),Z6327,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,Z6566,(R u65 Z117 65)⟩,⟨Z938,(R (R Z4415 u90 90) u124 124),Z7234,Z938⟩,⟨Z1712,(R Z5104 u90 90),Z1712,Z1712⟩,⟨Z2504,Z5817,Z2504,Z2504⟩⟩,⟨⟨(R u79 Z346 79),Z3742,Z6751,(R u79 Z346 79)⟩,⟨Z1142,Z4656,Z7436,Z1142⟩,⟨Z1945,(R Z5264 u84 84),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6046 u88 88),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4024,Z6937,(R u79 Z550 79)⟩,⟨Z1361,(R (R Z4824 u90 90) u124 124),Z7650,Z1361⟩,⟨Z2141,(R (R Z5406 u86 86) u124 124),Z2141,Z2141⟩,⟨Z3198,Z6168,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),(R Z4212 u84 84),Z7080,(R u15 Z731 15)⟩,⟨Z1496,(R (R Z4972 u76 76) u90 90),Z1496,Z1496⟩,⟨Z2327,(R Z5573 u90 90),Z2327,Z2327⟩,⟨Z3321,(R Z6375 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z6435,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4282 u86 86),Z7133,(R u79 Z757 79)⟩,⟨Z1517,(R Z5029 u76 76),Z1517,Z1517⟩,⟨Z2360,Z5662,Z2360,Z2360⟩⟩,⟨⟨Z194,Z3620,Z6624,Z194⟩,⟨Z991,Z4498,Z7270,Z991⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5167,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2551 49),Z5853,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3817,(R Z6794 u88 88),(R Z402 u88 88)⟩,⟨Z1194,(R Z4732 u124 124),(R Z7508 u88 88),Z1194⟩,⟨Z2027,(R (R Z5308 u84 84) u124 124),Z2027,Z2027⟩,⟨Z2978,Z6079,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z645 79),(R Z4074 u76 76),Z6980,(R u79 Z645 79)⟩,⟨Z1394,Z4885,Z7728,Z1394⟩,⟨Z2172,(R Z5455 u102 102),Z2172,Z2172⟩,⟨Z3225,Z6210,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z6495,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4328,Z7186,(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5053 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2381,(R Z5730 u124 124),Z2381,Z2381⟩⟩,⟨⟨Z261,Z3668,Z6695,Z261⟩,⟨Z1077,Z4540,(R Z7313 u88 88),Z1077⟩,⟨Z1911,(R (R Z5200 u84 84) u86 86),Z1911,Z1911⟩,⟨Z2750,Z5962,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z6865,(R u65 Z452 65)⟩,⟨(R Z1286 u90 90),(R (R Z4768 u84 84) u86 86),(R Z7532 u88 88),(R Z1286 u90 90)⟩,⟨Z2065,(R (R Z5336 u86 86) u90 90),Z2065,Z2065⟩,⟨(R u63 Z3037 63),(R Z6116 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,(R Z4120 u76 76),Z7010,Z693⟩,⟨Z1411,(R (R Z4926 u76 76) u84 84),Z7801,Z1411⟩,⟨Z2229,Z5490,Z2229,Z2229⟩,⟨(R u127 Z3251 127),Z6287,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,Z6540,(R u65 Z66 65)⟩,⟨Z887,(R Z4380 u90 90),(R Z7208 u88 88),Z887⟩,⟨Z1655,(R Z5084 u86 86),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,Z6729,(R u15 Z309 15)⟩,⟨Z1093,Z4622,(R Z7403 u88 88),Z1093⟩,⟨Z1933,(R (R Z5227 u84 84) u90 90),Z1933,Z1933⟩,⟨(R u63 Z2826 63),Z6023,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z492,Z3978,Z6909,Z492⟩,⟨Z1303,(R Z4791 u86 86),(R Z7563 u88 88),Z1303⟩,⟨Z2116,(R (R Z5386 u86 86) u102 102),Z2116,Z2116⟩,⟨(R u127 Z3154 127),Z6143,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,Z4170,Z7045,Z716⟩,⟨Z1470,(R (R Z4948 u76 76) u86 86),Z1470,Z1470⟩,⟨(R u44 Z2258 44),(R Z5531 u90 90),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3270 63),Z6348,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z6575,(R u65 Z129 65)⟩,⟨Z960,Z4422,Z7239,Z960⟩,⟨(R Z1736 u36 36),Z5127,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2511 49),Z5823,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z366,Z3749,Z6757,Z366⟩,⟨Z1167,Z4672,Z7443,Z1167⟩,⟨Z1950,(R (R Z5278 u84 84) u102 102),Z1950,Z1950⟩,⟨(R u49 Z2921 49),Z6052,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4034,Z6944,(R u79 Z557 79)⟩,⟨Z1366,Z4853,Z7671,Z1366⟩,⟨Z2146,(R Z5411 u86 86),Z2146,Z2146⟩,⟨Z3203,(R Z6178 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z739 15),(R Z4236 u84 84),(R Z7084 u88 88),(R u15 Z739 15)⟩,⟨Z1501,(R Z4980 u76 76),Z1501,Z1501⟩,⟨Z2338,(R Z5580 u90 90),Z2338,Z2338⟩,⟨Z3326,(R Z6395 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z6447,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4292 u86 86),Z7162,(R u15 Z761 15)⟩,⟨Z1529,(R (R Z5034 u76 76) u124 124),Z1529,Z1529⟩,⟨Z2364,Z5694,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z6632,(R u65 Z221 65)⟩,⟨Z1031,Z4510,Z7276,Z1031⟩,⟨(R u100 Z1857 100),(R Z5176 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2706 49),Z5859,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3847,(R Z6799 u88 88),Z406⟩,⟨Z1235,(R (R Z4737 u76 76) u90 90),(R Z7513 u88 88),Z1235⟩,⟨Z2032,(R Z5316 u86 86),Z2032,Z2032⟩,⟨Z2984,Z6094,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4086 u76 76) u102 102),Z6985,(R u79 Z656 79)⟩,⟨Z1399,(R Z4899 u124 124),Z7744,Z1399⟩,⟨Z2182,Z5460,Z2182,Z2182⟩,⟨Z3229,Z6220,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z6511,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4344,Z7192,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5064 u84 84) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2390,Z5738,Z2390,Z2390⟩⟩,⟨⟨Z270,Z3675,Z6711,Z270⟩,⟨Z1081,Z4552,Z7320,Z1081⟩,⟨(R Z1919 u102 102),(R (R Z5208 u84 84) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2771,Z5980,Z2771,Z2771⟩⟩,⟨⟨Z465,Z3879,Z6890,Z465⟩,⟨Z1291,(R Z4773 u84 84),(R Z7539 u88 88),Z1291⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z5350 u86 86) u124 124),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R (R Z3068 u115 115) u124 124),Z6123,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨Z697,Z4130,Z7018,Z697⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4931 u76 76) u84 84),Z7817,(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2237 u108 108),Z5499,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),Z6298,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z6546,(R u65 Z70 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4392 u90 90),(R Z7214 u88 88),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3726,(R Z6734 u88 88),(R u79 Z328 79)⟩,⟨Z1097,Z4630,(R Z7410 u88 88),Z1097⟩,⟨Z1937,(R (R (R Z5233 u84 84) u90 90) u124 124),Z1937,Z1937⟩,⟨(R u127 Z2846 127),Z6030,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z3994 u90 90),Z6915,(R (R Z508 u76 76) u90 90)⟩,⟨Z1307,(R Z4799 u90 90),Z7587,Z1307⟩,⟨Z2133,(R Z5392 u86 86),Z2133,Z2133⟩,⟨(R u127 Z3165 127),Z6154,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,Z4186,Z7051,Z720⟩,⟨Z1480,(R Z4958 u76 76),Z1480,Z1480⟩,⟨Z2295,(R (R Z5552 u90 90) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3293 127),(R Z6358 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z146,Z3589,Z6588,Z146⟩,⟨(R (R Z967 u84 84) u115 115),Z4454,Z7244,(R (R Z967 u84 84) u115 115)⟩,⟨Z1765,Z5140,Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z5828,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z375,Z3760,Z6763,Z375⟩,⟨(R Z1176 u88 88),(R Z4686 u124 124),(R Z7490 u88 88),(R Z1176 u88 88)⟩,⟨Z1998,(R Z5285 u84 84),Z1998,Z1998⟩,⟨(R u113 Z2946 113),Z6059,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4046,(R Z6948 u88 88),(R u44 Z580 44)⟩,⟨Z1371,(R Z4868 u102 102),Z7691,Z1371⟩,⟨(R u44 Z2150 44),(R Z5418 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3213,Z6188,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4248 u84 84) u124 124),(R Z7093 u88 88),(R u79 Z744 79)⟩,⟨Z1505,(R (R Z5000 u76 76) u124 124),Z1505,Z1505⟩,⟨Z2344,Z5591,Z2344,Z2344⟩,⟨Z3352,Z6404,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z6454,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R Z4306 u86 86) u124 124),(R Z7174 u88 88),(R u15 Z765 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5040 u76 76) u124 124),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2368,(R Z5720 u102 102),Z2368,Z2368⟩⟩,⟨⟨(R u65 Z232 65),Z3644,Z6648,(R u65 Z232 65)⟩,⟨Z1048,Z4524,Z7292,Z1048⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z5868 u124 124),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z6817,(R u65 Z434 65)⟩,⟨Z1259,(R Z4745 u76 76),(R Z7520 u88 88),Z1259⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z5325 u86 86) u124 124),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R (R Z3012 u114 114) u124 124),Z6099,(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4096 u76 76),Z6992,(R u79 Z660 79)⟩,⟨Z1403,(R Z4916 u76 76),Z7752,Z1403⟩,⟨(R Z2186 u108 108),(R Z5477 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3237 63),Z6231,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z6527,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4356,Z7200,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1628,(R Z5073 u86 86),Z1628,Z1628⟩,⟨Z2397,Z5749,Z2397,Z2397⟩⟩,⟨⟨(R Z294 u86 86),Z3684,Z6715,(R Z294 u86 86)⟩,⟨Z1085,(R Z4600 u102 102),Z7345,Z1085⟩,⟨Z1925,(R Z5215 u84 84),Z1925,Z1925⟩,⟨(R Z2775 u56 56),Z5996,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z476,Z3883,Z6901,Z476⟩,⟨Z1295,(R Z4778 u84 84),(R Z7546 u88 88),Z1295⟩,⟨Z2105,(R (R Z5361 u86 86) u124 124),Z2105,Z2105⟩,⟨(R u63 Z3125 63),Z6130,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z706,Z4142,Z7036,Z706⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u44 Z2243 44),(R Z5508 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3259 127),Z6311,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,Z6556,(R u1 Z92 1)⟩,⟨Z925,(R Z4406 u90 90),Z7223,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5097,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2494,(R Z5810 u102 102),Z2494,Z2494⟩⟩,⟨⟨(R u79 Z340 79),Z3737,Z6747,(R u79 Z340 79)⟩,⟨Z1102,(R Z4644 u124 124),Z7432,Z1102⟩,⟨Z1941,(R (R Z5256 u84 84) u124 124),Z1941,Z1941⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6035,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z512,Z4008,Z6921,Z512⟩,⟨Z1311,Z4809,Z7641,Z1311⟩,⟨(R u44 Z2137 44),(R Z5399 u86 86),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3194,Z6163,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4204 u84 84),Z7069,(R u15 Z726 15)⟩,⟨Z1491,(R (R Z4966 u76 76) u90 90),Z1491,Z1491⟩,⟨Z2318,(R (R Z5558 u90 90) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3300 127),(R Z6363 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3596,Z6600,(R Z163 u36 36)⟩,⟨Z973,Z4468,Z7250,Z973⟩,⟨(R Z1788 u36 36),(R Z5157 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2538 113),Z5834,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z379,Z3764,Z6768,Z379⟩,⟨Z1181,Z4696,(R Z7497 u88 88),Z1181⟩,⟨Z2006,(R Z5292 u84 84),Z2006,Z2006⟩,⟨(R u113 Z2955 113),Z6067,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,(R (R Z4056 u76 76) u84 84),(R Z6955 u88 88),Z618⟩,⟨Z1381,(R (R Z4874 u102 102) u124 124),Z7703,Z1381⟩,⟨Z2154,(R Z5427 u90 90),Z2154,Z2154⟩,⟨Z3217,Z6195,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4258 u86 86) u90 90),Z7106,(R u79 Z748 79)⟩,⟨Z1509,(R (R Z5010 u76 76) u124 124),Z1509,Z1509⟩,⟨Z2350,(R Z5618 u102 102),Z2350,Z2350⟩,⟨Z3375,Z6411,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,Z6423,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4272 u86 86),Z7127,(R u79 Z753 79)⟩,⟨Z1514,(R (R Z5025 u76 76) u102 102),Z1514,Z1514⟩,⟨Z2357,(R Z5654 u102 102),Z2357,Z2357⟩⟩,⟨⟨(R u100 Z174 100),Z3617,Z6616,(R u100 Z174 100)⟩,⟨Z982,Z4486,Z7265,Z982⟩,⟨(R u100 Z1845 100),(R Z5164 u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2548 49),Z5842,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z394,Z3813,Z6782,Z394⟩,⟨Z1188,(R Z4716 u124 124),(R Z7503 u88 88),Z1188⟩,⟨Z2019,(R (R Z5301 u84 84) u124 124),Z2019,Z2019⟩,⟨Z2971,Z6075,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4068 u76 76) u90 90),Z6972,(R u15 Z630 15)⟩,⟨Z1390,(R Z4881 u124 124),Z7711,Z1390⟩,⟨Z2169,Z5447,Z2169,Z2169⟩,⟨Z3222,Z6204,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z6488,(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4318,Z7180,(R u79 Z787 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5049 u76 76) u124 124),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2377,Z5726,Z2377,Z2377⟩⟩,⟨⟨Z249,Z3661,Z6670,Z249⟩,⟨(R Z1072 u86 86),Z4534,(R Z7309 u88 88),(R Z1072 u86 86)⟩,⟨Z1894,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z5958,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z6837,(R u65 Z447 65)⟩,⟨(R Z1282 u90 90),(R Z4751 u84 84),(R Z7527 u88 88),(R Z1282 u90 90)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R (R Z5332 u86 86) u90 90),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3018,Z6108,Z3018,Z3018⟩⟩,⟨⟨Z690,(R Z4108 u76 76),Z6999,Z690⟩,⟨Z1408,(R (R Z4922 u76 76) u84 84),Z7768,Z1408⟩,⟨(R u44 Z2193 44),(R Z5486 u124 124),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3248 127),Z6255,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,Z6536,(R u65 Z63 65)⟩,⟨Z876,(R Z4372 u90 90),(R Z7205 u88 88),Z876⟩,⟨Z1645,(R Z5081 u86 86),Z1645,Z1645⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5794 u102 102) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3697,Z6720,(R (R Z299 u86 86) u102 102)⟩,⟨Z1090,(R (R Z4616 u102 102) u124 124),(R Z7400 u88 88),Z1090⟩,⟨Z1930,(R (R Z5223 u84 84) u90 90),Z1930,Z1930⟩,⟨(R u120 Z2781 120),Z6007,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z483,(R Z3911 u86 86),Z6906,Z483⟩,⟨Z1300,(R (R Z4785 u86 86) u90 90),(R Z7555 u88 88),Z1300⟩,⟨Z2112,(R (R Z5382 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u127 Z3151 127),Z6136,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,Z4158,Z7041,Z712⟩,⟨Z1465,(R (R Z4944 u76 76) u86 86),Z1465,Z1465⟩,⟨(R u44 Z2252 44),(R Z5521 u90 90),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3265 63),Z6334,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z6567,(R u65 Z126 65)⟩,⟨Z939,(R (R Z4416 u90 90) u124 124),Z7236,Z939⟩,⟨(R Z1733 u36 36),(R (R Z5106 u90 90) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2505 u108 108),Z5818,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z349,Z3745,Z6752,Z349⟩,⟨Z1153,Z4658,Z7437,Z1153⟩,⟨Z1946,(R (R Z5266 u84 84) u124 124),Z1946,Z1946⟩,⟨(R u120 (R Z2909 u88 88) 120),(R Z6048 u88 88),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4026,Z6939,(R u79 Z551 79)⟩,⟨Z1362,Z4838,Z7651,Z1362⟩,⟨Z2142,(R Z5407 u86 86),Z2142,Z2142⟩,⟨Z3200,Z6170,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4220 u84 84) u102 102),Z7081,(R u15 Z732 15)⟩,⟨Z1497,(R (R Z4973 u76 76) u90 90),Z1497,Z1497⟩,⟨Z2328,(R (R Z5575 u90 90) u124 124),Z2328,Z2328⟩,⟨Z3323,(R Z6376 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z6436,(R u1 Z12 1)⟩,⟨Z758,(R Z4284 u86 86),Z7136,Z758⟩,⟨Z1518,(R Z5030 u76 76),Z1518,Z1518⟩,⟨Z2361,(R Z5679 u102 102),Z2361,Z2361⟩⟩,⟨⟨(R u1 Z200 1),Z3632,Z6627,(R u1 Z200 1)⟩,⟨(R Z995 u52 52),Z4500,Z7271,(R Z995 u52 52)⟩,⟨(R u100 Z1851 100),Z5168,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2608 49),(R Z5855 u124 124),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3823,(R Z6795 u88 88),(R Z403 u88 88)⟩,⟨Z1196,(R (R Z4734 u76 76) u84 84),(R Z7510 u88 88),Z1196⟩,⟨Z2028,(R Z5309 u84 84),Z2028,Z2028⟩,⟨Z2981,Z6086,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z646 79),(R Z4076 u76 76),Z6982,(R u79 Z646 79)⟩,⟨Z1395,Z4889,Z7732,Z1395⟩,⟨Z2179,Z5456,Z2179,Z2179⟩,⟨Z3226,Z6211,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z6499,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R Z4334 u102 102),(R Z7188 u88 88),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5056 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,Z5731,Z2384,Z2384⟩⟩,⟨⟨Z262,Z3670,Z6696,Z262⟩,⟨Z1078,(R Z4546 u124 124),(R Z7316 u88 88),Z1078⟩,⟨Z1912,(R (R Z5204 u84 84) u86 86),Z1912,Z1912⟩,⟨Z2753,Z5964,Z2753,Z2753⟩⟩,⟨⟨Z455,Z3876,Z6884,Z455⟩,⟨Z1287,(R Z4769 u84 84),(R Z7535 u88 88),Z1287⟩,⟨(R u120 Z2066 120),(R (R (R Z5338 u86 86) u90 90) u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 Z3056 127),Z6118,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,(R Z4122 u84 84),Z7012,Z694⟩,⟨Z1412,(R (R (R Z4928 u76 76) u84 84) u102 102),Z7806,Z1412⟩,⟨Z2230,(R Z5492 u124 124),Z2230,Z2230⟩,⟨(R u127 Z3252 127),Z6290,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,Z6542,(R u65 Z67 65)⟩,⟨Z888,(R (R Z4386 u90 90) u102 102),(R Z7209 u88 88),Z888⟩,⟨(R Z1656 u88 88),(R (R Z5086 u86 86) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5798 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3704,Z6730,(R u15 Z315 15)⟩,⟨Z1094,Z4624,(R Z7404 u88 88),Z1094⟩,⟨Z1934,(R (R Z5228 u84 84) u90 90),Z1934,Z1934⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6026,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z503,(R Z3982 u84 84),Z6910,Z503⟩,⟨Z1304,(R Z4793 u86 86),(R Z7566 u88 88),Z1304⟩,⟨Z2121,(R (R (R Z5388 u86 86) u102 102) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3162 127),Z6146,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,Z4174,Z7046,Z717⟩,⟨Z1471,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1471,Z1471⟩,⟨(R u44 Z2261 44),(R Z5535 u90 90),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3271 63),(R Z6350 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z6576,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4426,Z7240,(R Z964 u84 84)⟩,⟨Z1737,Z5134,Z1737,Z1737⟩,⟨(R u49 Z2515 49),Z5824,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z369,Z3756,Z6758,Z369⟩,⟨Z1168,Z4676,Z7466,Z1168⟩,⟨Z1977,(R (R Z5279 u84 84) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6054,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z569 44),Z4036,Z6945,(R u44 Z569 44)⟩,⟨Z1367,Z4855,Z7677,Z1367⟩,⟨(R u44 Z2147 44),(R (R Z5413 u86 86) u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3209,(R Z6180 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),(R Z4238 u84 84),(R Z7085 u88 88),(R u15 Z741 15)⟩,⟨Z1502,(R (R Z4982 u76 76) u102 102),Z1502,Z1502⟩,⟨Z2339,(R (R Z5582 u90 90) u124 124),Z2339,Z2339⟩,⟨Z3327,(R Z6398 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z6448,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4294 u86 86),Z7169,(R u15 Z762 15)⟩,⟨Z1530,(R Z5035 u76 76),Z1530,Z1530⟩,⟨Z2365,Z5698,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z225 65),Z3639,Z6639,(R u65 Z225 65)⟩,⟨Z1032,(R Z4518 u102 102),Z7277,Z1032⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5178,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2707 49),(R Z5862 u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R Z6802 u88 88),(R u1 Z414 1)⟩,⟨Z1236,(R Z4740 u76 76),(R Z7514 u88 88),Z1236⟩,⟨Z2034,(R (R Z5318 u86 86) u102 102),Z2034,Z2034⟩,⟨Z2989,Z6095,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4088 u76 76) u102 102),Z6986,(R u79 Z657 79)⟩,⟨Z1400,(R (R Z4905 u76 76) u86 86),Z7746,Z1400⟩,⟨(R Z2183 u108 108),(R Z5462 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3232 63),Z6227,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z6512,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4346,Z7193,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5069 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,(R Z5741 u124 124),Z2393,Z2393⟩⟩,⟨⟨Z272,Z3677,Z6712,Z272⟩,⟨Z1082,(R Z4590 u102 102),Z7321,Z1082⟩,⟨(R Z1920 u102 102),(R Z5211 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2772,Z5990,Z2772,Z2772⟩⟩,⟨⟨Z471,Z3880,Z6891,Z471⟩,⟨Z1292,(R (R Z4775 u84 84) u102 102),(R Z7542 u88 88),Z1292⟩,⟨(R u120 Z2076 120),(R (R Z5354 u86 86) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u44 Z3087 44),Z6124,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z702,(R Z4134 u90 90),Z7020,Z702⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z4933 u76 76) u84 84),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2238 u108 108),(R Z5501 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),Z6304,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,Z6547,(R u65 Z71 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4396 u90 90),Z7216,(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,(R Z5803 u102 102),Z2454,Z2454⟩⟩,⟨⟨(R u79 Z331 79),Z3729,Z6735,(R u79 Z331 79)⟩,⟨Z1098,Z4634,Z7411,Z1098⟩,⟨Z1938,(R (R Z5238 u84 84) u102 102),Z1938,Z1938⟩,⟨(R u127 Z2847 127),Z6031,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3998,Z6916,(R (R Z509 u76 76) u90 90)⟩,⟨Z1308,Z4802,Z7589,Z1308⟩,⟨Z2134,(R Z5393 u86 86),Z2134,Z2134⟩,⟨(R u127 Z3166 127),Z6155,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,(R (R Z4190 u84 84) u86 86),Z7052,Z721⟩,⟨Z1481,(R Z4959 u76 76),Z1481,Z1481⟩,⟨Z2300,(R (R Z5554 u90 90) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3294 127),(R Z6359 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z147,Z3591,Z6595,Z147⟩,⟨(R Z969 u115 115),Z4456,Z7246,(R Z969 u115 115)⟩,⟨Z1784,Z5143,Z1784,Z1784⟩,⟨(R u113 Z2535 113),(R Z5830 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z376,Z3761,(R Z6765 u88 88),Z376⟩,⟨(R Z1177 u88 88),(R Z4688 u124 124),(R Z7491 u88 88),(R Z1177 u88 88)⟩,⟨Z2001,(R Z5286 u84 84),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6062,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4048,(R Z6949 u88 88),(R u44 Z581 44)⟩,⟨Z1375,(R Z4869 u102 102),Z7695,Z1375⟩,⟨(R u44 Z2151 44),(R Z5419 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3214,Z6190,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),(R Z4250 u84 84),(R Z7094 u88 88),(R u79 Z745 79)⟩,⟨Z1506,(R (R Z5003 u76 76) u102 102),Z1506,Z1506⟩,⟨Z2345,(R Z5599 u102 102),Z2345,Z2345⟩,⟨Z3353,Z6406,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z6456,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R Z4308 u86 86) u124 124),Z7175,(R u15 Z766 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5042 u76 76),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2369,(R Z5721 u102 102),Z2369,Z2369⟩⟩,⟨⟨(R u65 Z233 65),Z3645,Z6651,(R u65 Z233 65)⟩,⟨Z1063,Z4526,(R Z7293 u88 88),Z1063⟩,⟨Z1873,Z5186,Z1873,Z1873⟩,⟨(R u113 Z2732 113),(R Z5871 u124 124),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z6819,(R u65 Z437 65)⟩,⟨Z1260,(R Z4746 u76 76),(R Z7521 u88 88),Z1260⟩,⟨(R Z2052 u36 36),(R Z5326 u86 86),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6100,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z669,(R Z4098 u76 76),Z6993,Z669⟩,⟨Z1404,(R Z4917 u76 76),Z7755,Z1404⟩,⟨Z2187,(R (R Z5479 u102 102) u124 124),Z2187,Z2187⟩,⟨(R u63 Z3238 63),Z6232,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z6530,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4362 u124 124),Z7201,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1629,(R (R Z5074 u86 86) u90 90),Z1629,Z1629⟩,⟨(R Z2398 u102 102),(R Z5789 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3686,Z6716,(R Z295 u102 102)⟩,⟨Z1086,(R Z4602 u102 102),Z7351,Z1086⟩,⟨Z1926,(R Z5218 u84 84),Z1926,Z1926⟩,⟨(R Z2776 u56 56),Z5999,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z478,Z3884,Z6902,Z478⟩,⟨Z1296,(R Z4780 u84 84),(R Z7548 u88 88),Z1296⟩,⟨Z2107,(R (R Z5364 u86 86) u102 102),Z2107,Z2107⟩,⟨(R u63 Z3126 63),Z6131,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z707,Z4146,Z7037,Z707⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z4939 u76 76) u86 86),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u44 Z2245 44),(R Z5509 u90 90),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3260 127),Z6315,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3551,Z6562,(R u1 Z104 1)⟩,⟨Z926,(R Z4408 u90 90),Z7226,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u108 108),(R (R Z5812 u102 102) u124 124),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z3738,Z6748,(R u79 Z341 79)⟩,⟨Z1129,Z4646,Z7433,Z1129⟩,⟨Z1942,(R (R Z5259 u84 84) u102 102),Z1942,Z1942⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6036,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4014 u102 102),(R Z6932 u88 88),(R u15 Z518 15)⟩,⟨Z1314,(R Z4811 u124 124),Z7644,Z1314⟩,⟨(R u44 Z2138 44),(R (R Z5401 u86 86) u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3195,Z6164,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R Z4206 u84 84),Z7071,(R u15 Z727 15)⟩,⟨Z1493,(R (R Z4968 u76 76) u90 90),Z1493,Z1493⟩,⟨Z2319,(R Z5562 u90 90),Z2319,Z2319⟩,⟨Z3317,(R Z6367 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3613,Z6603,(R Z164 u36 36)⟩,⟨Z975,Z4470,Z7255,Z975⟩,⟨(R Z1789 u36 36),(R Z5158 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2539 113),(R Z5837 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z380,Z3765,Z6769,Z380⟩,⟨Z1183,(R Z4704 u124 124),(R Z7499 u88 88),Z1183⟩,⟨Z2007,(R Z5294 u84 84),Z2007,Z2007⟩,⟨(R u113 Z2956 113),Z6068,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4058 u76 76) u86 86),(R Z6957 u88 88),(R u15 Z619 15)⟩,⟨Z1382,Z4876,Z7704,Z1382⟩,⟨Z2155,(R (R Z5429 u90 90) u124 124),Z2155,Z2155⟩,⟨Z3218,Z6196,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z749 79),(R Z4262 u86 86),Z7116,(R u79 Z749 79)⟩,⟨Z1510,(R (R Z5021 u76 76) u102 102),Z1510,Z1510⟩,⟨Z2351,Z5628,Z2351,Z2351⟩,⟨Z3378,Z6412,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z6428,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z4278 u86 86) u102 102),Z7129,(R u79 Z754 79)⟩,⟨Z1515,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1515,Z1515⟩,⟨Z2358,Z5655,Z2358,Z2358⟩⟩,⟨⟨(R u100 Z180 100),Z3618,Z6622,(R u100 Z180 100)⟩,⟨Z984,Z4490,Z7266,Z984⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5165,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2549 49),Z5843,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3814,Z6786,(R Z400 u88 88)⟩,⟨Z1190,Z4718,(R Z7504 u88 88),Z1190⟩,⟨Z2024,(R Z5302 u84 84),Z2024,Z2024⟩,⟨Z2972,Z6076,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z631 15),(R Z4070 u76 76),Z6974,(R u15 Z631 15)⟩,⟨Z1392,Z4882,Z7716,Z1392⟩,⟨Z2170,Z5450,Z2170,Z2170⟩,⟨Z3223,Z6207,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z6492,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4322,Z7181,(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2378,Z5727,Z2378,Z2378⟩⟩,⟨⟨Z250,Z3663,Z6671,Z250⟩,⟨(R Z1074 u86 86),Z4536,(R Z7310 u88 88),(R Z1074 u86 86)⟩,⟨Z1896,(R (R Z5197 u84 84) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z5959,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z6838,(R u65 Z449 65)⟩,⟨(R Z1283 u90 90),(R Z4752 u86 86),(R Z7529 u88 88),(R Z1283 u90 90)⟩,⟨(R u100 Z2063 100),(R (R Z5333 u86 86) u90 90),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3024 63),Z6110,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z691,(R (R Z4114 u76 76) u124 124),Z7000,Z691⟩,⟨Z1409,(R (R (R Z4923 u76 76) u84 84) u90 90),Z7797,Z1409⟩,⟨(R u44 Z2197 44),Z5488,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3249 127),Z6260,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,Z6538,(R u65 Z64 65)⟩,⟨Z877,(R Z4374 u90 90),(R Z7206 u88 88),Z877⟩,⟨(R Z1653 u88 88),(R Z5082 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z300,Z3699,Z6721,Z300⟩,⟨Z1091,(R Z4618 u102 102),(R Z7401 u88 88),Z1091⟩,⟨Z1931,(R (R Z5224 u84 84) u90 90),Z1931,Z1931⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6015,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z484,(R Z3974 u76 76),Z6907,Z484⟩,⟨Z1301,(R Z4788 u86 86),(R Z7556 u88 88),Z1301⟩,⟨Z2113,(R (R Z5383 u86 86) u102 102),Z2113,Z2113⟩,⟨(R u127 Z3152 127),Z6138,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,Z4164,Z7042,Z714⟩,⟨Z1468,(R (R Z4945 u76 76) u86 86),Z1468,Z1468⟩,⟨(R u44 Z2254 44),(R Z5525 u90 90),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3267 63),Z6336,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z6568,(R u65 Z127 65)⟩,⟨Z940,(R Z4418 u90 90),Z7237,Z940⟩,⟨(R Z1734 u36 36),(R (R Z5113 u90 90) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2509 49),Z5819,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z353,Z3746,Z6753,Z353⟩,⟨Z1154,Z4660,Z7440,Z1154⟩,⟨Z1948,(R Z5267 u84 84),Z1948,Z1948⟩,⟨Z2912,Z6050,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z4028,Z6940,(R u79 Z555 79)⟩,⟨Z1363,(R Z4850 u102 102),Z7660,Z1363⟩,⟨Z2144,(R Z5408 u86 86),Z2144,Z2144⟩,⟨Z3201,Z6172,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R Z4224 u84 84),(R Z7082 u88 88),(R u15 Z734 15)⟩,⟨Z1499,(R (R Z4975 u76 76) u90 90),Z1499,Z1499⟩,⟨Z2329,(R Z5577 u90 90),Z2329,Z2329⟩,⟨Z3324,(R Z6388 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z6442,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4286 u86 86),Z7157,(R u15 Z759 15)⟩,⟨Z1519,(R Z5031 u76 76),Z1519,Z1519⟩,⟨Z2362,Z5683,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z201 1),Z3633,Z6628,(R u1 Z201 1)⟩,⟨Z1023,(R Z4506 u124 124),Z7272,Z1023⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5170 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,(R Z6796 u88 88),(R Z404 u88 88)⟩,⟨Z1199,(R (R Z4735 u76 76) u86 86),(R Z7511 u88 88),Z1199⟩,⟨Z2029,(R (R Z5312 u84 84) u124 124),Z2029,Z2029⟩,⟨Z2982,Z6087,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z647 79),(R Z4078 u76 76),Z6983,(R u79 Z647 79)⟩,⟨Z1397,Z4890,Z7740,Z1397⟩,⟨Z2180,Z5457,Z2180,Z2180⟩,⟨Z3227,Z6212,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z6500,(R u1 Z36 1)⟩,⟨Z811,Z4338,Z7190,Z811⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5057 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2386,Z5732,Z2386,Z2386⟩⟩,⟨⟨Z263,Z3671,Z6699,Z263⟩,⟨Z1079,(R Z4548 u124 124),(R Z7318 u88 88),Z1079⟩,⟨Z1917,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1917,Z1917⟩,⟨Z2762,(R Z5974 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z459,Z3877,(R Z6887 u88 88),Z459⟩,⟨Z1289,(R (R Z4770 u84 84) u90 90),(R Z7537 u88 88),Z1289⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5345 u86 86),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u127 Z3057 127),Z6120,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z695,(R Z4124 u84 84),Z7014,Z695⟩,⟨Z1413,(R (R Z4929 u76 76) u84 84),Z7807,Z1413⟩,⟨Z2231,Z5495,Z2231,Z2231⟩,⟨(R u127 Z3253 127),Z6292,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z6543,(R u65 Z68 65)⟩,⟨Z889,(R (R Z4388 u90 90) u102 102),(R Z7211 u88 88),Z889⟩,⟨(R Z1657 u88 88),(R Z5087 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5800 u102 102) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3706,Z6731,(R u15 Z318 15)⟩,⟨Z1095,Z4626,(R Z7407 u88 88),Z1095⟩,⟨Z1935,(R (R Z5230 u84 84) u90 90),Z1935,Z1935⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6027,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z3986 u86 86),Z6911,(R (R Z506 u76 76) u90 90)⟩,⟨Z1305,(R Z4795 u86 86),Z7580,Z1305⟩,⟨Z2130,(R (R Z5389 u86 86) u102 102),Z2130,Z2130⟩,⟨(R u127 Z3163 127),Z6147,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,Z4176,Z7047,Z718⟩,⟨Z1478,(R Z4955 u76 76),Z1478,Z1478⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5540 u90 90) u124 124),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3274 63),(R Z6352 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z6579,Z139⟩,⟨(R (R Z965 u84 84) u115 115),Z4428,Z7241,(R (R Z965 u84 84) u115 115)⟩,⟨(R u100 Z1753 100),Z5137,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2518 49),(R Z5826 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z372,Z3758,Z6760,Z372⟩,⟨Z1171,Z4678,Z7472,Z1171⟩,⟨Z1978,(R (R Z5281 u84 84) u102 102),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z6056,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4042 u124 124),(R Z6946 u88 88),(R u44 Z574 44)⟩,⟨Z1369,(R Z4857 u124 124),Z7688,Z1369⟩,⟨(R u44 Z2148 44),(R Z5414 u86 86),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3211,Z6184,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),(R Z4240 u84 84),(R Z7088 u88 88),(R u79 Z742 79)⟩,⟨Z1503,(R (R Z4989 u76 76) u124 124),Z1503,Z1503⟩,⟨Z2342,(R Z5583 u90 90),Z2342,Z2342⟩,⟨Z3328,(R Z6399 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z6450,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R Z4298 u86 86),Z7172,(R u15 Z763 15)⟩,⟨Z1536,(R Z5036 u76 76),Z1536,Z1536⟩,⟨Z2366,(R Z5717 u102 102),Z2366,Z2366⟩⟩,⟨⟨(R u65 Z226 65),Z3641,Z6640,(R u65 Z226 65)⟩,⟨Z1037,(R Z4520 u102 102),Z7288,Z1037⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5179,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u49 Z2719 49),(R Z5864 u124 124),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R Z6804 u88 88),(R u1 Z415 1)⟩,⟨Z1247,(R (R Z4742 u76 76) u102 102),(R Z7515 u88 88),Z1247⟩,⟨Z2039,(R Z5320 u86 86),Z2039,Z2039⟩,⟨Z2990,Z6096,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z658 79),(R Z4090 u76 76),Z6990,(R u79 Z658 79)⟩,⟨Z1401,(R (R Z4912 u76 76) u102 102),Z7747,Z1401⟩,⟨(R Z2184 u108 108),Z5463,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3234 63),Z6228,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z6519,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4350,Z7194,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1606,(R (R Z5071 u84 84) u124 124),Z1606,Z1606⟩,⟨(R Z2395 u102 102),Z5743,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z275,Z3680,Z6713,Z275⟩,⟨Z1083,(R Z4594 u102 102),Z7342,Z1083⟩,⟨(R Z1922 u102 102),(R (R Z5213 u84 84) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2773,Z5991,Z2773,Z2773⟩⟩,⟨⟨Z472,Z3881,Z6893,Z472⟩,⟨Z1293,(R Z4776 u84 84),(R Z7544 u88 88),Z1293⟩,⟨Z2083,(R Z5356 u86 86),Z2083,Z2083⟩,⟨(R Z3093 u52 52),Z6126,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z703,Z4138,Z7026,Z703⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2240 u108 108),(R Z5504 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),Z6307,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z6554,Z88⟩,⟨Z917,(R Z4400 u90 90),Z7219,Z917⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5094,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2465 44),(R (R Z5805 u102 102) u124 124),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u79 Z334 79),Z3733,Z6741,(R u79 Z334 79)⟩,⟨Z1100,Z4636,Z7412,Z1100⟩,⟨Z1939,(R (R Z5245 u84 84) u124 124),Z1939,Z1939⟩,⟨(R u127 Z2852 127),Z6032,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4002,Z6917,(R Z510 u90 90)⟩,⟨Z1309,(R Z4804 u102 102),Z7611,Z1309⟩,⟨Z2135,(R (R Z5395 u86 86) u124 124),Z2135,Z2135⟩,⟨Z3175,Z6156,Z3175,Z3175⟩⟩,⟨⟨Z722,(R (R Z4192 u84 84) u86 86),(R Z7054 u88 88),Z722⟩,⟨Z1482,(R Z4962 u76 76),Z1482,Z1482⟩,⟨Z2303,(R (R Z5555 u90 90) u102 102),Z2303,Z2303⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6360 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3593,Z6596,Z152⟩,⟨Z971,(R Z4464 u124 124),Z7247,Z971⟩,⟨(R Z1786 u36 36),Z5144,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2536 113),Z5831,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z377,Z3762,Z6766,Z377⟩,⟨(R Z1179 u88 88),Z4692,(R Z7492 u88 88),(R Z1179 u88 88)⟩,⟨Z2002,(R Z5288 u84 84),Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6063,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4052 u76 76),(R Z6951 u88 88),(R u44 Z585 44)⟩,⟨Z1376,(R Z4870 u102 102),Z7696,Z1376⟩,⟨(R u44 Z2152 44),(R Z5420 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3215,Z6192,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),(R Z4252 u84 84),Z7096,(R u79 Z746 79)⟩,⟨Z1507,(R Z5004 u76 76),Z1507,Z1507⟩,⟨Z2347,(R Z5606 u124 124),Z2347,Z2347⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6464,(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R Z4310 u86 86),Z7176,(R u15 Z767 15)⟩,⟨(R Z1549 u90 90),(R Z5043 u76 76),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2370,(R (R Z5723 u102 102) u124 124),Z2370,Z2370⟩⟩,⟨⟨(R u65 Z237 65),Z3647,Z6659,(R u65 Z237 65)⟩,⟨Z1064,Z4528,Z7296,Z1064⟩,⟨Z1886,(R Z5188 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z5911,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z6821,(R u65 Z440 65)⟩,⟨Z1273,(R Z4747 u76 76),(R Z7523 u88 88),Z1273⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5328 u86 86) u90 90),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R (R Z3015 u90 90) u114 114) u124 124),Z6102,(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z3015 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z671,(R Z4100 u76 76),Z6994,Z671⟩,⟨Z1405,(R (R Z4919 u76 76) u124 124),Z7758,Z1405⟩,⟨(R Z2188 u108 108),Z5481,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6238 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z6532,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4364 u124 124),(R Z7202 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1630,(R Z5077 u86 86),Z1630,Z1630⟩,⟨(R Z2399 u102 102),(R Z5790 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3688,(R Z6717 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1087,(R Z4606 u102 102),Z7354,Z1087⟩,⟨Z1927,(R (R Z5220 u84 84) u124 124),Z1927,Z1927⟩,⟨(R Z2777 u56 56),Z6000,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z480,Z3885,(R Z6903 u88 88),Z480⟩,⟨Z1297,(R (R Z4782 u84 84) u124 124),(R Z7550 u88 88),Z1297⟩,⟨Z2108,(R Z5369 u86 86),Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z6132,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4148,Z7038,Z708⟩,⟨Z1447,(R (R Z4940 u76 76) u86 86),Z1447,Z1447⟩,⟨(R u44 Z2246 44),(R Z5510 u90 90),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3261 127),Z6316,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z6563,(R u65 Z115 65)⟩,⟨Z934,(R (R Z4413 u90 90) u124 124),Z7227,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5100 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u108 108),(R Z5813 u102 102),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z3739,Z6749,(R u79 Z343 79)⟩,⟨Z1130,Z4648,Z7434,Z1130⟩,⟨Z1943,(R Z5260 u84 84),Z1943,Z1943⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6042,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4018,Z6934,(R u15 Z519 15)⟩,⟨Z1341,(R Z4815 u90 90),Z7645,Z1341⟩,⟨(R u44 Z2139 44),(R Z5402 u86 86),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3196,Z6166,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),(R Z4208 u84 84),Z7074,(R u15 Z728 15)⟩,⟨Z1494,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1494,Z1494⟩,⟨Z2321,(R (R Z5564 u90 90) u124 124),Z2321,Z2321⟩,⟨Z3318,(R Z6372 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3614,Z6604,(R Z165 u36 36)⟩,⟨Z976,Z4472,Z7257,Z976⟩,⟨(R u100 Z1796 100),(R Z5160 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z5838,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩⟩,⟨⟨Z383,Z3773,Z6772,Z383⟩,⟨Z1184,Z4706,(R Z7500 u88 88),Z1184⟩,⟨Z2010,(R (R Z5296 u84 84) u124 124),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6070,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4060 u76 76) u86 86),(R Z6958 u88 88),(R u15 Z620 15)⟩,⟨Z1387,Z4877,Z7705,Z1387⟩,⟨Z2156,(R Z5430 u90 90),Z2156,Z2156⟩,⟨Z3219,Z6199,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),(R Z4264 u86 86),Z7119,(R u79 Z750 79)⟩,⟨Z1511,(R (R Z5022 u76 76) u102 102),Z1511,Z1511⟩,⟨Z2352,(R Z5630 u124 124),Z2352,Z2352⟩,⟨Z3380,Z6415,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,Z6434,(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R (R Z4280 u86 86) u102 102),Z7131,(R u79 Z755 79)⟩,⟨Z1516,(R (R Z5028 u76 76) u102 102),Z1516,Z1516⟩,⟨Z2359,Z5659,Z2359,Z2359⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3619,Z6623,(R (R Z188 u76 76) u84 84)⟩,⟨Z987,Z4494,Z7268,Z987⟩,⟨(R u100 Z1848 100),Z5166,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2550 49),(R Z5848 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z401,Z3816,(R Z6793 u88 88),Z401⟩,⟨Z1193,Z4720,(R Z7505 u88 88),Z1193⟩,⟨Z2025,(R Z5303 u84 84),Z2025,Z2025⟩,⟨Z2977,Z6078,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z634 15),(R Z4072 u76 76),Z6975,(R u15 Z634 15)⟩,⟨Z1393,Z4883,Z7721,Z1393⟩,⟨Z2171,(R Z5452 u124 124),Z2171,Z2171⟩,⟨Z3224,Z6208,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z6494,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4326,Z7184,(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5052 u76 76) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2380,Z5728,Z2380,Z2380⟩⟩,⟨⟨Z256,Z3665,Z6672,Z256⟩,⟨Z1075,Z4538,(R Z7312 u88 88),Z1075⟩,⟨Z1897,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z5960,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z6840,(R u65 Z450 65)⟩,⟨(R Z1285 u90 90),(R Z4759 u102 102),(R Z7530 u88 88),(R Z1285 u90 90)⟩,⟨(R u120 Z2064 120),(R (R Z5334 u86 86) u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u63 Z3025 63),(R Z6114 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z692,(R (R Z4116 u76 76) u124 124),Z7009,Z692⟩,⟨Z1410,(R (R Z4924 u76 76) u84 84),Z7799,Z1410⟩,⟨(R u44 Z2198 44),Z5489,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3250 127),Z6280,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,Z6539,(R u65 Z65 65)⟩,⟨Z878,(R Z4378 u90 90),(R Z7207 u88 88),Z878⟩,⟨(R Z1654 u88 88),(R Z5083 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3701,Z6727,(R u15 Z308 15)⟩,⟨Z1092,(R Z4620 u102 102),(R Z7402 u88 88),Z1092⟩,⟨Z1932,(R (R (R Z5226 u84 84) u90 90) u102 102),Z1932,Z1932⟩,⟨Z2806,Z6016,Z2806,Z2806⟩⟩,⟨⟨Z485,(R Z3976 u76 76),Z6908,Z485⟩,⟨Z1302,(R (R Z4790 u86 86) u102 102),(R Z7562 u88 88),Z1302⟩,⟨Z2115,(R (R Z5384 u86 86) u102 102),Z2115,Z2115⟩,⟨(R u127 Z3153 127),Z6139,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,Z4168,Z7043,Z715⟩,⟨Z1469,(R (R Z4946 u76 76) u86 86),Z1469,Z1469⟩,⟨(R u44 Z2255 44),(R (R Z5530 u90 90) u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3268 63),Z6343,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z6571,(R u65 Z128 65)⟩,⟨Z941,(R Z4420 u90 90),Z7238,Z941⟩,⟨(R Z1735 u36 36),(R Z5114 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2510 49),Z5822,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z365,Z3747,Z6754,Z365⟩,⟨Z1155,(R Z4668 u124 124),Z7442,Z1155⟩,⟨Z1949,(R (R Z5277 u84 84) u102 102),Z1949,Z1949⟩,⟨(R u49 Z2920 49),Z6051,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4030,Z6942,(R u79 Z556 79)⟩,⟨Z1364,Z4851,Z7665,Z1364⟩,⟨Z2145,(R (R Z5410 u86 86) u124 124),Z2145,Z2145⟩,⟨Z3202,Z6174,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),(R Z4232 u84 84),(R Z7083 u88 88),(R u15 Z735 15)⟩,⟨Z1500,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1500,Z1500⟩,⟨Z2330,(R (R Z5579 u90 90) u124 124),Z2330,Z2330⟩,⟨Z3325,(R Z6394 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z6446,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4290 u86 86),Z7159,(R u15 Z760 15)⟩,⟨Z1520,(R Z5032 u76 76),Z1520,Z1520⟩,⟨Z2363,Z5688,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z213 1),Z3635,Z6631,(R u1 Z213 1)⟩,⟨Z1025,(R Z4508 u124 124),Z7274,Z1025⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5172,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2700,(R Z5858 u124 124),Z2700,Z2700⟩⟩,⟨⟨(R Z405 u88 88),Z3842,(R Z6798 u88 88),(R Z405 u88 88)⟩,⟨(R Z1207 u56 56),(R Z4736 u76 76),(R Z7512 u88 88),(R Z1207 u56 56)⟩,⟨Z2030,(R (R Z5313 u86 86) u90 90),Z2030,Z2030⟩,⟨Z2983,Z6088,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z648 79),(R Z4080 u76 76),Z6984,(R u79 Z648 79)⟩,⟨Z1398,(R Z4892 u124 124),Z7741,Z1398⟩,⟨Z2181,Z5459,Z2181,Z2181⟩,⟨Z3228,Z6218,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z6507,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4342,Z7191,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5062 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2387,Z5734,Z2387,Z2387⟩⟩,⟨⟨Z267,Z3672,Z6700,Z267⟩,⟨Z1080,Z4550,(R Z7319 u88 88),Z1080⟩,⟨(R Z1918 u102 102),(R (R Z5207 u84 84) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2763,(R Z5975 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z460,Z3878,Z6889,Z460⟩,⟨Z1290,(R Z4771 u84 84),(R Z7538 u88 88),Z1290⟩,⟨(R u100 Z2074 100),(R Z5348 u86 86),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3063 127),Z6122,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z696,(R Z4126 u86 86),Z7015,Z696⟩,⟨Z1414,(R (R Z4930 u76 76) u84 84),Z7813,Z1414⟩,⟨(R Z2236 u108 108),(R Z5497 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),(R Z6294 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,Z6544,(R u65 Z69 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R Z4390 u90 90),(R Z7213 u88 88),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1659,(R Z5088 u90 90),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3725,Z6732,(R u15 Z320 15)⟩,⟨Z1096,Z4628,(R Z7409 u88 88),Z1096⟩,⟨Z1936,(R (R Z5231 u84 84) u90 90),Z1936,Z1936⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6028,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3990,Z6913,(R Z507 u76 76)⟩,⟨Z1306,(R (R Z4797 u86 86) u124 124),Z7586,Z1306⟩,⟨Z2131,(R Z5391 u86 86),Z2131,Z2131⟩,⟨(R u127 Z3164 127),Z6148,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4184 u124 124),Z7049,Z719⟩,⟨Z1479,(R (R Z4957 u76 76) u102 102),Z1479,Z1479⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5541 u90 90),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6354 u88 88),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z6587,Z141⟩,⟨(R (R Z966 u84 84) u115 115),Z4444,Z7242,(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5139 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2524 49),Z5827,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z374,Z3759,Z6762,Z374⟩,⟨Z1174,Z4680,(R Z7489 u88 88),Z1174⟩,⟨Z1989,(R (R (R Z5283 u84 84) u102 102) u124 124),Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6058,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,(R Z4044 u124 124),(R Z6947 u88 88),Z579⟩,⟨Z1370,Z4858,Z7689,Z1370⟩,⟨(R u44 Z2149 44),(R (R Z5417 u86 86) u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3212,Z6186,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4246 u84 84) u124 124),(R Z7091 u88 88),(R u79 Z743 79)⟩,⟨Z1504,(R (R Z4993 u76 76) u102 102),Z1504,Z1504⟩,⟨Z2343,(R (R Z5586 u90 90) u124 124),Z2343,Z2343⟩,⟨Z3351,Z6402,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z6452,(R u65 Z23 65)⟩,⟨(R u15 Z764 15),(R Z4300 u86 86),Z7173,(R u15 Z764 15)⟩,⟨Z1542,(R Z5038 u76 76),Z1542,Z1542⟩,⟨Z2367,(R Z5719 u102 102),Z2367,Z2367⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z6647,(R u65 Z227 65)⟩,⟨Z1038,Z4522,Z7289,Z1038⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5181 u124 124),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2727 113),Z5865,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R Z6805 u88 88),(R u1 Z426 1)⟩,⟨Z1248,(R Z4743 u76 76),(R Z7518 u88 88),Z1248⟩,⟨Z2045,(R Z5323 u86 86),Z2045,Z2045⟩,⟨Z2997,Z6098,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z659 79),(R Z4092 u76 76),Z6991,(R u79 Z659 79)⟩,⟨Z1402,(R Z4913 u76 76),Z7750,Z1402⟩,⟨(R Z2185 u108 108),(R Z5474 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3235 63),Z6230,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z6520,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4354,Z7195,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1627,(R Z5072 u84 84),Z1627,Z1627⟩,⟨(R Z2396 u102 102),Z5746,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z284,Z3682,Z6714,Z284⟩,⟨Z1084,(R Z4596 u102 102),Z7344,Z1084⟩,⟨Z1923,(R Z5214 u84 84),Z1923,Z1923⟩,⟨(R Z2774 u56 56),Z5995,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z475,Z3882,Z6899,Z475⟩,⟨Z1294,(R Z4777 u84 84),(R Z7545 u88 88),Z1294⟩,⟨Z2104,(R Z5359 u86 86),Z2104,Z2104⟩,⟨Z3124,Z6128,Z3124,Z3124⟩⟩,⟨⟨Z705,Z4140,Z7032,Z705⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z4937 u76 76) u86 86),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2241,Z5505,Z2241,Z2241⟩,⟨(R u127 Z3258 127),Z6310,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z6555,(R u1 Z91 1)⟩,⟨Z922,(R Z4402 u90 90),Z7220,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5095,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R Z5807 u102 102),Z2478,Z2478⟩⟩,⟨⟨(R u79 Z335 79),Z3735,Z6746,(R u79 Z335 79)⟩,⟨Z1101,(R Z4642 u124 124),Z7423,Z1101⟩,⟨Z1940,(R Z5254 u84 84),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6034,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4006,Z6920,(R (R Z511 u76 76) u90 90)⟩,⟨Z1310,Z4806,Z7617,Z1310⟩,⟨Z2136,(R Z5398 u86 86),Z2136,Z2136⟩,⟨Z3177,Z6162,Z3177,Z3177⟩⟩,⟨⟨Z723,(R Z4194 u84 84),Z7057,Z723⟩,⟨Z1490,(R (R Z4964 u76 76) u124 124),Z1490,Z1490⟩,⟨Z2317,(R (R (R Z5557 u90 90) u102 102) u124 124),Z2317,Z2317⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6362 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3594,Z6599,Z158⟩,⟨Z972,Z4466,Z7249,Z972⟩,⟨(R Z1787 u36 36),Z5147,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2537 113),(R Z5833 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z378,Z3763,Z6767,Z378⟩,⟨(R Z1180 u88 88),Z4694,(R Z7494 u88 88),(R Z1180 u88 88)⟩,⟨Z2004,(R (R Z5290 u84 84) u124 124),Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6064,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z586,(R (R Z4054 u76 76) u84 84),(R Z6952 u88 88),Z586⟩,⟨Z1377,(R Z4872 u102 102),Z7697,Z1377⟩,⟨Z2153,(R Z5424 u90 90),Z2153,Z2153⟩,⟨Z3216,Z6194,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),(R Z4254 u86 86),Z7100,(R u79 Z747 79)⟩,⟨Z1508,(R Z5006 u76 76),Z1508,Z1508⟩,⟨Z2348,Z5607,Z2348,Z2348⟩,⟨Z3359,Z6410,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z6467,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R Z4312 u86 86),Z7177,(R u15 Z768 15)⟩,⟨(R Z1550 u86 86),(R (R Z5045 u76 76) u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2371,(R Z5724 u102 102),Z2371,Z2371⟩⟩,⟨⟨(R u65 Z239 65),Z3649,Z6660,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),Z4530,(R Z7307 u88 88),(R Z1070 u86 86)⟩,⟨Z1892,Z5189,Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z5951,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,Z6822,(R u65 Z441 65)⟩,⟨Z1274,(R (R Z4749 u76 76) u124 124),(R Z7524 u88 88),Z1274⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z5329 u86 86) u90 90),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6104,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z688,(R Z4104 u76 76),Z6995,Z688⟩,⟨Z1406,(R Z4920 u76 76),Z7764,Z1406⟩,⟨Z2189,Z5483,Z2189,Z2189⟩,⟨(R u63 Z3241 63),Z6242,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,Z6534,(R u1 Z45 1)⟩,⟨Z864,Z4366,(R Z7203 u88 88),Z864⟩,⟨Z1631,(R (R Z5079 u86 86) u102 102),Z1631,Z1631⟩,⟨(R Z2400 u102 102),(R Z5791 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3690,Z6718,(R (R Z297 u86 86) u102 102)⟩,⟨Z1088,(R Z4608 u102 102),(R Z7398 u88 88),Z1088⟩,⟨Z1928,(R Z5221 u84 84),Z1928,Z1928⟩,⟨Z2778,Z6003,Z2778,Z2778⟩⟩,⟨⟨Z481,Z3886,Z6904,Z481⟩,⟨Z1298,(R Z4783 u84 84),(R Z7551 u88 88),Z1298⟩,⟨Z2109,(R (R Z5371 u86 86) u124 124),Z2109,Z2109⟩,⟨(R u63 Z3128 63),Z6134,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R Z4154 u102 102),(R Z7039 u88 88),Z710⟩,⟨Z1452,(R (R Z4941 u76 76) u86 86),Z1452,Z1452⟩,⟨(R u44 Z2248 44),(R Z5514 u90 90),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3262 127),Z6323,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,Z6564,(R u65 Z116 65)⟩,⟨Z935,(R (R Z4414 u90 90) u124 124),Z7231,Z935⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5103 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z5816 u102 102) u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z3741,(R Z6750 u88 88),(R u79 Z344 79)⟩,⟨Z1141,Z4652,Z7435,Z1141⟩,⟨Z1944,(R Z5262 u84 84),Z1944,Z1944⟩,⟨(R u120 Z2899 120),Z6043,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4022,Z6935,(R u15 Z531 15)⟩,⟨Z1343,(R Z4822 u90 90),Z7646,Z1343⟩,⟨(R u44 Z2140 44),(R Z5404 u86 86),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3197,Z6167,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),(R Z4210 u84 84),Z7078,(R u15 Z730 15)⟩,⟨Z1495,(R (R Z4971 u76 76) u90 90),Z1495,Z1495⟩,⟨Z2326,(R (R Z5570 u90 90) u124 124),Z2326,Z2326⟩,⟨Z3320,(R Z6374 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3615,Z6607,(R Z166 u36 36)⟩,⟨Z978,(R Z4478 u102 102),Z7258,Z978⟩,⟨(R u100 Z1798 100),(R Z5161 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2546 49),Z5839,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z390,Z3774,Z6775,Z390⟩,⟨Z1185,Z4708,(R Z7501 u88 88),Z1185⟩,⟨Z2015,(R Z5298 u84 84),Z2015,Z2015⟩,⟨Z2961,Z6071,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),(R Z4062 u76 76),Z6960,(R u15 Z621 15)⟩,⟨Z1388,Z4878,Z7706,Z1388⟩,⟨Z2167,Z5436,Z2167,Z2167⟩,⟨Z3220,Z6200,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),(R Z4266 u86 86),Z7122,(R u79 Z751 79)⟩,⟨Z1512,(R (R Z5023 u76 76) u102 102),Z1512,Z1512⟩,⟨Z2353,Z5639,Z2353,Z2353⟩,⟨Z3392,Z6416,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35207 ok35207)
