import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s32681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 909830483788398628) (lf 57349)) (node (lf 1466531) (lf 1008916274136809488) (lf 1466531) (lf 1466531)) (node (lf 7584096329) (lf 9150485880549023481910) (lf 7584096329) (lf 7584096329)) (node (lf 136905641320629) (lf 118760074313766) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624270987) (lf 123156241842192) (lf 972870983906426922) (lf 13624270987)) (node (lf 134152566751380) (lf 9150422813661565763608) (lf 134152566751380) (lf 134152566751380)) (node (lf 1117015867454570648) (lf 113257214492736) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9298289549712696230074) (lf 1098986069003329604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733705035423890) (lf 1135009371618508858) (lf 129749620686904) (lf 810733705035423890)) (node (lf 16980091037) (lf 7379535384781250838556) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1135024767532761174) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 76972793561100) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 1135043458626453624) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745223) (lf 100067638640694) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 891817738975625228) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 7305757411287486660628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1062958370958917668) (lf 1335431)) (node (lf 10994520702000933650442) (lf 14362001424) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089988771729391762) (lf 9150593966940080570422) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 882810542271004722) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537246853) (lf 98966986522652) (lf 7969840214434912895026) (lf 10537246853)) (node (lf 104465887019158) (lf 8265042148516679974936) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029675210) (lf 136347495825472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 972892974609006674) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 1008916278633300040) (lf 8117513251714218213436) (lf 12282159251)) (node (lf 581699) (lf 8043681221830785957916) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 981897975981359182) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1098955282677432332) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730829) (lf 900805692213133328) (lf 121508719730829) (lf 121508719730829)) (node (lf 99740291233317385788735498) (lf 138550545711168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 105013292859412) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 9002920916466635718676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3187075) (lf 846774590507466790) (lf 1220741)) (node (lf 25841409253391) (lf 810733705034432536) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 13691732026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 120959097602104) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971784716) (lf 1597486) (lf 945859281344233528) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 123155503644696) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766861) (lf 119860189937736) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872510601273245884) (lf 120959097700444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268893333) (lf 14362894422) (lf 7969939303522319876164) (lf 10268893333)) (node (lf 1026932878649893058) (lf 1008892085954936860) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 16643981424) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1098955282677825548) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 123157382692880) (lf 1319067) (lf 1319067)) (node (lf 112713566560397) (lf 14631207002) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211049) (lf 105015977410596) (lf 7584211049) (lf 7584211049)) (node (lf 3293521) (lf 6979633188) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1253509) (lf 10939293760) (lf 891820483057057830) (lf 1253509)) (node (lf 102816485367955) (lf 963869286505037848) (lf 102816485367955) (lf 102816485367955)) (node (lf 12691900407449987498056) (lf 112163608395840) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200461528) (lf 1098983325056270396) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 1062958370958917688) (lf 14161436819)) (node (lf 35738222026781) (lf 98966516006940) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 9298276015816687157320) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 7748299120674179547148) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 1008923977362178134) (lf 9003074068540780544074) (lf 12550643867)) (node (lf 127008023060679) (lf 1117002666804314158) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 12818571300) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 765693304271880212) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 102262098051088) (lf 2214797329) (lf 2214797329)) (node (lf 5302181903) (lf 9297996782744185028662) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 6980100132) (lf 16577880275) (lf 16577880275)) (node (lf 3342681) (lf 990889780730806308) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 103361072824356) (lf 90119)) (node (lf 1315106069256880132) (lf 113263388508176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1513271053890732104) (lf 112162400763958) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 136905641205941) (lf 129749620613158) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 136352529055760) (lf 8117414162626811232298) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 927825091357048856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 14630469696) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 108858631249990) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237015) (lf 1335360) (lf 7453367414664683094076) (lf 1237015)) (node (lf 516155) (lf 837755300114546716) (lf 516155) (lf 516155)) (node (lf 942187) (lf 123158993436768) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 882782497342275596) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 83567178874896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047159881) (lf 900822192135667770) (lf 7047159881) (lf 7047159881)) (node (lf 16846250155) (lf 945860934504169484) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 8117414150532183326740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3195253) (lf 972892974139195428) (lf 1597579)) (node (lf 15772115115) (lf 16643981328) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587159) (lf 900822184887844922) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 972875382422962226) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 900809546141335580) (lf 9002857882564526833714) (lf 918820095354028164)) (node (lf 35737953558553) (lf 927853683625541656) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 13691846728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 115455701016658) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 1671331) (lf 8707836083671761879100) (lf 14429905047)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1135020364117442638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 7969840193544191967244) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 1008892084880637968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314784459) (lf 963880283500363848) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 882810540257738772) (lf 15906676941) (lf 15906676941)) (node (lf 3293511) (lf 8707836061681529323540) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 108856349229094) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 7379400274593406222360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 927843785336537146) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 134153237332024) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 13691682979) (lf 1062952873400696888) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 8043744270026546003992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890863261) (lf 138551887888456) (lf 123709890863261) (lf 123709890863261)) (node (lf 974943) (lf 129755190755432) (lf 974943) (lf 974943))) (node (node (lf 119307817394325) (lf 15033720928) (lf 9002983993249698086980) (lf 119307817394325)) (node (lf 1026932878448541828) (lf 100067638165550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 981902374027870294) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 846758097832935444) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 900819985864507408) (lf 1269911) (lf 1269911)) (node (lf 130306960629957) (lf 16912908412) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132323242088) (lf 108864469516324) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 93462246801444) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 89620666875920) (lf 1098986069003108390) (lf 1138699)) (node (lf 133603213598867) (lf 1116991673835913240) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709622509769) (lf 1008916274136809536) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 909834883244310596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830546) (lf 100066497790006) (lf 1062960569982206008) (lf 1243008891927830546)) (node (lf 1423172670715281436) (lf 12080873500) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827023) (lf 113263388786766) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 9002677717688710758412) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 119857707090010) (lf 990910672257384536) (lf 12550627467)) (node (lf 127007486173319) (lf 14630469678) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044872) (lf 12818645087) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522863) (lf 9002776801278559600660) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 113254932676624) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 12214337590) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643)) (node (lf 3277149) (lf 103358120001572) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 909834881834975268) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 123158993305616) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512451469747699730) (lf 123157516910646) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135043461982863540) (lf 882810541734133802) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9887580933094851559428) (lf 900809545872900120) (lf 909820590197129258) (lf 9887580933094851559428)) (node (lf 65424767508519) (lf 83570400428056) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 16912449600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 945866978798223434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 119857706909760) (lf 8707746011679214305340) (lf 3691175955)) (node (lf 1564855) (lf 10469507100) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 138552156323952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 846753699786588172) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 10200743952) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270277) (lf 1135009372759359546) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930667) (lf 990896930777956364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3342709) (lf 118754235842596) (lf 1089541)) (node (lf 1548459) (lf 119854284357648) (lf 1548459) (lf 1548459)) (node (lf 103367511432038389123694614) (lf 1008908577555349562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 105015977410616) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 13087506460) (lf 9002920932959310135346) (lf 3154239499)) (node (lf 1405158271937331224) (lf 1117004867975446552) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718605853) (lf 1117004871196672072) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 990910678095855704) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338296188949) (lf 13691543664) (lf 1098981670956892220) (lf 31338296188949)) (node (lf 1459221259681833026) (lf 9298086840443081441308) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047258181) (lf 136353804124246) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 7305793435686459179020) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 123151745138704) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 1135017069340753992) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 990896931314827284) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 1098959680724336660) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9666409167489918418951) (lf 3383707) (lf 882808885621522470) (lf 9666409167489918418951)) (node (lf 63225878470707) (lf 900803493190025240) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287348761) (lf 138550948364346) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 891817742196850748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 12080930928) (lf 945863679390810168) (lf 5570453523)) (node (lf 138001260109995) (lf 9150566928849641881624) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197264028) (lf 8265123239698251857992) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105591) (lf 1099008064269221996) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 917571) (lf 9003074065242245660740) (lf 1269787)) (node (lf 56630687883271) (lf 100059853537326) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 9150593984532266614870) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 945837291111481364) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 1008906378532012048) (lf 1564823) (lf 1564823)) (node (lf 1062970472097464516) (lf 123157382824032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 115461539381284) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 93465468026916) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 102265520603152) (lf 1062968266563715110) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 7600878297068635340824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441666201) (lf 113263388508224) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599019) (lf 972885278027612228) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 102265520652346) (lf 1062964968028782648) (lf 86321931657363)) (node (lf 103916399665309) (lf 98966516400156) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345474265) (lf 14631403610) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 76969572335628) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 123156241973344) (lf 9003074076237361938520) (lf 1286173)) (node (lf 8486466154191170060422) (lf 16912449582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 105012756004876) (lf 8255283307) (lf 8255283307)) (node (lf 3326259) (lf 891794094777892884) (lf 3326259) (lf 3326259))) (node (node (lf 15100813465) (lf 7516717072) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998018190) (lf 1116992771199598646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 12818251814) (lf 68727597867109) (lf 68727597867109)) (node (lf 3375457) (lf 115454224302116) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1062957271447273508) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008919572671741968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410953375891) (lf 8043744286519220420662) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 93465468461098) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094371930116) (lf 1008913529116033048) (lf 972875381952938034) (lf 1206980094371930116)) (node (lf 65424633159703) (lf 7600959361861928157208) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139083) (lf 1117012562409111616) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 111057654505546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 927851487487967304) (lf 9002902924058358759484) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 1116978477548437532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 13825343566) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 945832893065134092) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 1116976278524854288) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328519692063694914) (lf 117659824472128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 1062954524816015372) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227973) (lf 9002893894868871446548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 129749620686884) (lf 2483200005)) (node (lf 1941693) (lf 1117015860944044048) (lf 1941693) (lf 1941693)) (node (lf 135804250415303) (lf 109963645616186) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 115461539381304) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 89620667564060) (lf 9003074055346641010738) (lf 13892706439)) (node (lf 1531963) (lf 9150512885654113337368) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 927851481917931592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 1062968272133914712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 13826023502) (lf 8707755023276515573828) (lf 84628054252200188107210772)) (node (lf 1459221259480481796) (lf 136349911810076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693605) (lf 138553095848026) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 909804097522712588) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 109963242962960) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 981897980544761934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 12818104356) (lf 16040911055) (lf 16040911055)) (node (lf 3178833) (lf 103358119854116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 990895278289027110) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 98966247571480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769417) (lf 1008908578629353530) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477940) (lf 972882535489667132) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161191059) (lf 100066497396790) (lf 1062957271447273528) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 9298275989428408090648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 16913031292) (lf 9002983994349209714758) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 524334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1135026961187209306) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1062930883167944724) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 102258876825616) (lf 2214830105) (lf 2214830105)) (node (lf 8707854107422429315212) (lf 7379535399074901999670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 120959097602084) (lf 16577896691) (lf 16577896691)) (node (lf 3211609) (lf 891810587452260388) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10403029131) (lf 1335312) (lf 6936777505910978658346) (lf 10403029131)) (node (lf 134702322573461) (lf 819738702581776408) (lf 134702322573461) (lf 134702322573461)) (node (lf 136904298930329) (lf 13691125824) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315707) (lf 107759119622212) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339658901) (lf 13087752250) (lf 1098997064119550008) (lf 99516339658901)) (node (lf 139100906021021) (lf 7379517370382741323804) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005191840) (lf 16913105020) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969249) (lf 909804095509135372) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477261) (lf 1135030262339436640) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166964805) (lf 112162401321014) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 105012756152332) (lf 7181262891) (lf 7181262891)) (node (lf 3211577) (lf 990873288056438804) (lf 3211577) (lf 3211577))) (node (node (lf 319523) (lf 927851479636181008) (lf 319523) (lf 319523)) (node (lf 5302198289) (lf 109963377180726) (lf 5302198289) (lf 5302198289)) (node (lf 1675405039932162148) (lf 107758515421222) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3514795) (lf 129749620293668) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 945859281344233508) (lf 90117)) (node (lf 160531180961796) (lf 109958679560208) (lf 160531180961796) (lf 160531180961796)) (node (lf 6510157841) (lf 9298059833138968330294) (lf 6510157841) (lf 6510157841)) (node (lf 139104664576181) (lf 120959097602086) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 123158389325840) (lf 93465468141610) (lf 11476885643)) (node (lf 1098981675319574676) (lf 9297996766251510611992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117012018962432152) (lf 1117005965339246656) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072701) (lf 909835982755938374) (lf 2072701) (lf 2072701))) (node (node (lf 810731505810817156) (lf 1135009369000796218) (lf 134148204068920) (lf 810731505810817156)) (node (lf 1135011022429913244) (lf 7600896313666168111132) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942181) (lf 1008926176989413466) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 1062926485121433612) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569869) (lf 702645106632753168) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286981) (lf 1116992775226589238) (lf 5973286981) (lf 5973286981)) (node (lf 16040943819) (lf 891789698409218060) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 7453331363877431509012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1098987168514752548) (lf 1597575)) (node (lf 10994736874783047434250) (lf 14630469648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 1116992771199991862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798679) (lf 882803389875388466) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 819744752848519196) (lf 8117414167024857743410) (lf 112710479093893)) (node (lf 135252682399922) (lf 900803495874592792) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191345281055680184474) (lf 138546787516480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 990907379560972370) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 1008916280780783688) (lf 945859282820808764) (lf 14429642899)) (node (lf 614467) (lf 8265042150715703230492) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1008919573745631310) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 927827290380009488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416455883) (lf 112163609280584) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 105013292875796) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 9002956945263654748180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3219847) (lf 1098976173398310950) (lf 1613957)) (node (lf 61026049810471) (lf 6715317487938654404632) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 112162669199418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 12818645048) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 100067639058486) (lf 972880879511109688) (lf 1204243)) (node (lf 67623924949035) (lf 10201464856) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733389981) (lf 123158724870216) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 120953259155548) (lf 1056863) (lf 1056863))) (node (node (lf 119307280507029) (lf 14631067738) (lf 8117540277710028996676) (lf 119307280507029)) (node (lf 918844288368394372) (lf 9298167905236374257692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 16912449648) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 12080513040) (lf 1319063) (lf 1319063)) (node (lf 130306960629963) (lf 15033860192) (lf 130306960629963) (lf 130306960629963)) (node (lf 70926084186217) (lf 107756703440932) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342673) (lf 129749620146212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 13691543619) (lf 972885277557686310) (lf 1646725)) (node (lf 133603213615283) (lf 981883685014552600) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900403601495359512) (lf 927851479636181056) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056315) (lf 891820491177246788) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 945866977925742648) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 900818891990171676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 13826097230) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7969660049559096819724) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 117658683834454) (lf 972892975212986450) (lf 14698127515)) (node (lf 118210990497927) (lf 1671214) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044900) (lf 12818571302) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 6936741465019331723284) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 1135009369000722448) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 900819985864589366) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 129749620351012) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 97863514603556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3228009) (lf 1062952873400696868) (lf 155655)) (node (lf 1315106069256880132) (lf 1671184) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1117004869988712502) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 134153237332006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 138549404860432) (lf 7453367404769078444074) (lf 1155085)) (node (lf 31339772796951) (lf 10201071640) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 15033172032) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889492541) (lf 1062958370959122502) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677910023) (lf 548928) (lf 7969876248729490063420) (lf 1677910023)) (node (lf 516151) (lf 9150422815860589019164) (lf 516151) (lf 516151)) (node (lf 876611) (lf 1117015866581385312) (lf 876611) (lf 876611)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 900803493189845008) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 12483723322) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 945832893937762316) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 846758100785922068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3228021) (lf 115455700910116) (lf 1335443)) (node (lf 15771984011) (lf 16912449552) (lf 15771984011) (lf 15771984011)) (node (lf 48934106488855) (lf 927843783054721082) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 990896933328093234) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 112161126055964) (lf 7969876243231931924530) (lf 1171471)) (node (lf 66524816023607) (lf 13691453464) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 981896882375311432) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1062964968028889170) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026202252887867526) (lf 1671363) (lf 9002983988851651575868) (lf 7896026202252887867526)) (node (lf 1663171) (lf 13691486236) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 119861129461846) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 846753702739410956) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 85769423388688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410282221707) (lf 981894682009878600) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980484301) (lf 882786897200971796) (lf 16980484301) (lf 16980484301)) (node (lf 3342663) (lf 9002983966861419020308) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3441021) (lf 118753161838630) (lf 1105927)) (node (lf 11142328850567594819598) (lf 9150287705672744402968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 9298086856935755857978) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 134148203995192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 117659825102934) (lf 1098981670956531768) (lf 5570207763)) (node (lf 103916399648939) (lf 8265105198911463276568) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 8043744296414825070664) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 129749620686943) (lf 909407) (lf 909407))) (node (node (lf 14563877013) (lf 15033983072) (lf 990899677141106756) (lf 14563877013)) (node (lf 1630279) (lf 109963242962990) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 9150566962934502342742) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 882786895388770324) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 112162400288784) (lf 1269903) (lf 1269903)) (node (lf 121509793800333) (lf 981902378591273046) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 108858027065380) (lf 1990771) (lf 1990771)) (node (lf 3293523) (lf 846770192460890148) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006739467) (lf 12080930832) (lf 972886377069330470) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 6863008534118911098904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 109958679560256) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332411) (lf 945863686705791044) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243006692703223812) (lf 107214598438966) (lf 1098989367538040888) (lf 1243006692703223812)) (node (lf 1423205656265465914) (lf 963869286773473308) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843297) (lf 1117005970976735310) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 76968364376076) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1117012565295038554) (lf 9003002018643323879512) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 15033172014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 860268902083624972) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 9002812830075578630164) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 524304) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998051014) (lf 981884780365217846) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 134148203995172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3293533) (lf 107756703383588) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 972885277557686308) (lf 1106053)) (node (lf 56628540137479) (lf 13691125776) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512453668770955282) (lf 12214730806) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1117027414004498612) (lf 891817740988891178) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1206973497100812292) (lf 900827138058944536) (lf 8117540263416377835562) (lf 1206973497100812292)) (node (lf 30239992635415) (lf 1116976278525181976) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 981902372551442496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 972888583004946506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175943) (lf 123156241842240) (lf 7969885255928744820796) (lf 3691175943)) (node (lf 70922862567481) (lf 963856087936139292) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 117661569302606) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 882782497342423052) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 963853888912556048) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746303684) (lf 109963242963008) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429788193594314408036) (lf 990868890211549196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1062968266563715108) (lf 1409392645)) (node (lf 1400973) (lf 1117012562409111568) (lf 1400973) (lf 1400973)) (node (lf 119311441748167) (lf 102262098100282) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 103360468844600) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 963859940924637212) (lf 9002983983354093436978) (lf 3154239495)) (node (lf 1405189058732695606) (lf 113259898847256) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725987057693) (lf 1135019269706186824) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 990910671653404760) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48932092846101) (lf 136353133650040) (lf 9003074060844199149628) (lf 48932092846101)) (node (lf 1459205866317692932) (lf 119857237147676) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047258149) (lf 123159932829786) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 7453367388276404027404) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 100067638165520) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 1671348) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927759) (lf 105013293416468) (lf 7449927759) (lf 7449927759)) (node (lf 3260747) (lf 9003074038853966594068) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1171591) (lf 3408255) (lf 891816085010481190) (lf 1171591)) (node (lf 11289668611578869858322) (lf 112160386957336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526426882121) (lf 8043744288718243676218) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554777) (lf 891816086688284732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 138550546030716) (lf 972885277557686328) (lf 10134659219)) (node (lf 138001260109979) (lf 1008889886931681304) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 981894677446475848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1099008059235991647) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 1597552) (lf 7969903275824812474438) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 112162400288814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1008926170815397978) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 972858889278357524) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 100063074762768) (lf 1564815) (lf 1564815)) (node (lf 990904631520952460) (lf 1135030263480287328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 115455096930340) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 97860293378084) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 10939269136) (lf 1098997064119549990) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 100065759117336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043033) (lf 1671232) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516071190675) (lf 112162669617210) (lf 990910671452045368) (lf 99516071190675)) (node (lf 139100906021045) (lf 1135006072613863452) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 15034056800) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034801) (lf 846753699786424332) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 123158389456992) (lf 1098999263142936668) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 837769598329110582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 860280996711710732) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 909808493555810324) (lf 3359031) (lf 3359031))) (node (node (lf 123156108116120) (lf 136347495432208) (lf 123156108116120) (lf 123156108116120)) (node (lf 8781650092016033906830) (lf 1135007169977516086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 105015977410598) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408225) (lf 118753161838628) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1098986069003108388) (lf 1597573)) (node (lf 1400875) (lf 113257214492688) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 8265123229802647207990) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 97862910672946) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537246859) (lf 107212585173016) (lf 1062947375842525234) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 109961363914776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 123152819290176) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1098989372571549770) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 13422362659) (lf 8117477222917199183932) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 1134992876326354972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 136353267253326) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 972854491232010252) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 98966515712016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175256455500754599946) (lf 123157382692928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 1062926485121916940) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260741) (lf 891794097059708948) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 134148204068900) (lf 4630683653)) (node (lf 1941645) (lf 1135030259721961488) (lf 1941645) (lf 1941645)) (node (lf 119311441649815) (lf 8265042167208377647162) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 118760074313784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113259295359110) (lf 1116999920441557020) (lf 882808885621522488) (lf 113259295359110)) (node (lf 33539064487979) (lf 9298086838244058185752) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977997) (lf 9150512912042392404040) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345000124) (lf 1062968266563772504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573028832560988180) (lf 963883583041880142) (lf 9002902928456405270596) (lf 10330573028832560988180)) (node (lf 125907840344261) (lf 138548935098396) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 15033303136) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8117540246923703418892) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 13691682832) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 1008919578309034062) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 105014769303588) (lf 131407344877774) (lf 131407344877774)) (node (lf 3211601) (lf 107756703236132) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 10939293712) (lf 103361072824358) (lf 13355901063)) (node (lf 102816619602099) (lf 900818891721736216) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287234073) (lf 9298167921729048674362) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315284696) (lf 105015977771068) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 900819991971561526) (lf 1098986069003108408) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 10469359644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 9298167929425630068808) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7231790286609372577804) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 981902377450422358) (lf 1098987168515031110) (lf 6107389979)) (node (lf 118211393167559) (lf 136347495432238) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255904018630) (lf 1117015860944175200) (lf 135255904018630) (lf 135255904018630)) (node (lf 3162411) (lf 1098959680723779604) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 927843783054671888) (lf 2214830097) (lf 2214830097)) (node (lf 1062970472097415308) (lf 102266795671606) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846332147) (lf 120952655151140) (lf 16846332147) (lf 16846332147)) (node (lf 3227993) (lf 909824986230177828) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11476770955) (lf 548880) (lf 9002812842170206535722) (lf 11476770955)) (node (lf 134702859460757) (lf 9297978751853001097240) (lf 134702859460757) (lf 134702859460757)) (node (lf 136903761928345) (lf 136353133035584) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846250203) (lf 1062957277017636932) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516071190661) (lf 981886984287633466) (lf 120953259130936) (lf 99516071190661)) (node (lf 12685058205) (lf 100066027552796) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564941984) (lf 981902380201885782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 945832893064970252) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 136350381572208) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259987013) (lf 12215287862) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 860290892316508172) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 81370840236052) (lf 3277113) (lf 3277113))) (node (node (lf 352291) (lf 13422362640) (lf 352291) (lf 352291)) (node (lf 7584096335) (lf 7896107283534492270646) (lf 7584096335) (lf 7584096335)) (node (lf 1675407238955417700) (lf 108864469516326) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3162467) (lf 134148203675684) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 972880879511109668) (lf 155653)) (node (lf 160535408844834) (lf 1117002666804314128) (lf 160535408844834) (lf 160535408844834)) (node (lf 7583899665) (lf 13691699254) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028069) (lf 12818645030) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 10939662352) (lf 1062942977796014122) (lf 13624369291)) (node (lf 134153036538004) (lf 900803493190172696) (lf 134153036538004) (lf 134153036538004)) (node (lf 9150593986187843141784) (lf 1135020364117164096) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 68727732084845) (lf 972886377539240006) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810733704834072708) (lf 13691543616) (lf 1099008059235991608) (lf 810733704834072708)) (node (lf 1564735) (lf 102265050841116) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 119860458553434) (lf 876647) (lf 876647)) (node (lf 141304157634784) (lf 1098955282677268492) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85835946946058649289785356) (lf 98966247243792) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047028805) (lf 1135007173736103990) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 909832137485139980) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 7748479269057321205780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204363) (lf 3539313) (lf 972888576092618788) (lf 1204363)) (node (lf 10994736881380117200906) (lf 15033171984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1135007169977909302) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 891817741525762098) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758472325) (lf 837759151358033948) (lf 846774593460338738) (lf 13758472325)) (node (lf 1107989974220161174) (lf 9150485864056349065240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 1135043453861691456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 990907373118521426) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 109964249923656) (lf 8117540273311982485564) (lf 12282159239)) (node (lf 680003) (lf 900805694897848348) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7305757406889440149516) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 10469212176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509478091) (lf 927851486481334344) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127590605) (lf 105013293023252) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 8117540251321749930004) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 103358120001574) (lf 10000375941)) (node (lf 61026049810447) (lf 6862891440528599253016) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798002144061571222) (lf 8043708259921224646714) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 6980100152) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 102266662314042) (lf 990895278289027128) (lf 1543675923)) (node (lf 67623924883483) (lf 136349643374616) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766813) (lf 13422690376) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1062970471157170268) (lf 1007727) (lf 1007727))) (node (node (lf 14563877015) (lf 14631329882) (lf 972885278631592004) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 1134992876326748188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 138555109113976) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 801722100888141844) (lf 3473695) (lf 3473695))) (node (node (lf 1319055) (lf 138550545711120) (lf 1319055) (lf 1319055)) (node (lf 121509793849485) (lf 1474672) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194665) (lf 107764957872164) (lf 7584194665) (lf 7584194665)) (node (lf 3162451) (lf 134148203528228) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1646745) (lf 89620398407696) (lf 107759119400998) (lf 1646745)) (node (lf 102816619585683) (lf 1008905282778824728) (lf 102816619585683) (lf 102816619585683)) (node (lf 103972048137830297584074776) (lf 13422362688) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389615731) (lf 891820484734795844) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 972888576092618808) (lf 1220629)) (node (lf 68723570860061) (lf 112162266906652) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 963883583645859918) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 8117234002149041668108) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1135024764781297750) (lf 1098993765584797778) (lf 12550627475)) (node (lf 127008023109831) (lf 13825065006) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 107764958093380) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 7231889370199221420052) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 109955995140112) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 112162400370742) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 129755190755364) (lf 16846315731) (lf 16846315731)) (node (lf 3490139) (lf 1062947375842476068) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 1098981670956531748) (lf 155659)) (node (lf 30239724199943) (lf 117661435084816) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668972421186) (lf 927841586313281590) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1135043461982863588) (lf 134148203995174) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 819744752580083736) (lf 7969876238833885413418) (lf 15944059559947)) (node (lf 65424767508531) (lf 981868287690801176) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626206978131) (lf 917568) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 1098987173548294214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1597504) (lf 8117450201319434911804) (lf 3691192343)) (node (lf 516143) (lf 900805692213428252) (lf 516143) (lf 516143)) (node (lf 942147) (lf 1135030265090900064) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 765688909446594572) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 112160386777104) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490512069) (lf 1008908583192756282) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 972882532268441612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 8707709960891962720276) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1062964968028782628) (lf 1597587)) (node (lf 129205167022219) (lf 1008923970718318608) (lf 129205167022219) (lf 129205167022219)) (node (lf 103366625961301253300994070) (lf 12482773050) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 105015306682418) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 9002893911361545863218) (lf 3154255887)) (node (lf 66524279136281) (lf 1008918476918358040) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 1008918480139583560) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 1098993770618060882) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1253401) (lf 119860458971226) (lf 990895279094595644) (lf 1253401)) (node (lf 1728707) (lf 963882480913006620) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 123159664394326) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 8707709956493916209164) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615890572) (lf 1134992876326060048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129206375243915) (lf 1008916279774150728) (lf 129206375243915) (lf 129206375243915)) (node (lf 1135037413930598604) (lf 909808494965243924) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162443) (lf 9003001981259928535060) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 6979780646) (lf 2617434119)) (node (lf 1466419) (lf 9297861658262689251352) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 123157785346106) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 882810542942093372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422740499) (lf 119858848358490) (lf 891820483057057848) (lf 3422740499)) (node (lf 103916399648923) (lf 9150548914451132366872) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053652125) (lf 8265105225299742343240) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 134153237332072) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14563942553) (lf 917539) (lf 1062957271447568452) (lf 14563942553)) (node (lf 56630687899719) (lf 1474606) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 9298140915524447191126) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 891794094777729044) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 927841584031383568) (lf 1564827) (lf 1564827)) (node (lf 130305886822541) (lf 1008923976355545174) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 111063492804644) (lf 7986913395) (lf 7986913395)) (node (lf 3342675) (lf 882798990016725028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1812045835) (lf 100066497314832) (lf 990900775847247910) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 7379517368183718068248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709622509721) (lf 1117002666804314176) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255135803) (lf 945863680263340100) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891726479364) (lf 1116992774085738550) (lf 972892974139195448) (lf 1243008891726479364)) (node (lf 1423205656064114716) (lf 981883685282988060) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6510321753) (lf 1135020369486250062) (lf 6510321753) (lf 6510321753)) (node (lf 8658067569) (lf 765688905285795852) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 1062968266563846232) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 917550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 105012755988492) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 846758097833099284) (lf 3227955) (lf 3227955))) (node (node (lf 10805813401) (lf 119852807749648) (lf 10805813401) (lf 10805813401)) (node (lf 999912930287337614) (lf 1008906378532094006) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 105014769303590) (lf 2007157) (lf 2007157)) (node (lf 3342685) (lf 108856349229092) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 990899676335603748) (lf 1138821)) (node (lf 10847144907794593103878) (lf 136353133035536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 136351656640566) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980596) (lf 972882534281707562) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094371930122) (lf 927848735823216664) (lf 9003074050948594499626) (lf 1206980094371930122)) (node (lf 65424633258023) (lf 1134990677303099416) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825607806998102042) (lf 1135024762163740736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658419804) (lf 972888576562495562) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659591) (lf 10939662400) (lf 891816087292264508) (lf 5838659591)) (node (lf 11806208975238779568160) (lf 1008892084880932892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 119860592590926) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 891789696731381772) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 1008889885857349648) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 13691682880) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 105012756545548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 7969876226739257507860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 1098997064119549988) (lf 2483134469)) (node (lf 1941675) (lf 1135026961187029008) (lf 1941675) (lf 1941675)) (node (lf 135804250415315) (lf 1116994970222854202) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 107764957872184) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 981874339434151964) (lf 9003001997752602951730) (lf 5301985295)) (node (lf 1405189058262908952) (lf 8043708241229526974488) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1567320846489067610) (lf 113263120072776) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139104127525053) (lf 118760074444888) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330428900450345598996) (lf 138552156643452) (lf 7969885260326791331908) (lf 10330428900450345598996)) (node (lf 11953940559313576148996) (lf 123155772080156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 14630649946) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 882782499758440460) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 102266661453840) (lf 778273) (lf 778273)) (node (lf 8043708269824413548682) (lf 13691682928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 81370840555540) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 97859890626596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 3473791) (lf 909830483788398630) (lf 1237127)) (node (lf 11289920815357227327522) (lf 10200924184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 48934106505241) (lf 981886980865081402) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956283609) (lf 945860937725395004) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 138550545711171) (lf 990899676335603768) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 9150593950447406153752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763637916) (lf 9150566955237920948296) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105535) (lf 666609713080860684) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 16644595832) (lf 8117540278809540624454) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 12214255662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 9150593986731289870426) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 990873288056274964) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 1116992771199516688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062962225558880396) (lf 138550545711216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 118760074313764) (lf 7986896947) (lf 7986896947)) (node (lf 3539287) (lf 846774590507466788) (lf 3539287) (lf 3539287)))) (node (node (node (lf 80396297311661228071944203) (lf 109964249595920) (lf 134148204068902) (lf 80396297311661228071944203)) (node (lf 103915996995733) (lf 8043600154838469885976) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930377) (lf 117661435084864) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980598971) (lf 107759119401023) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 927843788759089210) (lf 118754235842616) (lf 99516339626131)) (node (lf 12685107357) (lf 6863008536317934354460) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 1671280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034785) (lf 882782497342259212) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 1117015863829921888) (lf 9003074078436385194076) (lf 33537051025429)) (node (lf 1646665) (lf 100067638247478) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 765688908842614796) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 945837291111645204) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 138546787123216) (lf 1335331) (lf 1335331)) (node (lf 6510207049) (lf 918844287360761910) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250681444) (lf 103360468844582) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3440993) (lf 120952453529636) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 972886377069330468) (lf 1138823)) (node (lf 32438747488267) (lf 1117005965339246608) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361344659) (lf 9150566945342316298294) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 860290894866645042) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093899) (lf 1116999920173121560) (lf 1098976173398360114) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 7896107267041817853976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1117015860944044096) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 1098989367538212938) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 13423370312) (lf 909830485801779260) (lf 12282175639)) (node (lf 1597507) (lf 7600959364060951412764) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 138552290541646) (lf 1925351) (lf 1925351)) (node (lf 3408135) (lf 76972793724940) (lf 3408135) (lf 3408135))) (node (node (lf 121506572181645) (lf 837755296490422288) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328513094792527882) (lf 12080513088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 1098983321835044876) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293509) (lf 9002902902068126203924) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 1099008059235991588) (lf 4630814725)) (node (lf 15906349197) (lf 136347495825424) (lf 15906349197) (lf 15906349197)) (node (lf 135804116164807) (lf 9150485882748046737466) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 118753631862840) (lf 2039929) (lf 2039929))) (node (node (lf 1140973581) (lf 1134996726765027356) (lf 891816085010481208) (lf 1140973581)) (node (lf 67624059232307) (lf 117657945423896) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218715) (lf 9298086864632337252424) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 1098997069152944216) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030774806) (lf 1008919579315667022) (lf 7969903274725300846660) (lf 10330573028833030774806)) (node (lf 112713432342661) (lf 8043744272225569259548) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 136354475212896) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 972854492306014220) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 113261777895440) (lf 778263) (lf 778263)) (node (lf 121509793849541) (lf 113261778174030) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 105015306240036) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244369) (lf 108856349081636) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 89620398759960) (lf 1062952873400696870) (lf 1253511)) (node (lf 100617462112403) (lf 112162266873880) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769369) (lf 1135009369001164858) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708437720) (lf 103361073111100) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 112162401181750) (lf 972886377069330488) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 819754098697355292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1117002666804641864) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 7305577262904345001996) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 9003074066341757288518) (lf 10537361555)) (node (lf 127007486189767) (lf 13422362670) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1135030259722092640) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 81367618863124) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 12482723856) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 8043618185729653817398) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 6979837988) (lf 16443662547) (lf 16443662547)) (node (lf 3277145) (lf 945853783786012708) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13624254603) (lf 1597456) (lf 846770192461004842) (lf 13624254603)) (node (lf 103366241173652) (lf 837753097870065688) (lf 103366241173652) (lf 103366241173652)) (node (lf 1117015867454570696) (lf 13825065024) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 1062957271447494724) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 1008908582051905594) (lf 1062970465587003448) (lf 99516339626117)) (node (lf 16980091061) (lf 819740901605031964) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564909216) (lf 1008923977966157910) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 972854491231846412) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 136352529055856) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286983) (lf 963870387895713846) (lf 5973286983) (lf 5973286983)) (node (lf 16846266603) (lf 882810539720867852) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 1062930883168108564) (lf 3359035) (lf 3359035))) (node (node (lf 417827) (lf 963880277192015888) (lf 417827) (lf 417827)) (node (lf 6510206993) (lf 8265042165009354391606) (lf 6510206993) (lf 6510206993)) (node (lf 1675407239156768868) (lf 111063492804646) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3195235) (lf 882808885621522468) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 990895278289027108) (lf 548869)) (node (lf 1315106069256880132) (lf 1135017065582231568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7584096273) (lf 1008918478931623990) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028021) (lf 129755190755366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 13087146000) (lf 7231970447087142141994) (lf 13624500363)) (node (lf 1499191) (lf 112160387104792) (lf 1499191) (lf 1499191)) (node (lf 1117015867454455960) (lf 14362001472) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 70926889558125) (lf 990900776048754758) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810733705035423876) (lf 13691805760) (lf 7305793462074738245692) (lf 810733705035423876)) (node (lf 532543) (lf 8264979100320919928860) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1135026966556016730) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 846753699786440716) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 819738698689216528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745221) (lf 102266661503034) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 909804096918732812) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 7969840197942238478356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3178869) (lf 111057654333476) (lf 1335435)) (node (lf 12550758539) (lf 917520) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 9298276005921082507318) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 972882534818578482) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758603405) (lf 89620667170844) (lf 8707709977384637136946) (lf 13758603405)) (node (lf 135252682399894) (lf 9298059816646293913624) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029609626) (lf 927853686846767176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 115461539561554) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 1135017068199903304) (lf 972880880585080892) (lf 14429642887)) (node (lf 1614019) (lf 9150485866255372320796) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1117005965339525198) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7748479264659274694668) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 981870486713761808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113813212455051) (lf 13423247432) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980484325) (lf 860290892853379092) (lf 16980484325) (lf 16980484325)) (node (lf 3260743) (lf 972858890352525332) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 107756703383590) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 702645109048705048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 8265069188806141919290) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 129749620613176) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1812111379) (lf 12080930880) (lf 103361072824376) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 138548666662936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 136352864600136) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007711) (lf 1098999268176199772) (lf 1007711) (lf 1007711))) (node (node (lf 10805780629) (lf 15033172003) (lf 8707836088069808390212) (lf 10805780629)) (node (lf 1026930679425286276) (lf 9298275991627431346204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134156258156740) (lf 8265123247394833252438) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490079) (lf 81367618846740) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 100059853537296) (lf 1564833) (lf 1564833)) (node (lf 130305886871693) (lf 16644472952) (lf 130305886871693) (lf 130305886871693)) (node (lf 8657969257) (lf 107758515421220) (lf 8657969257) (lf 8657969257)) (node (lf 3227987) (lf 801734195516096548) (lf 3227987) (lf 3227987)))) (node (node (node (lf 109961364422788) (lf 107212584452112) (lf 1062957271447273510) (lf 109961364422788)) (node (lf 133603213631667) (lf 98966247964696) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691900407449987383320) (lf 981894675969933376) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389615707) (lf 909834889686761540) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 1008913531129298998) (lf 111057654333496) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 927840489754443804) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1008919579919646798) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 666609717644263436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1008926174237950042) (lf 9003074072938827055186) (lf 14698111123)) (node (lf 118211393151111) (lf 14362001454) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 120959097626716) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506479) (lf 765693307493105684) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 13690732560) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717199) (lf 927841584031465526) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 129749620613156) (lf 16846315699) (lf 16846315699)) (node (lf 3244381) (lf 1098976173398310948) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 891820483057057828) (lf 548883)) (node (lf 56628540203047) (lf 119860458373136) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470404365078690807826) (lf 9150512902146787754038) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298276040563618513076) (lf 860290894329774122) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944059559941) (lf 837759151089598488) (lf 882798992432857130) (lf 15944059559941)) (node (lf 31339772698647) (lf 1008889885857677336) (lf 31339772698647) (lf 31339772698647)) (node (lf 104575551798932480008470554) (lf 16643981376) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 1098987168514957382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 117658683621440) (lf 882808888037507132) (lf 5838675991)) (node (lf 1564859) (lf 927827290380304412) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 136353133035632) (lf 942115) (lf 942115)) (node (lf 3252619) (lf 9002812825677532119052) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 927825091356721168) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564270279) (lf 102266661896250) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 972854491702034444) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 9002857866071852417044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 990910671452045348) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008926169741606928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 981886979388473402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1098983324385181746) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 10940022812) (lf 9002902918560800620594) (lf 5301739535)) (node (lf 66524816023577) (lf 112160387498008) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 112163608723528) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 1098993765584724050) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759301653) (lf 123158993854560) (lf 1062952873401057340) (lf 31337759301653)) (node (lf 1613893) (lf 927827292662120476) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 14362214486) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 9002857861673805905932) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 376848) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 109963243290696) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 972882532805312532) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 1062930883168501780) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 129749620293670) (lf 4765048839)) (node (lf 32439284424723) (lf 83567179055128) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 12483166266) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 882808887433527356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570256915) (lf 123157383241824) (lf 909834881834975288) (lf 5570256915)) (node (lf 102816351084699) (lf 8265123213309972791320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520908) (lf 9150548940839411433544) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105595) (lf 134148204068959) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711134356) (lf 1335408) (lf 1098986069003403332) (lf 972865490711134356)) (node (lf 47833655336967) (lf 138550545711150) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 1008923971792142422) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 909808493555646484) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 12214255632) (lf 1237135) (lf 1237135)) (node (lf 130306960629901) (lf 1135026964945403994) (lf 130306960629901) (lf 130306960629901)) (node (lf 8255348851) (lf 111057050353700) (lf 8255348851) (lf 8255348851)) (node (lf 3359063) (lf 972870983906312228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 107214597963792) (lf 118754235842598) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 918834389742698520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136903762043081) (lf 1135017065582231616) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 972885284470063172) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891927830532) (lf 1135007172595253302) (lf 115455700910136) (lf 1243008891927830532)) (node (lf 12685107381) (lf 1008905283047260188) (lf 12685107381) (lf 12685107381)) (node (lf 106390194929471084095537184) (lf 14362968150) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 801717702841630732) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 1135026963804553306) (lf 1098997064119681112) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 16643981358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 76972189581324) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 882786895388934164) (lf 3277107) (lf 3277107))) (node (node (lf 15100813469) (lf 123151745286160) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998050958) (lf 100063074844726) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867123) (lf 105015306240038) (lf 68727597867123) (lf 68727597867123)) (node (lf 3318163) (lf 111055640920100) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 107759119400996) (lf 1204357)) (node (lf 10847144912192639614982) (lf 13825064976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 138550679928886) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748852) (lf 105014769811498) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1206980094170578948) (lf 13087473688) (lf 846774590507515954) (lf 1206980094170578948)) (node (lf 65424633258007) (lf 918844285347495960) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1008926169741606976) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 111063493050442) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 138549404860480) (lf 8707755018878469062716) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 85769423683612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 123159127523406) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 909804095509299212) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 83570400100368) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979607051) (lf 1474624) (lf 58829979607051) (lf 58829979607051)) (node (lf 1639371844329750628) (lf 76972794044428) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195205) (lf 882786897804951572) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 120953259130916) (lf 4630618117)) (node (lf 1548429) (lf 123152819290128) (lf 1548429) (lf 1548429)) (node (lf 119311441748119) (lf 1135009369000771642) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 107758515421240) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1008895937198424092) (lf 1098976173398753330) (lf 13892706443)) (node (lf 1405189058732695576) (lf 927825093638864920) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1567305453124927516) (lf 8265069196502723313736) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513900345131228) (lf 118754235899992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573015638421454868) (lf 13825761358) (lf 891820485338775620) (lf 10330573015638421454868)) (node (lf 11953940559313576148996) (lf 10469900316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 136354072559706) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 12080119824) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 13825900622) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1098959680724262932) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 3758407716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 3506559) (lf 972880879511109670) (lf 1630343)) (node (lf 11289920813158002606098) (lf 819754098428919832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 9150566947541339553850) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 945859282216828988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 107759119401016) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1116976278525575192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232406172) (lf 1008916275210747976) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056439) (lf 666609714423037964) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 16912769148) (lf 972886378143219782) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 109955995140142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1117012562409291866) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 81370840072212) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1135007169977434128) (lf 1318945) (lf 1318945)) (node (lf 1062970472097464460) (lf 837769590544482358) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7718199347) (lf 118753631862820) (lf 7718199347) (lf 7718199347)) (node (lf 3178841) (lf 882803388063301668) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9597722763) (lf 13691543568) (lf 1099008059235991590) (lf 9597722763)) (node (lf 134702859460787) (lf 8264961083723387158552) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709622395033) (lf 123158993305664) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846315739) (lf 107764958167108) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 12483584058) (lf 1062968266563715128) (lf 86321931657349)) (node (lf 16980091067) (lf 819740898383806492) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 16644669560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034753) (lf 891789696731217932) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 1099008059235991656) (lf 18143888187405)) (node (lf 4899528773) (lf 900819993112412214) (lf 4899528773) (lf 4899528773)) (node (lf 8255266859) (lf 860285394758287372) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 972858889278521364) (lf 3506487) (lf 3506487))) (node (node (lf 303139) (lf 112163608395792) (lf 303139) (lf 303139)) (node (lf 7583948873) (lf 7600959378354602573878) (lf 7583948873) (lf 7583948873)) (node (lf 1675407239156768882) (lf 107764957872166) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3490145) (lf 6979780644) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 108858631045156) (lf 1204359)) (node (lf 58827831894059) (lf 1135020364117164048) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 1008906379606097974) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 846774592856358962) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472331) (lf 1134996726496591896) (lf 7748479285549995622450) (lf 13758472331)) (node (lf 135801968418967) (lf 8043681219631762702360) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 1135030259721961536) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 972892981051457618) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 981894680869027912) (lf 9002920938456868274236) (lf 14429659287)) (node (lf 565315) (lf 109961632350236) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 3457291) (lf 1062926485121597452) (lf 3457291) (lf 3457291))) (node (node (lf 121508719730837) (lf 85766202163216) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519691862294538) (lf 136351522422848) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127639757) (lf 1098955282677751820) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 909808495569223700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 3539321) (lf 846770192460890150) (lf 1155205)) (node (lf 129754989936780) (lf 138546787516432) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 9298059835337991585850) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 122610042732600) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 2214731789) (lf 1335342) (lf 909830483788398648) (lf 2214731789)) (node (lf 33539064422427) (lf 119856968712216) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890977949) (lf 117661166649416) (lf 123709890977949) (lf 123709890977949)) (node (lf 9335178535360133824700) (lf 1098997064119607384) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573028833030774804) (lf 113262784806990) (lf 909834883848290372) (lf 10330573028833030774804)) (node (lf 125907840311429) (lf 981870488190664732) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 138553498501216) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 9002983962463372509196) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 1474576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130305886871749) (lf 14362771542) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211053) (lf 12818251812) (lf 7584211053) (lf 7584211053)) (node (lf 3260753) (lf 118753161691172) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 89620667195420) (lf 1098981670956531750) (lf 1646727)) (node (lf 133602945179827) (lf 12080840728) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426767385) (lf 9298276008120105762874) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477912) (lf 1062954528037240892) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 13087719478) (lf 108858631045176) (lf 12013756563)) (node (lf 1548349) (lf 837768497206870044) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1135017065582559304) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 1008923975214694486) (lf 972888577166475338) (lf 10537361547)) (node (lf 113812943986823) (lf 1008916274136809518) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 105012756471820) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260715) (lf 846758097832951828) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 1008908577555300368) (lf 6509830173) (lf 6509830173)) (node (lf 5302214727) (lf 9150422830154240180278) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 12818645028) (lf 16443662515) (lf 16443662515)) (node (lf 3293529) (lf 972875381952888868) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11476787339) (lf 119857706909712) (lf 882798990016839722) (lf 11476787339)) (node (lf 134153036538034) (lf 7379535382582227583000) (lf 134153036538034) (lf 134153036538034)) (node (lf 1008925627905540248) (lf 1008919572671742016) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16846119099) (lf 1098986074036666436) (lf 16846119099) (lf 16846119099))) (node (node (lf 702645114753925252) (lf 102265521045562) (lf 1098999263142838328) (lf 702645114753925252)) (node (lf 139100905971869) (lf 9150404801462079504412) (lf 139100905971869) (lf 139100905971869)) (node (lf 843877) (lf 117661435297878) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 990868890009763852) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 138549404860528) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 1008906384169500726) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 882782499154460684) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 7231970434992514236436) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 981894675969933328) (lf 1400995) (lf 1400995)) (node (lf 7583948817) (lf 900819988549009462) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028083) (lf 115461539381286) (lf 139104933028083) (lf 139104933028083)) (node (lf 3228003) (lf 891816085010481188) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p32681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf427787f7063148ee195858b0a51475e02391d685b30c3c16c4349877a0d2291cc0d90845095e0fe8256a46f0cb406c8420a46b19d416c5233865a1082918c0ad049548be2a985d5052a144410b871b10090b6e18782daa45b0c3c33a82daa45705840d452298a62159a5cfc42708c50cce18f8332970707ec037822494d3117c6664a5988ae114422a8cd894af295c52c8b75055e2e0a52cc2a9055a2e7a52bca6914ae0aac52c52278dae1b3c32f52258dda1a62911c11f08891d8619185790ec24872910c0370671487e18785db0bbe0b5a90ec1fb00e6089219cc5370671478e29b8575063e07ec0378037044a478c19c479d8fde1e7290dc0cb0072474c8e480ea8e5f1fbc39752198f3e1cc63c387308db707bc36d86cf099213ea90bc51d0a3e1a0290ac5b1061a02b412452138de20c5a19ac31f0a6e0cd2908c5350d1e166a907c5390aea07ec0379203044646dc3a5520d8cde1bfc373476b90821daa905d20b0a7a14e48a8520ba03214d480d52098a5217fc2d6429b86160a6a902c45115550ed603e83b4a3ef058c0af83b4a3e7101c1fd8a08a3d71e243b1c8510ec51cee3f988490e7519be338866f0a51479e33984c50d79426603e83b8a097131418086be8fef1e3c3adc7f90fed1d5e336815b058d1c5e272830f0cfe1b9a389c5e901c209ba0d6c5d90a5218ac30941ab835607040d6470b8a221c4c2cd42098a660822330c555009e0d62014c02921e9197633086d10cb91c268c385990a1f205c3a742078d1a166a014d1eb21f2146c28c85170a2638ec103801d004a01a401485070a12143c2e885d321da42648f990d31fe61c2c872808700fa420478d803523ce1d2c38487570eb6089415c904b04e60a1c10b804f21ba0e341b8843f087a0a9a385c20723e6434c2a190f723d643e401485d121da14342848069004a14ac28c8517084612242e2839f2346165a1a1c7a10f2900a601490f70a56150c86991df06621e7438b87531fe61c2c8c340299fe6163c10391eb0a5607dc2a38343064615cc014838d21ba17142a785970f931444389c81310821fea014c57300510d0e872904b040e01f478d8035010e42042ba858f23d6151c0fb801d002a14ac28c85130aa2461c3a587090ff6144419090dd071a0dbc1d38342840f47ac87c852b0a36146428a82071fe607dc8f990d30a86010c87b802f240a3ddc01c9209209615448fb874b0ea21c2438987fb105a481c87987c9064615cc28847c9a1ca0ef43e452098ba2174c87680e12131481e34685fa8f931f241dc5205840e146c28c91eb21f23fcc8f990d3008600bc06181f70a56145406b90990ba608143a587090ed6096415c9205045e4202902cff303ee47ac87c82070a3614648f990d3008600bc06b90990ba614ac2a190f7040a1d2c38480d921da1fec19285750a221544825420583ee0812901c1f7006a082a900c5730b2d47ce8f987530e2e1e747f9803d063e14ac1c28336a3e747cc7f951ff863e0ce28fec5750b2d47ee0f6814e8e17150c7f9803d21a5081e103904b03f214ac7f9803d21a6150c87b870b040947e619a859b23eb1e6440bc833102d081e8fa8ff3209607e42958206a3ef07e429582071fe547d602b90dd0ea61c5c3ce83210a561c2c87b854321a60dec19a470b80ae4374295837f0e15202634785fa8e171d34385880900ae43742a785c50ac947ae8f58ff30a8a434c8f9c03d23cd478e8f1875aa3e3204c2cb51ef8f3a1c5c8f6c753230d47ae3a987170f3a3fcc2a290d3007a0c7c29583350a8a47368ef90d28f931f2441691cd0bf61a3487951e98e2620b42fd51e78a56461a8f2c63902520a923d6c7ad23c721043ca470f8e1e205c8f0c5c50b2d477e1c290f48053150c87b90f50a56144c03483230b8a00a42cb91a3073900a6014801d07ba0f7c1b790dc86630c7c19851dd828e05040ea51db8a7600ec19c51d98a4a145c8ebc3cb0691475606580eca3a714f410551d18c7204a422251cf83be06fc277874110a21fc28e6c489092e43b48e5c3250ba2032c20951c98ea21cb640f872ca38f1eb44208720a38b04f432891c18e6e1fe441e41078ce61292080c107002e040227ec4e309f9167619591c08b3316742808598a38715cc2cd51c18b16021c1db51bf8a0a15928dcc0d501a607528d3c2ab0acd46468dc87568d830c9c1a146bf8d7e1b3c3604759840209e48c84007800e000c8d343ef89d20fba38dc71b0eb11ea63f787a8a37b21043d651bb864e0d223d0c7090f4146e64208806a3430c9c8d051b790821d6a8dac7a30f5d46ce38987c8a363001c00091af8a9e0d5a8d6c3c9069146ae2b391a98e1620223b7c7130edd1e8e38587a2a34f15cc1ce47b5864e0d1a3b0c39d0f6a1d828d2c59b23471eb44208812a34315141a447b58e2e1ed23b6c8410ead1d763b688330eb9467e2a88566a33b048c093802ea3370494090802ea333046c08c802ea32f19cc0b184a4a32b13941d183eea3271df4428884486330c1c18c461780fe08ba308c6170a2e18428c8c0d70bbe09ba8c7c1c3039206a28c6c15f02c60ee28c5c1c5039606a28c4c389221d461e0fb8206a30b1b54367822705b5460e36a86cf02c20b628c0d0c70b8a43228bfccad080e27da8bcc04722f145f60228104a2f7149c292805f00c600ba8bcc3c10691) (ReplayFast.packedGroup 6 0x29c91552e9a52a0c6a960c30f25814b9e0208857005d4b968d784eea5c7010c36052e18e6a1e3418d52718ce649c2214c78702aa199c0df842909214b7e24d81d4a5bb04740a752db82c612fc0d452d98a2a148c30952d786b60e4a96ac4c709f54b4e28a9098a5a30c640c492cf8e7a1e3a954c15325514b360ae815f005d4aa617292a8a45b058491652cb8da20a9a964c6d10dae1af2963c72710394b16117823ea58718c437352c18cf20b6495fc5e30dcd4af62da8248a577159c95cd1a90e994ade01b8096a56b015c03345898b1208ba959c67d05b54ac633984bd0d794abe38392ad8e96461a93ec2e724f94aae10d9214a55319a416452a78a8a1ed2952c6f125470c6434d92a1903e1e2a94fc0f701e200ba93dc70124f54a760b19270a53746a440a5299808e1b0294bc1f109f14a568fc813ca527466c15352918cfe12a2217c627022e10ba947c11d05494a3602280a8a5171cfc426528982b619b4164426584ca0a82943c11d054d4a161d184a2a507150c1a05281a4260c6293fc10f027949f63788318a4f707bc26584faa4f307bc26484faa4ef058c253527582aa12c4939c667092549c61d184a6a4df14e4936d2630a1e166a935c3a7011149a60b6867f094d499e1ad83eca4b30d6c1f892318dbe111a917c1dd24371bec18c52138e521e3a904c6fd06311cee39d8188a40f08e411b83da904b1e4441251f98e6e1e3a8e9d1b30f35473e3338490a35f207c3f947438f3a1d0a42cc3db07aa0e8c269485780a601540ea4855837e1ffa429c53b24b121461ad8446909f1bbc25984ee90931a6429a869a908f1504904484389b6473a420c31f23f120e60fc922e906714d4903482d8a7a2022103c535040d1d86039876086930cac1a44823861a48c23fcc30724251fbe0fb921a86730c7c19c47e5864246ba3c9c03923a5094e29e9186841307dc10441fd83fa094a101c1f704050c6e183831a84930c34124422583f60892111c1fb04450e8619183a086a70c841a9435986420d6214ec30b0539085e0fc8216842b07e410a421983f20862125c30d04950e76191839c848f0c34123422183f6088212cc1fd04b109560fe8254862f0c1c18b4315860e0c52208c32508210d56190835486af0c841ab440d864a103220ac3250829103e192840e891f1374247449389ba124a38fc7930e3d1e463c987908f071e4c3c147698f261da20dfc7f9037d1cf63fc873c8f0f1fe43f247298ff21ca239bc7f90e6d00463c380108eab1e1c3aa47278f0e1c9a3b8c7870ee11c563f787148fd71fbc3f547df8fde1f7a3e0c7ef0f811c963f787248f971fbc3e54075904601d2410c82310411d9641187648fa320e43e8481f9092211a3f1c8490fc51dfe424877e8ffb21443fe471990a21c623e7c8510f9d1df6428877c8ee721443b94805903e20b23f4c81f0fd11f7640f87dc8f0b207c3c2477b903e1dea3f3c8330fcd1ef641987bc8f6320cc3d8472390661c8a3ecc8430fb11eee42187ba8ef3210c3bc474790821d1a383c8410e0d1f1642087c48d9b2154366480390b21b32400c8530d991ffe42b86cc8ffb213c3664511900214423fdc7ff0a211d263fe85108e8f1fec2884745900a14423a1c8030a2106fe3a381be8e831d140df471f8e9206fa38ec743037d1c663a081be80eb1c7c03a40518e3a0142008c71900211c5638a80108e231c44008470d8e1a0042383c7070021082e0fb85350415499602491ba858f0c2416342c986120b2224ac4dd0929124626e84908863137c218442d89be10b2217c4df085d0e6e191839a873f0c8c1cf439986460e62209c325082513be26d84eea35b0c9c8d6525189ca4942927c1eb249d49261879248868f0c9c1a3410789ca041a8ebc32723ad488e2739222a47707fc91d5235861e48d291cc32d247148762bc921ca3ef0cac8fb43b586560ed284cc32b2131476e18f91daa4c714e4901475786121d5a330c3210cc1476602391d8a32f13148cb43f389d20fca8bcc32b22f10d161938344894313942504341864e0d021ddc32b07750ece19583b287db13a41f643eb89d20faa1f8c4e907e10a8e18882a2854f0c44153441f865a107a16ec30f05b90b5e18782d685ab0c3c16a461783fe185a135c20104d509be100826e86e30ca41b8444989ce1122223c4e7088d1116273844485430c4415042a586220a92139c20104e509b6100826c84e30804138422f83fe08ba1b9c32906e50dbe194836e86d70ca41b5436d86520db21dbc32b076d0ee619583b888470cb4211444189ce1102221c4e7088513e627184f88953139425444a589ca1292251c4e50945129e27284a6a31b0cac8c644f789c613da27ac4e309e913ee27184faa3a3139c8e8471384021c4a8f2c31123c9498602491a08e6b20e439a525f80760cda92ecfeb1fe200ec065921981da486419b47d38ff21f4a3bac8390ee9496e0b081a2a4b317e492bc33724ab1e7441752538e5e20ba8d6c543235949460b58106866f0c7c19b524f89b61bf4277518582d24612210c32d084149360ee82e12497054c0c3473f8f261cfa91ec1eb2479492633a82d6868f010c1a35247862204741504837907220da922c6d10dae1ada921c31f007603ac90c8336884317a4210524182be026c0d1523f89ce18d41b0844688430384210523d89b6)) (q (ReplayFast.packedGroup 6 0x4ef46dc8039048e4dbc188870f0ea61d44397880501d61ddc6288e0b1be204cc15482af1c0230543048b5098a3091c9d985f9055e37c25adc2e105ce31425a8c7771b7200e438787530f3a4dfc6fb8a4f866e0e1470247779b7214cc702470fa6c236e2324c6430bf10ade387874e848f36e47028533048e00e48c3874f102e0adc703939f23c10ade15b93948b870c3c2c091ad002a08ba15bc24701ca4dbc16f827d0c920adc2e182331bd919266dc8e050a66091c01c91870ea61cbc9de8d7102fa03b215bcdb91c0a14cc1238039230e1d4c39793bd01da0adc7058db91c0a14cc1238039230e1d4c17287768c8315148eb45c3861e0c4415b8e0b0bbe09cc01280171b72381429982470072461c3a887850e9646dc174921d02e205f40c08dfd1ae2380c1e280a8856f0b7c6dc8e050a664dbc1238039230e1d4440287530e5e03942f693b305064eec6ff91d502fa20b46b8823b1c0d091e1238da2851b1d4440285f4848f37c4702828d0c963804320864926de4f0c13c8def04f637cc6b1830f060a0c440a582b70b860ab45eb82bd0576091c5f745c3861e0c1453e82bd0576091c54842b786222d441568a4e851b170c14682b716b5170e18782b718690a369b793c304f237bc6f88db91c0a14cc10287510ef60acc146827b1be60af415d85c3056f1b54370865f1be236e47028533040a1d443bd82b7025a1d348d49389008237dc9bc9387256a37ea2e1cded1c0a358c18282351942381c2e18246a78736e470285331be208143a8877b0ea61c946b1830f0daa0c1418886e11c1619643228c3516b62fc415b810d194227cc2d880ad104607843b38729037e03040a98159006a025a9e0c3cd23753546076890b8e5a1d449b047778e5e4ef46dc803903ee4dbc6b1830f060a0c4407580ed03b232446168b5917d2242c3038153021a323c6a88777037e02cc0588714a77f177430653b38ba64ecc6f753bd819603246ff8def27770c3c18893b981c217a413953b78afe16b29dac04723754ece18783110b96174413980e11bfd4e7e2ba939f1bd94e669cc8092a7630f341a253af80060014112875d04b14eb624b84d4a75732841568bee848f16c4123876910054ea607592530bf14e9e2ef826ca74b0b845c853a3a58e025a9d0c06f012d4e7e187856d0ae608bc0438dfca73b0aec9cdc57517054dbe9b78db8a7331c8c3a7517d833a45f29cbc5dd0d5e18529cac2391be54e4e0d1817d15c32b8456f82e315e54e462cb85050ac54dd62a183c906814dbe6f8937526de37dc9c48bc71c0a19140328e0b271f15141a3538d807203ac9c5d1c9230d4e2636a86e1270719649c0865ea6df4dd4096853f007a461c3a9872f2706368c9b780eaa70f0dec2a79228a7074dd40a59382a70b10cc91b53839c0237c49bb8bc70c9638129bec5d701a210429bbc6d50dc2197a9bac3111be2295c9ba93770daa1b84702865f04121d348d4937d1bee4e062a2937f87220d1a9bec31114ae18f49bc838506224dee5bb8a5b05522e4a9bcc375071e48a42a78dfaa6ef1b543708031007a37dc2a287b50722197a9bac3111be2295c9b9c6d50dc219629b8d1870bf220143a8536f861e0c4406180c904d637ba9b6c5dd24714dae18486690ff94c760e281cb2639280e5c982e3171127e650189f9196e0ffc50049f9880e0fec4fc4a03940632e41fe8cd6a6d300f49b3d1ef06614d9620d8448a6c707ac0f489e8a57f179c95f469b8cd21a6a9b0c03904054d7e36984fc8e571cac075535d839212a29adc08100ee0f529acc38724514c563779314a6af1c0c32d535583e24b5638092d4a427484c18d535382a64d4633482c6a69f131c38085ab05ee1af214ec627022e0a729a6c4b303114d2e3aa8744a693466c017825d05494d1e13082d8a67712c469f473b8e7613ba6a8c2ad021a187c14e4acb9596440432391769597190c325910494d3115c6964a5994b22b5455084531595296652c8a691aa1333e99d8ac4959b2b3466753458302060c7714c458cd2199c6224acd88b62b329a1c1290891333e9a18ccf08ba2a729a1c44f08a22a92566c459089a2b329a0c61d0c9d4cfe0ae81a2a67b116c663533b88b22a6a62ac6690cce3152693c30f02c2075265dc16105b5287650e8d2719ba0ffc65d4d2787f210146934a1d947a28741fb8a04a673058c1d484a6885b072c1a583e5085a102c2514d259a4a356c51e83fd1a4d349699c840707fe349299cca3907f6287299bc15f24d702dc935530f822e4c3a99ac40719b14cce0248102a6630b24997c77f0f154bc69788336a45b0be4916520983d64822995d32b14294cb60b09234a657342c2038d0ea653177c30944cb899607bc915532783ce485437d87630f120c6a97fd2ff030d4c9636b86330c7248dc25253238082019a990c12105414c7e05382f524554c7605381a2a637035c13553198252111a98bc11f088d4c5627791af0d314c4e196832b09454c460b081a6a61f189c14d530d875605ac253530b87464c1a984c1170c4e2152983c6cf0da64c16253930383960fba980d28b03114bfe39e8780a5fb1cd438e52f9823e2142249c2c925f2124a97dc3090efa1c641638109049a0a9297cc7870f014bde0e584a68e9346a43a452f581264bce393879ea5e3159c977d1a90f2d4bb636e86bca5d7) (ReplayFast.packedGroup 6 0x7e418793968337091c0cd93ff851235e29cbc20f041a1d14383856d23b701a41174e0180f638025b9cb73051238d215ac2890569380613e830f17162e5c1708ae9014e2eca6e8c5750b3536f62a88da18b8a158a6b0c541272d32863c8883e80eb01ec6e280751b7d30b61e28ca097c309643b8874495bb1bdc527c64f107e1e4418d482d8dee0c6a38dc48b17810f863b58256847b0c3c1888bd717c20b9c57a419b861e0c445b98b7505c22b7203acdbd048e0a246b680750a6e37942c08dbb03360aec11e8dc083370c3c1888bda80eb36f412382891ada0c3c18880751b420f840968b7b17d22f6c1578c15033609ec3038dc105c6305a0cdcdbd0622091c1448b7b008a37a413f85d30bf2066c41380ff0ed6030c12b43e19b42091c14486d506221b8453983e1029637a432d8dd50c8e30521f0c30f06222dec5f48a7317b609ec07c8dc105c22bea03acdbd019200ec03a80eb04331cb43cd91fe80eb00ec0648247051235b46b08131026604bc6ea803f043237441c78dc9009e01d210cc2470096015c6e485551bbe0dec38d4075848e155418f81f9060a0ddc19b87950f421db43b5870706ae08640fe815907be0f8410e80750e811c6e19b82170e361e7a03dc82d149e37146b68e0100f637a413c82771b423ab411d8da11b8208cc6dd8de50aea30b26e8c12d00cd30b601d830f23fe1e7c3cc8731102e03b42cd82e710570b94616407b905a35b4a04882d277637445278d6d1c02371403d93cb23b6368203dd4090a4601ec6dd8575277637442e893ff1b4209d46e0868f0bf620ac40b9210a7ff4eec6e891db8ba2476c41785fb0d1e08dc6e04e01a7763714187831104d64c6c13680c3004a368429185df045e37a46dd8e0128160c0c0d0823d27fe37643468de4a81737a46e28da10d064ffe11e8de50aea206e8ed881b0b3538066f48dd11b8a36846e093ff1c02502611d8de4a7ff1b7436a823b0d71380601d830f0d1e20245c88ba1105e0b847004a4f905a37142988dde905b4f5c9ff882d149e36cca04803d230e1d4c8edc79d23b550269dd8ea7019600f418783111d9a177c1398017003e461c3a9872f0f3a03ac19b812d06ea019aa03c2fb05094de601f9378a80b47fc8fa85969d5b030c756540385ca2f5aa00c2ad055e2fa29ffca4f1ced20262e88808905b293c4168e768beb0b8c2fa53fd841e087c3a3482d807a20b49fdce0b106120b66ca8311061e4c6c13a93cb0eb23b3472d85cb105a08ec764407b861e01ea9fcc6450bf14fd61c28336949f293c8f7c03d23dd293e9dd8e6b064a35f4123855103f20c3c18893f504d64c6c13680c3004a36a42e58523007208bc1048e110e961f143a384130aea15e42448e7b1cce0f1c52753f5840a35f43a9874d0e5e46a411d8e7b0b8a4eec73582470aa20c3c18885650ac60dd49fa8e7f04f2177c6d482730072007c065803f27ef019c09680ea8b030c3c2c0807aa7eb191471a53f38eaa0822103c575040d4fc62878596a7df153c2e2837f0ac94fb632585669d2f04cc0754e078aea15cc70b8e071d2d46d61ef8007236a46c26c2cd731c0e36129f5c54f0ac94fa62ba93e78a5a153c1bf85c50aca4a6c2cb53e5a36a0e729f1c5dd24654f86349936ea7bf0aec70853dd97c60ab46364ead81960c3c18893bb04e6177c75653db80de01c47088e071ccd4f662129232a7af4f5c29985311b894f5e73b853f1bbd4f563ba871ca7a714742d653d1850a4f2c13f53cfa352158a9e6d38710214f162a093c49d474eec75153cb861e0c449e4c0d704e54f1e8e08138a78b183429185aca7871504357860ca77b19145e3539f8c7a295c71a460f8a46183a9cac013003e040a9c4c30f062239fc9d38e2080f701ec11752bb80de024a8d2d1a90ac9381e1878e058b16021c11747498e92159a701d2b90ac9380639780ec9bff15e41ce4ab1956231ee60582a9055a31ea6fed1b30f4d37ee29992bb041137de8f487509be7138405a81be9b73261c15589889b471c543a94d719ae2368c75e86451d69368e32586471d9935c671d8e430c863922527c57f2131091e1238da31c0237dc6b880492376091c6d18e011bee35c49308a4f0dba1b542a18e051c0e1adc2e28df31a2135c67008df71b724e2401a8d71079a381c29c939f1be646947008df71b724e2401a8d71079a381c9cf81cd149e1b741e084a71bfa000c70182471b460e741cf83df091637ec6ff838d2472145c1a353899c0237dc5278e032712381c1e683bf1ae237f403893bd0ea61c9404b818327294ef61018db8a7670e341a353899c0237dc6dc93891ae20f046fe8df326df14e48c3850f238537ce5278e03048e368c9b7868d1be54e269cf8db90a72293c70182471b464dbc931874f102e166c1038df38d2637ca9bcc067003a02a28f7d1ef23fd382e3aa9186949f36e49bc8a4f1bed37ce6f9827b1c154de61238da3009246b470393791c0a17149cf92650a5636e42cb881d270f1d541025379848e368c6dc8e011bee01248d683bd0796381c6fe8d710a724e7c01a926300e24b3e3a587530e9e46f43928817073a024c1ff85969c0336e4527c53f007a461c3a9879d149d37c696781869bdf01c46f6c7530e4a025a6b1c54f06a5328624b909898a310cc5a8c05706e11dde0398579073d1c3e0388096848f))) (q (q (ReplayFast.packedGroup 6 0x4fe22c0c07b0b01502e29c940aa96f00d4a0b546380de518a956c531255950ae229942aa68714d49a151e18a5a47829a6c1df269952d601c91868c931544324541f8066507aa59c03723fd4fbe29693eea96314dc8e154af8a5a502a99dc4af26754cf622e933ca95b14fca565365824a0a9a9a9c63126c94d3e1729352a67319d49a752db89864ce293ec1dd24f94a760f792daa4e31304938522189864a728cbc31f24411e4e0fb879289cb13948cb54ad807a0cdaa55d4ab295a240417088bca95b0b8c17388a4a95723c448b82e5114d52a61bf8385201d529e1c4837f203947be29f91eea94b125c1dc54a3a3720412a50c3a7016e0fb2a4fc0410296040aa4ec0410a8a0e343da53198c724c624fcc61f05350fd61fa89f8a937058c252549983de13da691c6771a45525e02d836ca92b07240e181a49a47058c20b84c309490fd61fa8a1994320fe42028d2294330fd450c83f7146d286e2c183ba87eb100c20083f51435524e02c81d4a923524420184011425524650884051a11523e1bb838522b552361238e431c2e38b415d82890edd16062c08d7ca9174afc138548983c604e24c1c1dd03ce078c4c154878fce1f1aa42c58b010e133426283b8a90716dc294548189760e8c98584fb0382071425386d907dd51fe2ef860ca8fb1b4c36c86b6a8f71bfc32b547983be062256ac2ab05522b52929c03924a551de2e98256a8eb32fc2288cc2a8e7032c9c64e0f8072383a599cb331669511e68c94471a7551c6032847c8f531ea43a94811a7e62042a37c3750f693a5e0658e96a8db205c2c9546b80ca2b12956c03d070e4d9a5f0c1f717c21d1c00292ac979b51ac5e68a64a8d7113c22e8a60a763150c02393b0a8d3011c3da5229a4520cc2a33c8070ac151961ef8cb89ab335645a254638306025aa30c4b31a6548a69779228a8af0e1c9ac92ef066d081e18f820723ea488215bc5750a660adca2b4d599ab212bc6ae450f8b32143c9315457806a515aa2fc3df289151768ff92f3a5e6025aa2dc76b04a95136a268796a8b30f7c40991bd27fd515e2969186a36b0dfc8da54558aa215923fbc1eb0dfa0c6c3fb924ea8a7101c97ec3ff1a2d04de97e8136a35746ac414545181ae09c2a27c533240551368d48560a897177c06b827904e15126027855506ad494e2e8925323a9347669f8d1d07f6350a9e0c0470a864f02a22c70d0f624ffa534c45d14d113a6349859a89c7138c27494451a2e34ec1ff8a24a88b51141fd944787fa289aa22c4e91a32101c50b5443879a4982a20c3c9287f150c932543d819603aa6c4cd890f3d50ee043858b077550e635984d2a86f2b0455983fb158550d606b8102a4a7494c2fd5433816a4af2a18c7d90f2d1c8e04987230e192f3622b8bcca85f15fc1d9542d80ae0db2a15c10f0dee0abc9744b33967612b459954298cfe05b416d542785ce0b9453e52a38de2199c95154058a6e5012a12c2f3246920be198877fa5de1592324c3870a624fb21a8c52f0c91084641785fa822b013c10a40518e8e01bc0fd91b71706088c19287c50e0e104c2088115016608441a887570efe0142967c0710ae64b3a8f6c72523d9508e3468708a843190c230541f82fa4752a0ec67309410ede2bf83b6a8372aac22e8cf2a833162c1dc54178a5a4fbc95c9186a82b01c404940cf864a033c0368706a827133c0b184d6a823133c26b940f82c612a2a06c4870c5a11faa05c57323c14ffe038857307394ebe9f987cca68720240be882f0e5e4752994ce0b0f99397e07585f9082204b46bd4d898e6203aa6c0c5d1019607dc3f78793025a1d2c3a887c5100a10442fc8d7b884a18f42414d738dae1b4430586b89ad7021404382da9abf18e49a14be980ae0dca265c2f909952f6e113816905a92e2e068825917d2461a3b7c76f0a0608143a591b70ed62f6a3b7c255275e1dbc3a882028ebf00e415d80c9044a1d7c8db876f0e96096428191868e3709e499445819aee357c6bd858104f61c6c6c2830f06222dec5c5824f1cbd1c6e6c886dd039a0e54253936d0e3636222c0c27b061e067c2c04d5f807a14fc8c3874b236e1dac6af8d85237a1db41238d79051235ac12b85090a0e172c2eb82171b12002491c8489073d35ae123800b042e15446ca4d5f848e0aec9ff8bdb84aa07f4284800d04492bee0a58486862f0c5c650864e8337066c57d8bda982f14f42e9918704ae2fa63b5874a97b708dc6be4afb833601d403d824703a2071c188803d0a7e08dc6bb8d6b01922bec6b98d790512461c3a5876d0ed6095c28385cb0bae085c6c4804b009e36045ed8d8d029e04cc5394bdb861e0e3c219837124661474012822e95f703246af853f007a0c7c72f8d79048e07e4187830506220a245ed8b5517d2461c1608241043a0bec17e87530e2a2bec60b804d03ba4e2e93e87190f11397e123830f06222dec5c58e5f16994b461c78066a55f07749684e5f843a14fc01e831f03f208349574e0fa71603b219cc0d10671380629f803d230d160635983028673175c209419b80ea01ec0cd8e4d1af600f429f91870ea61e742c083391cbd37ce6f987fe8b0300f429f8e1d230e1d2c18f85811c1e09f470054098d5e4ff62a086149c03091c0fc830f06222dec5c58b4d04a24ff20cdc07b038e07347008d77034609f40cd5397848e) (ReplayFast.packedGroup 6 0x354c6ae84b11681571666d8c6905ce2c8aae1d3c721ae0ddc86f52538a7a494a404c53510114d0e0199342ab6f089cadb55ab8a7e56aaab9c1e12ae52a463798a90a9eb19cca7a54fb855a53eaa90c6332a41544e3399512a6a718e4a74532d82464d4a96dc67b25b50be617c932c8853137421454d580ae5352ae0c27d0d620a0237ac6f509dd56068fa833094d329a4ac08d3c997f330c663844f197d0b3e04182cf01be05ba885d127070a442aadfd10b2b164012a78d4f11a7556f691c84c52a0554c60209530ab770ddc1c29114ab73150c1a351f9827a47e418a55b782d255c2adac4531a5d17262e4958ca9e353c4561482585763f8a2e4c8250b9150ae0f1942a9bff01cc6ff5251a4a20edaad9c53b207556c60659242ab5f0a14ac2827eab5b14cc8bb55ab8a6e14c481c55a98a6614e429f914cab4f540c14055a58ba217eaac7c2e12b1d568e303947a94e30aac53855a18a7214b4818559f8ae649b2acec03b10a555ae2f4956aab3714e48c35599a27251248335597900e4fbaacac60b0a8d2b56a6c8ad4ab270abc5565591895e33c25ffccdd05562ffaac7c153255d2f9e1568be6aaa3444c89391291e5252dc80253c7870a0dfc8664a4b855a4f1a521ca4314952d1e0f182af2b19290e1578a4295ab2a6caa88cc694ef2b545a382af14ed4cf629982ca999f333c99e8ac0ab1b1bec18d558b8a7e4da2ac4c44714b129be15582af14dd2f760aa815317b9561e60f82a915a5561606b80fe8b931bec2e455838c0e1962ac0cd3108a22b12abfc5511bf5552e37d85c9104a486aa85c01900560804ab74c5b8dee18f430f8ad5149d29a6534954b15812d0e2af85c8960f2d0c17182e7160d2d0e62d82e11685317e333815509621242525caff0552292a610c1e303ba292a5a3cad518412a0654082a917bd2c2e5a382e305ce2c2a5a3cb4705c2317a613d50b05092b6656c82a9184d555e0f886d308da13f2a76c55729d91b8e4ce89f48b0b1b943718585045e555c03f81d4aafb06dc16349d9809e085a4cfc5ab0d7926764ce899f05ca27628c9d193255155ee1ad8448933b0b8c173899caaf30e142989368aaef11b40a755758892120aab9c1e303b2267aab8c2ef05b555be07f827caadb169c2944695903e1a5297cc47125f155ae0708422aad32f1c4db82af1309559e4db8bc7055626caab2c0e50501542e177950aa9c30bec07c82849b73538427e49f3880e31e24eac03f00cd26664cc8db9138f0abc15689c6933327cc4cc82a913a9558e4e282e7133555860e084faaabf07bc27e533d825a333c99e845f1985557600c80270151545e2038a069ea70bec07a81a294fb1b6436f95169487291c1558a4294d729f41558a6a9dc73d4c01a8ee2aab7437487a837b21a54b9625992e4aab3180c12f827eaaaf020c6195555890e00a264fc03d00723e52618cb1518620b9464f4c4b85c2312aa81c0d901fd2c061718b0095e32bc45ce4a918dea1bdc64d4a7994f20aac54853abaa064eaaaa9d365269154fe26f953eaaa3115c65f54d9a9b2115422f8d30a9b353645624c338b0a08ba58bc4af198116ee28985ba959b328c58b82e5186529665668a5897f7043c0868bfaa0d71544835554f855e296a2ddc5150b75315e0aa815318ad2e3e30e8b7c95e32bc41708b8eaa9b01e403b81d4aa97113c55e533da67a34f2aa4c02501fd45ae322916aaa8f54dc46c5193a3261a6aaa2c10905492fa65f48392aa8750a426855358a3e148c2dd47d5aa6a1f529e3c10d0c3e4f1aaa0c1c3088954fe30e936aaa7b0d6c220553b82c20bc4a9cc25b05b154de10082a2908b4dac33482e5108a1a6297fd34f05ca054c97f54838b72520aa9ac1530e3d54ce13182d8aa631b9437191b901fd54be3009356aa5b52f4a62552b89a60f62a94c04501fd549e36986df0c021962a92c4450882049c1b75523865a0ca4220552184be4a3aa8fc5dd0c25547605d81d4aa37077c4cf54ff888e53fc2205519a46612a2a8bc4a903921122945c66702aa1a649458186a5cb4b9434d55158196383aa47d48f229e0dfc89d5513898a49da9e3d3c70c9d5446012801f0175543e12d91e4aa031b4c36f9500aa1b153c2b3550b84e60a02a84c05707d9541e1bb9016aa0b07042525503855e0aa4611550188ea195aa7fc1230845509612d9424a9fb072415254fb821a27e2a7cc4a70942059c91954f7a472488aa7ac4bd094d53ce2a78dfaa9e3114469754efa37204aaa76c35b0b7553ae34287fca38304f48e0864ea9d304a415354e788d6197aa72c01f00cd538e4e18bbd87f22ef208ac555022953860e18446a3db070c27e47f983ba0b9c3fc47e38fc61e2a165c03523da4aea0d8c03523da025209fc2cb050104ee09f81b10275537e25484d2a9bb2ef44e183fd17a12a5e54b8c61055e32c2a6dcd41191a0aac60954d988a62af2a6bc3cb0d81529ea539030a9ab015422454d389821adaa68d4cb1a81533e64083fd193553366508650a9972b0c22e8d3aa993016c21d8370999f4cf466754c78c3e043442a54bf802a52faa62c46d262d530e36986df0c121962a60c0d704dd02663229170812b02640018094a97f007403354bd80ae0dbaa5dc38506691dfe3bf8336906b20d432754b982ba038aa2bc53128ad2e2e2eb8b8a908314dc42053f98a5e)) (q (ReplayFast.packedGroup 6 0x3a3c29583310f2a1e846b18c2ca90f08ec6b74c2d9d1e137426d8c2d1b963a1ca56879b0fd212d43488e538472394a616c52b1d1e4da4a439615265230b401e8ebf0476362a616cc2d1ba5585611d8d8eac1f137c67754878a563a3c9b480371d7e0cdc3cf8755275e4ca4a1ed44f1ba54ebea278dd6a65310cc28b85132466007c1c7837087373b3c2328e8f0a2e14ac994839b006e4da475f83370f2a1e848de8d631d3a374c6e58dcf1bae125c219841e87371194747852b073630b675791b30f360cc21cdc4651d1e3b3c9948d6f0a2a14ac27084dd0a8e0f3c6e98c2d1b9e4da46eb93af1b96358c3d287a10f621e541cd8003066d4ebe26f843319dd4da626f84db0c860cc4a188460a6531194747852b26d147fe26e84db098a49ec68151d38eaa513a74ec4e109ba3a72767c4651d1e3b3a769c4e109ba137c26d8cc11a2a34ac699835b08d20e4a767cde1295a1e543d0879f0eaa138426f87931b6a3b3c025805706aa3a22767c52b007a3afc75480d9008235a4a56879b0fd21e548de851b0a32138426e84d909b63b3c0178ec300d20e6c74c8085010212dc8ee81712a053b3e28d85190a2e138426e804101b248e4017849700d20e6c74c4ebf866e474c757c4dd09be17442064e8f8a56144c26e84df06ea3a3c1c2838306ee3adc744805716a210cc75485d1081a46cc3cd8eaf09be174426e840d0f9a1cc4096814b1b6a00eca1e4eaf80ce00c48ff4e8f86ea144c26e84df1cf20dfc1c48e651ce2015c5a884331cda174474780670062371c9d7840c9d1f136c239846d1c6e191469e4e81807e583a725c4dd09be174469094870819348626e84db1a41103e20780392651383603e802e9bd7174426e84df24c61d2c3e2840c9b6f01e48ee89d49a431a3425a44659d9e392c7578e811c1a34846db84df09b637ac1c8838d1d7e3a3c099864b1ac611943ee87a69bd73abc74080431c1a34846db84e109b6576c76985c50a5a10246f587c2ac2701dc03e83eea8df138426e85730731358e27084df1ac53abe6908db7007638347678531066e1e7c6f5c755296a37aa74ec0710735383670696131d0138361ba8d211b6e010cb0e8ebf0f6a144c2958ecf1bd60dfc01c8e8f16a210cc7578d9f2366103a6cfc751230d103e26e84df0196103a690cecf1c1a3a046908e9d2c2e1ee427084db1b3e3b4c2e2961528de10226cfce0d1d02348474e84e109ba137c2a193c128de367c038839b0f5e4ecc3d18d631d1d585e27084dd237a0e641cd857300e23b4c9e08d9ea8df3834740804928dd58566908e9d1c1a3a0427084dd0a863b4c2b983992c2346f440994ae9a43383474080491a4251041de8ed32afa585c6f5874d24c658446cf4d219c1a3a0402484dd2c2a3b4c690957d1d9e17141c88cf109b65864684561b81b200ba690d6151a420e8cb0d561d87123b3ab0dced31d9e17142708d18ac3313d4b01949909ee1b3ca8195049a433834740804909ba137cb0c8d2109ea580ca4c84f70da2540c0e184451a553486b0a8ed309c2137476785c51a4258547698ecf0b8a586426e84df1a9258547698e0d1d023b3c2e2804908d211b4b0d836700cd586e26e8e8f06fe334ab0cd6151da6137426d8ecf0b8a354ab0bc37509c2136c3dd84090b8a3b3ab0ace0d1d0201242a183bf237538367069613870a3b3a706c0411bd6137c26d94ad0f2a1e6c3cb87a10fba46a4706812d0296392c75f84650c963b3a706d61309be019c7678e0d1c9619843248e8f071e3afab09c4e109be012c02b83551d1d58460ce960f80fa02a2b06c5d704ad572e26695caac17051c97356098ae60e7aa2dc28904061dbc3a5850928b52eee20383ff1775581e2ff860529055816188862f0dcd50660439418ac0707c427b560185fe1afaaffc62d0cb157f667a8405141557ee36983f09bef37dc8c353718c6a111a248c40b0921179629e93708bc317942f086e6abf318c437385e5089157de2ed85d90dcd38fe84c867d0b160b6a71dce3f1c760752afac62b0c5214a2af9c6b92adb1684ab655f18c3a115c32855ef8c5a57b61ad8851282b073c1f851c7a82a471c9ff413d83c204f2af5c6ff0d6d57a66b88bc6abcf18b422355e585ce4aba20ec41d0951578e1788cbaaa4b1c0c23a84f4a9ff144c28b952529fe108c00f836eabc315fc1dd55df8ab21b9aaeec3d707a6576e2a187b4abb311dc27b55d58e0611e427c553f8916334a5a5cb4b29c626e41fb89bca9c710141ff8ba49697538c5d744cb83de132427b80a7099207bc5a5870109960c042d586bd035219c40af92c49697029c264953f16965752aebc1e70631575623b8bd5199210144e2553f85f603e40d54b4b88ee11b4a9f8b4b137e2ea62028bc4969713240f7931f09f61ba45d78a0317522d2aa9fc479178d2ea6aea8b89175216c4a9f8788abab2e4c4dc81e72435472601c91872392039aae9c1e725034a0406040598a2601641f555d18bba107aae7c4c9293157362ef827280b30dc402c83eea99b533418d55cb860257262d586beaafb012436043b38b0e0eca14dc78d0f121dd43be957d05354d1e17e86be9b4707c423c8c858e0613f2077c53f28e503a6077800501d130c66d182029857021c7029347005d2c3e5878c2b05ca32125a2c2e316892c1e5838c3099471be43778ca2ab8f) (q (ReplayFast.packedGroup 6 0x35d66ba93af287a31462198c509aeb513c6e54c5189ba137c26d8cfb19fa19cc24b87010d75209e11d852f0f5a0cc43ca91bd07430e8411a8d748f5b00dc74e87ad066d1f7e11d8d870a5e00dc19b879f0eaa513c6e74709871e3142207c3551cfa103c11d8d7f08ca1c247328d630f561d546e3803504a51c2611d8d7f08ca0e3c7388dc7289e1d4c3ef840c8743138426e80730af20e8220ac4e109ba137c26d8d4706b6347a207cdc71cfa0d54232852f081e39c432184150e9a46a42b385511bf110562328dc70a5e0812207c465081e39b41e38e651ac61eac3aa961d0a5e461a207c4650a5e137426f85d1081e36ac3848e651ac61eac3d38755236610540029186881f14bc207470980ae1f1a1aac20b08ca0dd41c2837f07120d047328e711b8e0f1c1aa8e6c878f3144219851f084248dc9198df91c4636ac0618039182e0a2471b435586aa3abc3e6875500ae0dd466983c71b550e6e297920286ab3abc3e68755008236ac6698dc684171194289839b0a86082c1ba83551d960dfc1c48e8b1d76314475585431d96174475787c5104e4fe4723450f8e0213d21aac37525c6143c6f0852b0e120f041de8d9706aa3b0a384ce9928de1edc8de875510261c24761868d23851c261e592631b2d143e1ba852b06fe0e2428787090086364c6e78e831d2a015c6c083c71b59364ea3787b323663aba384c5130e12364c6cf946f237a204ca054d9f9d2a31447414d9b8ae651bc8d185929b273a44419d61128dd143e1c4837f06ea366c6c992e30a261c2429583bd0a1d1c266e58dd718a2374a287c5c50a1e52f41d188330ba62d446da87091d4255ac714450f9b063a1c346850e90672d446da87091b1e00d46cf880510651c2634685c50866362c01a87089b6b3a942198eb29b27366c1bf83750a361464295851309ba137c2e880431c9638641de8d931bb63a1c01a8057297a367c1d391b31b6a00ba70cc3750d81366e1ba8d6f87824a62669c039041132e602380a8893f138426d946f08121eec3d7420b873611941058d9b04161194225839b1ade171424f8e1909c2137426d833b07960f0465c8cd719a64c1c27a4e1984161194321844b073635bc2e284e109be136c6578cff19d2342468795012bdd382628385609b37127c6b785131b35379e6b18e849b6b030c20a4d9b8b8a366c6b187a12b2d366e6da84dd09b63a1402b838d1b360dba6dac4e109ba136c1c88cb91b37335c6699481253135be2a1849f0a56366c6b78eba9b37190c20687dd101a159c2a88e089adf138426e84db07224a646618cc1290232d2690c01f01fd341e1c886c08f7f137426d84b6893f150c27084db093e379c6b785c508121ee43df87a1237a1fa46b18e9d1b96373c1c68caf077a34846ed449f8a8614ac289849f0086366c2e284e109ba136c68386c108121ee43d091bd1ac651bc6c18d87297a0e8c6694d07871a0e446c18d8f0fd7153c6b186430f871e84a33449f8a8614ac24f944f0e9a46a47238e090c8a467a24fc4e109b617142048db50f85082e1cd84651a0e365c24f820b1d86150c6f08ecb06ab1a3426e84db24c61d4c3f584b48417150c6f0820b1d96498c6f080350a863b2c295874b0e9e4b3c3d087c5102e3a6402186c10a863b2c29584e109ba137c1c68e8906a60d5428285070016166c20a8683275a3aa2105c0351d96138426f817104161d2c3a987a10e4a025c004835500863a243f6c38d0d81082e01a820a893f37846cb85431d96146c28c85170a56137426d833b067e127c0b88d691d861a3425c87ed1b6b1d549314d6989ba136c26184c919a1127e6cb80351d96127c1de8e991a1b4b3c931449f9b2e3b2c27084dd1d860f5c7258ea9093e2c741d18b20893f35a426c817f1b6a540c06c92390756127cb054d078736150c765852b08ca341c1e583c11d863a64346946f237a204c8e14d078736150c765852b08ca3b3c0b88d071c323b0a683c4dd09b606848ff8e5d0d1e341c25f8d0c9c33137426d868d09721fa440c82330b3615d470c4ecf8736011c2a18ecb08ca138426e80a900d201f474c8573074246f44099211046e3972747c38f0f8f01041e3c14b00cd0e6e1e3839b08ca151c7678dc71cf23594747851309c2137426c84db289e1d2c3a987a1237a1f7c6b18e9d1cca39a41e1840d1ce20e3c6538cad195653241f284f325bd118632385e4881b137c26d9420878f0e6c73c839b08ca39cc74784dd09be136c6168e7d078e39c4321846123a61f6a1e3ce8f1ce630b473e84dd09be136c1e38e6d0ba210343e391d38fce12d4348961e878f3a3c7398c2d1cfa371cb1183c71afe474c28b8e8f09c2137cb108d631cca10ccb0b841eac433a3c6168e7d078e35fc26e84db0f4e1fa425b817f2c41474eb0784331cca358c8e987aa878f136c1e39625ac1e32a42348cf2ac473a3c73496231afe0f4c74e960f0f5e10cc3d18d631cc9588e7478e73185a08ec73e56219b563a3c28b93851cca371c6b187ab0eaa08eca278d7eac3f08e4727561d806a3b3e11d8d7e985b138426d85c508121efc3f48d208737119474785170a563b3c1cd8c2d26d20cc43ca961d0f8a3abab0ad6150f761e5c198561d8f2a1e5c3d087bb1ac658547558e8b1d7610cc20f961989c2137cb0783d12c2f0e8c689561589c2136c2e28408985b) (ReplayFast.packedGroup 6 0x248429d8337006200ba6cdc3a30681347e3288d9f06ca0ca406e820b09b6111436b86310f9a0fbc1d783a30a5200641a28cab12411f360e583e50951037632884e109ba137c26d80dd0f9a351c68f8d9b1b3f110c22081cf1a0b1b7c1f847cd89be13743e68d2a941f321431695408f9b194406e87cd0882341426e8a0e9a0b194406e8445038613f436984f7039e110426e841506b60fbc66083bd19551f3632884e109ba1b4436f84fd038a1f341f78d148f9b194406e86d109fa070c221832909ea557c31a86310f9a082c26e841509aa250c6cf47cd8ca2137438084f5098e1f346828a0f882a0d6c50740dd896a137427089670ca20374682835b1a29341627084dd1a0a070c0e284470dbe0fc468a4d0589fa1b443698447282a1052681c35d0b720fc2655c65106aa340a507ccab141e10146824d039d6e0e0c73c496789ba1fae3f58cc0882b138426e8d1481bb136c26e84b709b61374328820b1a06136c26e84e11a3e105426f8d4712ce0cb4a508dab01ba45ec2114daba6e2214436f863107d6367e1d285289b37105425b4d9787d60fb436f8d8f839e11226a7c1cb0951333626f84db199a353c2028a2c9aff0fac1f686d925ed29f625084a30db24c0a3d9c16d2521194610586510f6635fc53e8d8789b6360e6618d3b080a289253ec4e109ba136c68b89491a66252c1ad8ced14fa105ca414d7f8f6635d626f84db1a591ece3d984b50f66137c519948119dd358e38084bd2ac253d2676c3eb07de10cc1b281cb0fbe12a260dca7d07d51fae51184051a691f7e33b867b0a511ece235835509c21fac3d98d1b290233da3d9c355089611b423587eb09c21ecca4087de8f6711a467d46518896194460d8ced08da11ac3d94cfbabfa32a23d9c35518e633dc3d98aaa99db19441d04c2d8a7a1a44ad24c1b8ca2583a519c4e109be344a328c6510746137c51984e11a2528ce519865107460e6c270846b1a3528ce32883a308960d54270839b08da1f7e63e87b3156519461aa84b50fbe1fac32848339aae209e2028a328fd711b422586c909ba06d43618d37157e322415794cc8f670abc3d947bf9d120ddc73c465189ba136c3ef8d55096a112c1aa87bf08e22b3c26d84dd1aa6325c36481b50d860abc3288ca12b191f7e25a84dd09b611ac3ef8a2e8fcf01243da47df89b612d423784dd08d633442028d528f9b137426f8cfa8f7f137426d84b7896e354a3dcc4db09ba34ca3d9c6c9036a06f436191c48f4f1b7c1f18448896f33442028a2e893f0ab48f28c1a887710ec1f281d4881b0054aa443c7a92232b21d0c4db19e50e6e27084db1a2d0d563d384b7093e1034232835507420f1c6bf88331cd21ecc3dc87c50fbe10cc1cd47b3874220cc734807d078a35942e284e109b2136c204837500ae00fc4ea80a9029a05148ff81a10322075472783e50d1e33b21e3c7a7093e103423283550742371c1d08deb078e39b225bc4b70f4f1efc24f44b7893e103423283550742171429784df1ce6392c3468e6d1b3610cc73487b319fd127e1aa85c50f4e127c23284e109b610243dc87bb0f42205425b87ad1d0d1e9e206846506aa0e8410587a6893f103423283550742082c24f87a786fe1e9a24fc40d08ca0d541d0820b093e1e9e9bf8e64893f0d542e2849f081a11941d0820b1ac61e9c8d987cd26fe1f7e7578e6c8f9b4dfc6ba8e68881b11941aa83a10b8a082c27084db081a1f3424f87e70fbe1fac6b187a50f7a10223f5ce651d06010c1a447e78f9a30b23efc52f1d661fac74347cd86fe0e24742440d86aa17143e6838908ca190c297840d0fba20342b547cd88ca0d541d08e710f7f082c9d947ad8d1a16621d0c52f070a58521cdc4dd09be0f1424b8cfa86ab11941aa83a1073614bc73e838526d23aec26f84db06621e543d087c5096e3abc7458eab086612d4b0c84bb1a5912d626e84df1a550e6e11d83a108ca12d41cd8465070a209c23283850fbd0e6e6bf8e691d3a0e6c3db44b786fe358a25ac7ad06aa119429784dd09b60f0c3df838506621e543cd87a10fd2358c25a8e871b0612dc0c18e52896b11941c2852f06621e543e28eaf078612d43d98ea4896b0e1426d84650a5e0cc43cd87e909ba12d434883850a5e0cc43ca87c51d5e08e43d98e568f7f11941aa83a10f5a0f0c6bf8e730f9a1efc73247cd89ba136c1bf8d630f4e1fa46c384b68f7f1ecc7368eaf0f9a0e6e3aa839b1b8d1ece1c784dd09be10cca1683a31a550f1e1c783c68f5b0e84232823b0f7e14bc3d6838926d235fc7348e9d0f661f7420647bf8742119429787bf1ce2363c1c283310f3e1d549d747bf86aa0f0c1d084650a5e0e249b4840d1afe39cc3ed87e70f7e361e0c1961e8f5b39c46c78e95070a1eb21d0c35504160e846cb83cd077e361c6c78e951d3a1ebc3d1834727660dd46f34d9787423aec6c3c20b26fd0e861aa83a10712082c232840d0fae1e846b193b31d150e861e683bf0712082c232840d0fae1e848de8d6307423a749d98e8287430e846c34c518e0613d21aacc5106a9364e17392a49b1715fc2944c518416103e02191ba86ab0d542078c5108ca14bc9b48ebb09b658926bac4971da53146628803d006e521a628c4650a5e4da441387df0afe082c75f83370f2a1e7c3d087551ac616b411d82391aea363c6c58c511b05))))) (q (q (q (ReplayFast.packedGroup 6 0x112c327883f0f220c6c64b443d878e0e8426e84db087a325c26c8d52887b0e8421e883b10420f1c36584dd0d86136c5a18d52887b03742f686c90d86193c1c4864c878f0e8426f84dd078e352464984d901ba10f42a08e46878f0e8406e85ed0d9213740da81bd0d860f1c225846d0c9e20fc3c886c723822a32363c1b50d860c6a1e3c1bb09ba33341e38cc089b303742f686c9036a1b0c2e28ca0887b06ec38083a10c7a0c5c30680dc878f06ec38083a10c7a0c5c1e380dc87430c5c0dd843d09b20e8221ec1bb087a1b4c06e84dd09b6355432a95ef096d136621e86d109ba1c0c64c84b515a20aa49a98c1c896b11b408f81f129ee053a1d0c1bb074210f626e84df09b6351c3818d4a87430e840dd86d301ba137426d8d550caa57bc6688e45071238f21d0c3170376037426e87030e020e846668cd5078f29f430643a183761c0c26e8d5708d2209c66a431783761b4c36880dd0bda13742ef85dd07420f1c3818701087a112c18b843b06b620cc1e3843d01ba17b40dd85df07421c0c380844b062e11b426e84b523ca119623282af055629d2232c465151912d60dd83c70e021c0c06e843d0bda177c1d0844b062e11b436484dd037a1b0c327883d0e6e1364546813d13d90c5e36886c909ba06d436184df1a9a324c6a586c7062e137c26e8c930f722b2221ec3a1087a12d23dcc2ab251e3062363c4dd09be0b7c17382e3167a460c62944d98bda1b240da86c3149d10f60dd83c7074203742ee86d30da210ec1ad84450386073c27b83ef087a082c1de8caa887b137466043c789b60e8426e81bb0da21b4c06e85dd09be351c21d835b096d0e8621e81bb0d9e1b4c06e85dd09360e8c1d084a503960fc426f84db19fa0d6c1e3443d83761b3c36980dd0bba126c1d183a1094a070438184f71b16583a1d0c1bb01ba1b3c36985dd09360e8c26f84db074210f467e449b87d61f341f7443d874206ec06e86a90956137ca4084bf1a0233fc06e85ed0d8e06d436184df165a31d41738319254248921d0c1bb01ba177436986cf0da2136421d835b0f9a0fbc24d83a319560e841058ca887431aa436a865509e20e8426b443b9b1e0fc21d0c35b087607b424341bb81ba136c3f58967037617741d08d9706b6360a1d0c7eb09ba136c1d08d328377259c3f584db0f72306c5f589490376520c67683af074614a431a8dcb0f7d06ee26d87eb087a1ee469d81bb074633ca0ddc0dd0a82151425585ed0d8e06ec0da84db19e6130c26083d5166a34fc0458de105be0b946268cb7846650a25f5c9670fd6037426d8beb0a8a29f496b8cc297d7259c3dc8c1b0fd6136426d894917d5306e196832b0652306a5f5d483196e347c3ef8529075e0fbc0e98dcf0dcd1ee63f587b8887b1fac26e84db087a34ca53ec0dd0a8a082a21ec9670fd6037426d83a114fa35fc19685dd087a0d6c1b284331292330c665930507de19ec3ef8dcb17d615041e84ccb81ba16dc5f5820a87430e8c3f583a092cf35d43f5cccb09ba259c2348deb29021faa6f5c96708d6362e236844b1a55259e27e81c3038a49644b384dd1982520465449679b1610144b3948119e9259e1ba89669b3f0d6c6cf4d8b89ba37aa55fc4dd08d634dc2368abf089603742f686c9036a06f43618d8b191137ae5119481141534ae06e85ed0d9206d40de86c3155631cc6c58cf69997137426f839b1a552b2626e84df19260abc564465181ba151428984dd09be332c5a886509bcf176c2ee949a9bc34c049124ddb82da19fc16c4dd7909a1e4418c48518c5a11bc4284dd3881e0e4a650c31b194219326e7c6d7087a1f326e5c1d3039e13643738dcb06b6136c1e34dcb889212741f54dc7ab0e326a6dac51b0a4e18326d6c5410b59362e15791c0995715141a04833906633525f5c5450f6a00642944b5f855e319a3dfc5b906ca0fc2328c7bf070a0dfc7324465855a2faa105c20b1ce20e2473c4417865615046c54355abee17742ec81d10889082e1c283831d6d037665583550ca2119427e81c7038a070c06e84f509762d7c10584d9125624a465b8dad0dbe520c20b84449b5b1f7c37383ef0c620ebc2944cab86aa037432884651b5613d2232cb5f06aa0374328820b09c21b443679523195611946d684f70382070c25384a5247e105c49b85290752338a6d6c0dd06aa32ac6d5c4e11b3712ec6714d6989c232d468c8405142d119665584e108ca32d2655cb5f06aa0374328820b290233341a0865116be32ac666c6d30da257b265bc51f0a420d9468f4cab86aa0374a408cab19512d7e27084df1a2603741aa839ba902583a1aac39b06aa137c26d8b5f199a0e6c32884df09b632da666c39b01ba194410584df09b60cb4666839b06aa137c26d8b5e999b34b420b89491a3d32de6cf8d2c96bf0d6c696492186b64be436f83ea87c7059c017435589b613841aa8465196d0d5606e865106aa082c36581b50d86136c1f1832d199a105c23289212906347c1b287df0a520ebc1f78b5f0396129c5008cd7195a35a49388c692b8a552caeb858f0f1216343b192aa9a3f520c1f583f1075e073c9b8852888cb082c1a38caa87c7137c26d8d2d01ba19446cf84650dbe1b641f1935d0889119606e8d1f039e0fbc1d881230ca2367c1b3832906aa082c2328ea91d5e46cc3cd8d9b06aa119426d8cab1cf2) (ReplayFast.packedGroup 6 0x25c24482e526da2e2c74f483b8aa23ad211ec2890479084e3b581f90ba603243a38707042651da419d1ef1ba9209e27392c290434afc13947eb8a2e16b23e6c5d101964ea2166c2cd04e51ee69d58ad68f5314fca59477b8082586a3b7c1c905b11cee378815509624aba39bc2e1245e054c998471f8cf254ca38ac5130a3e1852361c62f0cbd083629c820c8d1355ac6af45f587224b8a2f2c907120a00ba2ead353090516565e382af14b9160609d81e325c115de068960c8a1b14cc1024461840a1ea4a2443258afe0ee2189d10f06fe441a176c5811ad90baea7781d4857b07fc11f42b387a657841ed42b1aad64db413f42578a7e14cc86b42218a6e14c429d9176842b14c4ad9420d806a34320fecaab19de115c67b41798a260dc2098c62f0549033e12e82a0819b18bc9434091a59a068a028c311060a091c6b28dc5057a033c7268231046e08e417d82fd1c2235f473d93db026239fc0288e35001f15d4931874b236e08943a788170ea21dec3a987250ed6483c12082430a7200d40074051826239fc6e280cf1c9a08dc6be82391cf6498c3a58539046238442ba8035048e07e418783111c424ee439d8e6b064a1744028400f8aea0b0416185d30512095c007800b019a20e40bc809103ba076415840918122079c57b4131819e39341188e11047239ec2ba82371afa4f6c6e282bd24c61d2c8db82250e9e205c3a8877b0ed6091c9078241048614e401a82fd03f23594182831104ee09ec7108da91c6a0b0416180c90512095c28685d50e0e01340bc8177026247220bcc1bf0f1e1ffc0bc8bf3243616520bcc6f10dd60aca067c2bd1b8a091c18780cf1c22381411a82331cce39ec6be85730a72498c9ed803524da1d4c341868f0e4a39fc36480971b5205c41728279047a1b0c71a40cf9b8a091c0fc830f0622033c15d8e21277201ec73593db006a0c940bc8e7f2896177c71a8da904e605f40658017003e080c3a587530e0e1cbc0278e9701ce398c737812d25a105e606782bb1c4201ec6e2803506220c3c9dc8e6b0a7a094c2e88751100a1dec71a817903fa191473b41fd8bea0aca0bccdc5019e0aec710807b06220c3c9dc8e6b006a094c3a9872f283e36a406b8e3508c239bc123874b0eda46dc2e8853d064a4f6c0fc81790e8e083c1114179848e141410f8215022a012c7478e62819f0c4418781fd1c424ee473583251b8a01ec01a93db048e07e46b283051c6a080c3a587530ea246dc39287850442089412182410aee17941068291051e1c5406780c304e6177c73f82ed02f206fc3ff83130d120baa176c2ed01220ba434481e710a9179603d82bd1c6a0c3c36a83110dc239dc2f282790e6d179604582df061e071c0e683111b52068c0be8af483fb371412381fd1c6a0a2410285010edd07f66e282470e961dac71a828928b600140fe42bd848e0c3c18885e5057a2dca365d39b0aa746dc3a59262857b17946e285531afa00d415e4553846608dc36542bd86220c141238d651b8a179471a828904062d245ba874b0eda1dac4d98b8103ce02b42d886fb0f72095c0058157019a085c0df871f0aa61e3c40182bd2bad1ee605681e70a0e19ac2ea82170d9a1ff4401804d0f121d9438f95d7057e09222f2cdc5061e0c447109389277201ec98d826d1cd600d46d485cb0fde04b49cf85e48e77030c1878311277209ac13a8e6b019636a239bce7f0cb219145ef46cba7be3932364c03302fa025a363c53927e2498a230c30f062209ac13c93cb1cfe172c23046c385123882354d1b90082528c081818f23b919460f181e713291936198925527f112de0fd806f0e0d127e29e93fb2b49104e2e8841289370f0465c44158966077c98a439b82c607bc25f81a6841718b422041b583be1cea06ec0dd073606d427084df041606d46b44363814e0f6a105c4691a2503761cd80dd04160d8c21d84bb082910ee25a854509ee13d40e08703277e126a20ac20b01ba15142074363836a1052105c1b509c2137468a820b073606d406e84e1093e146428d85410c9a07040e1865109ea126c36886cf094e12dc20c8ce3088e0f6c65a8363087519461cd81b51b5519361cd81b509c2366c27b44b7836a28ca24fc1b509c2137c24f84b71a25136625f9498896f03742ec85dd0bb60e6c0da84e1088a07246cd84a4893f0e6c24f84b58e0212f427a449f89c203740da839b0c1a1c0c6cd84f48937129436784f488e312f4083443d89824c321f1c16b07c510ee01f8e0c8737136c0da84e11a2d0c5e6eb869683771f7c20b84a6836b06d40dd8317199a0e6c6c343a1968210144d44317873635d20dac3a1062e06ec36986cf01ba19540da930b07461aa41f5849b265218320dac0dd03761954225839b0da217b40da84df09b633f46858c77292232b42388c5b29d2301a1e3c48709020d6c21d439b874206ec1e3844b29021c0c1cd846d1a550f1e1d0948109be33bc06e831703761c0438183a10c1a29f4a408ccd19510e860dd843d0e020f1c1d0863d062e0374306849f157e2b2423b8650893f06ec21e83c707420c5c26e8a7d093e2b240328650893f1b4425a8ccd16be2a7a21ec4db09ba06ec1d083c7096e137426d84df1a8e1b4c368835b25f210ec567956b093d0f1e1d081bb01ba17b436484dd036a1b0c26f84db078e351c21e8cd1199a)) (q (ReplayFast.packedGroup 6 0x32ac8f7902899572464194832b1956454c1bd915e99572fac0b1c48b06560cb44a28cab2626058c250895903821b3c27c8ca097d724641938329228645541bd916897c32fac5f049199a02562c19383290656409480e83df072624641f583ed10ea249436981c5080e13f44914d13864e0ca41c94d0d8a664512680c32720260ca489a890d228a434c831854f0a6608143a5874d0eda46a48d389d88edf096c15182a10dae1dba67ec703252d33b636b86cf0cb527662aa89d89997196465cc6d70d7132b62d583d09277132405383d2912b0ca419684db09be138449e8895127611b464c496186520cb4086810f11ce357c4b0493f87fa101c49f4cab86560cb4a0e4ca1916212cc4a54c99823e110a64bc62d2a45324e0f895d498eb11d446a4c5d85ca1a6a62dc1c90386069a629c1f109f5058e0b19312985711742288c2b12aa18b44a04c2d86520cb4086810f11bd30ae22584512a46250260ec87d1296306e203895291bf237c6af894098333e0c7c4848b1f0904fe09f8284980f07b46934beb85ce2b825f0d3a515c12e4632a87049717182432e4b8585ea496a5bac2a716e7156431c8b5096bf0b8c34d4b4f8ab218b45a8457b8af615f43734b49aa9a54725a2c5411687177430a4b418b52168c2944b3d85f606aa596c62f16131bfc32f4af5892e134a576c6090a8d2b365668aed16120b9c62e4aed85c22d12572c19d2931183e28a860e95bf1c0caaf4ad79702299c1548b9c95a338141778c2a959f17742114ac98dbe1b4c32f4abfab5256ac80c852d202d2a362ff86050a5129f681886452069026604c916c8247048c22243738ab218b41b94a75806e0cda52ec03725e917ee92b85fa949f56042cc4a3383e213f24f6d47f04f9259e29885510efd241e29b833092073fdc3218ffa91ab1c0426384f482eb05d406380ec907f0f0c9db483d8d5e36b241dc11f0c5a11cc22248338aa24fb2404c5e108451d7e2a286148e8b125c21145c3821a4f54a7d439f85c248ba129c15305ca062211ec5150a46185206cc0d9120e396206cc83300a2071c0e682df01b236bc1cf8253047a05f40c08d8d0c823ac2129c1a70c82068a11ec25305be08f436e86d50b861af42d58ae48b87094c1cf80d91b5e0b7c4198051061e19043578d8d1d7200cc6ea823f24c638143a98e930e4a1c3a129c39f01b236bc16f823d1066014418781c7039a170c32082528b8703646d782df047a0c3c0e381cd1d62069c0c08ae0873f03646d7823d061e0c4475e8dd5007214f42e191870e961d443aa8805073e3ae43478809172223545c28b4f1d3e4eec71380c90ba60aec3af439f8b8620fc1cf45c385be20cc02886dd0daa1aec35c854323ae1b7416f86d50d721aec3418dd501b236bc75e823d1066014418781c7039a36340d1817d15be494c74f93bb1c4e170c15d8e14873f03646d782df047a0c3c0e381cd04a74e4c6c640d99baa0c3c11e83112636389c4198051009203642a282531d62510432083491d7236347498539006a0e7a129c83300a203649308545047a0b7c36e81c7039a12ac1298615179217743498e9f094a3ae4a2183bf1b1a06a4749818309162bb2129c83300a2036493082df0dba1b544cf40d9847a0b7c36e86d51d7a036475886bb0d222f2206cc83300a21d1474f80d91d7a14f4187823d06224c6c71385d305be1b7436a944122fa3ae435c8d8d0d1e2e4401a82530aa623545c28b4f049e1d2c3aa875fa72e38523a2cebd047a0b7c41980510dba1b5441d8eb128823ae435c868f179108f611e8e2727763a7c3a28eb1120e39643af8daf04f2375475e883b985a14f4418d38710611d7e6ea823d1c4e4eec74f87451d62241c72c8181019600e46a84745847a389c9dd8e9f03a2074c0e381cd0ebe3af42e887451cb209d46ea8daf1c7614f401c91870ea220149fc8eb48e8b1d7c75e823d1c4e4eec74f883300a220f44818eb90d1e20ec6d787451ba920ee9e5851710751d162e88744920720f441fc8332782014241ec75f1d7a08f471393bb1d3e20cc0288d8d107a3ae4a208daf0066507c396875104a6375241ec75f1d7a08f471393bb1d3e20cc028868f0a6a4d0c6d780492796375428b83492b3e3a4a3afc23d1c4e20cc028830f062219042a285df1b1a09cc6ea8017235a0d2475c820d1d251d1629e80391bed08f66ea89071cb2093441980510e8a385411e883d1b5e0a0c01c86411b1a01bc41f85010ebd20f672c8e15057620cc0288327048e1b7418786d528823ae411f91d723b214e42ba86410a26146caf98ebd1d6a174c347855112062f8211ec967107a08f401a8d8c92cf241c126827c847b241c72c87451c2a0aec4198051048e074436e81d30daa071c0e689672886498435e8e3b014e08f24b3c9071293093413f483d838e241c72c87451c2a0aec12381d103a6073441e47458e8a00d41198d8c90770f2c9324745861e381474982351d7215cc19189071cb2091c0fc853927c2461c75887530eaa1c944a48ebd0ba620ec3a249498a7220cc02886411b1a01c4364839f1b5d241e11c8eb9046238546ea82371b1a498c3a788170aea478475a483fa30e1d2c3b591b700de0aec1128b8b243a142474f8e9304b2177424b80c3084520f6a2d8e3a8aa7154c9ce439f80e215cc931926d0e961d4c8de8725073e) (q (ReplayFast.packedGroup 6 0x25fc48b86fb040209f413f82bf2bae1e3439a81e701ca03e444f8db5069e23bc08682a902690afe48b81e7117e02b415c830d040252ac07c889f1b6a0d3c477810d05524c9cac682bb057e1e3c70d81be9297101c489493383de13244a248659212080413f85ed04fa039437882e31266252c42687912bae0c6443481e301f221924a5c20104fa039413f85ed12660b8c378866903fe1a5c2c7823f129621a40f3808b117e0b8c3788869015a4a024a9c78f0e52030241cc2c710720b224a5c0a71251251638184fa92670b8c378866903fe077493e81530f1e1e2c39e881f030a24cc34b48bb9176225c4a2493b8402230c477827d01f224ea4a2c2e7114124fe100834e927b00dc9d0493b91b20b9c4514939840207fc16b82d50dae53f2499c58f1257022c11f4839843e20e2492d55d047d248e08482a0923b18649b5490d85860a4c14a885491f3186415248eb916e0b8447e48e790e621c4170886891bf079cac64471a46611c2460c4bb077522ee46388d305c62312458c2e32bad227633492a4913719cc35d489989621a6244bc20103fe0bd419c42bd8b56029c15e432782da0c9a44ac20103fe0bcc924489388a23522443c6530caa1b9a441ccdb164612c4668487d96e64a1a43ac5510a66159a437cbc3080e26fa433c6df0da6195a395c62b0ab516be11b81a6865b08c416e432b85ca2e82194c1df03ba076c4f74327840207fc33f82dc863b07740ed8872837b006c0e780b701721dec0a7402d97920b9c574401b865a0c74486889d005a06f423d84751132078c4b0895300364a54ac6421388f20c9a00dc1bd113a084c016801b08f20ca44b98403110d0ca61098401113a00b40de801b08f2220c20282128037006c44d8213080a219a193c4c719f9084e00d8327112621d40de821308f21caa193c06500360c9c44c801b0b5d0c9e0de8327065211d41c9401b837a227400d802d121a11d4154832b10de23ac20388e6865706f4194832b0f06073c1f6887c91131bfcac1487d90fa227401681bd08ea24fc49e83ff12e51cae39589228ef31de43a640238db21aea00dc023025a006a421c70308ea197a400c30702aa4e2a3c1c62f054d1cae20189248be31bbc27745af90ce101c44d41bd837a307200dc01b00cd06f646f81bc8427227401641bd983a256449580dd042622c40de832d923a254c202887c837b0cb419581bd11f21ecc4a281550962199c44486eb117624ac0328897185a07642d7893911820c3468945af83b230b4194832b07da2304055830d0b5d16d636b86ba89c32d7c8d7924e837b24ac60e8213037a22c218ecc1b10f9084e193832b127506f64b6895902e20cac19681bd095632842588945262612840e086cf09f506f60de81dd121906f627081bd112a24e445d88890dd624ac46082e50cd2054c1848327065616d440188010e7e207c0c4893318b906f627088bb05ca222437586691256054c184831d118221f44a981db015a16c42d781bd1006211439f87690f0617c40c48d15242a092c9a7806f0066031410f82130e55138645d88890dd619a449581530612076461688c109c224e42d780ad10f916be44e832906560cb4421894b2902365c1f5895d0b5e2152270c4e11a2526063be934f12fb0934140497783c656324b6cc1d11bf237c49548bb91120ca419688ba91bf0c9c19584c7195922ee30e861f11bd222645d897712fa101c44449338b1e022c1ea48bb9266353445d84bb12da131c4c0866709560c9c195888903b634ac1ea858f1b262432695cd4d117612ec4b68155098e260469584ab011657944864d4d864e0cac49983d11a9708ec1e9492590ea101c4924d49821e52226a3c2ef04b609f2695c6ed0dd625f268fc2f12621257626f84dd12b93456172924a9a2716d46f947f3814e2cf234ac6950fe51cee173873a84b3175c12c4d0d83da068c680c1c9029d2556a18833292830e2489b489d9282252c44e844d08960c9c1948d00928322744a0806512a92fae0f88c9692ab22744a0891d08a6368c4aa49419282225c22a891c9283112c689489d928222742258d0d128122762258beb112e227422e894a917722ec2648932992f1c0427e4c2b9be2575a214c30708521e3c93e489d8896325c194832d0886548c5f5889d03861b4461584fd12ed3436a9186d106520cb48f684429a030e4c48e4cab83ba05540c346998cce1bc434c4beb86520cb464c4919a65e4d3a3aec4430a4b1b448f6434f8c5e0a8a1a6c76d13b1096606882bb04b21d7490e433982c20b520b1c37702c500b6016891906ee0ca40b1c38522ad00b619390131a1a0cb41939141005a03442eb901303ee0cac89e8329226a246418e8525193e461c3a587c5067210441a6834f02c61d1a292c3270a4a4524194913521a634048094525864e00b4809853d21a6081419683272282175c3a8880527f245121cbc37f228900b61939013215600b48a4832d064e45042e8853d21a60e5c41885f8872f0c9c322914482c70e5c383402d864e404c0b1891906ea00b464f8f950a4a0c9c19691410196008c00d91870ea61cbc9fb4525864e343228cc1f70a7215cc9a59186805b14940168519003609e430a8105099a24aa0b1c32706560cb45f58cab227a058c8a04d01840a1d2c3b69063009e155410b828705121d648554cab865a) (ReplayFast.packedGroup 6 0x575c35d878d0bda20dc327844b0969083e0d780b1041e253c202821f0483131c25e892c843f1c04293802b09ea13ec23a846b0382247c9198106841f083c45f89090166076c05681af01621c0418684dd02aa087c90d878f080a06fc6d1824109ea11d42358bfb112109062638928843f06bc2d58930841f242405881af0426083c1208968841f242410f815301ba083a120c21f02a61374107894e843f06bc0588213040207fc92488ff11f613740aa820e84271c04958420f83b602cc45f921b0f1e084c056830d037e09041074213816206bc0ff82131249083e45f85b103b602cc90d87890ec6208c05682490f221bec10081ff035e4924341830d03ea223c446885d043e249c107890d10063f54853866b11b1090605881ff035e043408788e108d608fc46a955c8167090417081af016202cc9aa8904816708040ff81af2492542c0594241840207fc0d79249016600ac00c8241063a235a120c20103fe06bc92488f101620904447810d055223fc45f81db015a08040ff81af24920c34ac6878901ba0ffc38c88f311ea0554a4088fa848308040ff81af249202c40f892d511e502ce46282e1118d02c64568241122a02c410081ff035e49240594241816208040ff81af249223ac12080b31171090610081ff035e492405882e111d623fc059c40711cd02c605888ad016623a4203886c816722b4059820103fe06bc92488ff040207fc0d79249080e21c2059c8ad1166136c36288bf061a08041209041058202cc2d88245122a48243c781bf05164112059c2010482410436282c3058222fc10f88ad1166136c18680b304a2092c45787670eca06fc14b86cc84a306bc12885ab1209094645f86c5016a3ee40d78683004e07fc11f905d0a72166c409881d237a1d546ff8e0120aa126c82840b384020904820824f04a21b1416182c1117e087410f88ad09b60c3437e9209058a1e3c3c480ad01661cf43fe86250c4241747dc8539115a22cc36281af0d0607d4385885f0e1a218a310cfb9035e07d42d5823b1e0e00d44318722858b4824121d1eb0495090636288bf043e22b445984db035e1a0c186820103ea090c120820f11763f5446586fd24121e2444f885b02a60b142d5885f0ffa429c31088d98a721c2a44fd2090f1e080445f88b309b60c3444f81be917722fc120824309b60c3416088af121922ce0f581df114d22be37e86f9122922b610081ff035e492447e88b7115a22fc4898881065225c41cf80ad12a522b60d781ff011608fc2d5892e816302c448988b7125e08048f2895f09be07740ff81af249223f40a988bf0b5608fc0458881015a22b43c795d70dee0d3c4ba48ad835e22fc18682010e7a06fc0c48109115d02c610081ff035e4924058815110b622cc452886902b60ff445a9271115922ce0a8820103fe06bc924815302aa21c447d83fd24e223d242dc20103fe06bc92488f302a622aa0d9c8f102a6229a058c8bf116602b443988bf116602b443488bf0d8a22cc904878f0e7a090405880b3015a06cc38688bf015a21da386cfb9040241040d7868303ea07fc2d5823f20ba022c2ba8539030a216c2cd80c90072205c38648b3835e22cc2d58931080e21da459c201035e07fc11f808b117612ac45948bb91b222ec26d8201117e0c340ef89230e31236639c878928f2482445348af854a12ac96446c5915e1b1448988b7117e22044b8921523d60e7a362c8af0d8a232e439840712291b1636288bb90d2101c45c46c5835e22fc10081ff05c2054c81f907924121e243b1877d05921b143368249015a21fc83e8877051216ac260886d11674b2415148af840207fc0d7924911fa21c420388fe863b09f492380fe857f03740df41af857e231c18e81af057e22fc10081ff0de222ec43588cb11a2079caeb84df0b621e3c3c48763115e054446c82d50546247446248af917e21ac056830d040222bc44bc923037d0c7615f88d2835f0afc4698201057e479418e88b3112e06bc37888bb06321e2446cc763040207fc0a882d5117e0c3443588c311a2231490a85b10cd20b043fe88230522425a459c20111a622ec70f8df51c660a244614897857e234c18e820123ca0afc45d889703ba49f43c787890ec622be45f830d040221ac46188d1015a16c40df824b0526227e1479096912f0afc18e88bb0de208048f288bf10d6230c46888a12bae16c444b8789124e4dac462431d918e0afe45f830d040200ac0ff801904fa09fc15f889f122e21cc48a88f1015a16c4376832705ae0b5449c889712224db4331815111b2229c26e831d2612243c07f883b1b69227e15f820104fe09f445f889f115e255c2d886fb040207fca5582d502a20b5c331827f04fa0c9c9b68939117e0c34015801901fe36d449d883b11ee22cc0ee82e7111625940569308916722fc1868869116602b40f3930892af22e4173897e924f1e243b1878f061a02b40f3882305330a640df48f789be13744ad48af81ca080444b80f910e223fc4478db503ce0d3c46b82a9021a56343c687350269227e15f889f112e23da44fc2bf040209fc2f6895710ca1e2c40f88af113223dc193894290cb1bc4aeb927d10d10afe100827d04fe22fc1868865122e25fc44586fb015a079c15f95d70f1e256445e815301ba10140df892702120194150889f021a23ba4acc8651116)))) (q (q (ReplayFast.packedGroup 6 0x114c696432799ce0ffc68442f78b2a2e5214cd20519dd0a56ac88b2a815f02bc95e4253814e06aa121c6df0da616e42db81090cb5087e5808b0c837f509c52282e3148d06ce2cf85a5108d042630486010a51040e38d80d70eb209e40668102805714fc01e85fa803309cc13782772851004605880110032222c17e886a8033004443c80b100560bec17782fd0032240445e897f02a6079c45f80ad01620b7c18682010b621bec917878f0f1224d43b1877d104648540d9896f09ba1d5c33681bf121a1ff408488f911dd06cea40840712f100ae00888bf015a21e405882df11a60c0417b88c7114223140f388d10b621bec917878f0f121e4446487630b56208c11b802b09822332015c66d064d006605882fd122d004605882df04020044435888510e60bec177886910ca21c40ee878f0f1619a40a9873d103e21dc00c92250486061a00cc879096612c4440948110fd00464a780b110f2006401582ef05f60f7416f88bf00222294478922f080e1e3c3c488fd0f0e1d8ca40921511ae23ea008c6ed117e16c40588879003200ac17782fb015a0f7416f830d040219a410f801103ce486c3c787890f221d8c41181b3116a13740ad81bf0ffa0a640848619054a228a0d9c8bf0b6202c416f81e724361e243b18823015a06cc4a14251a44a090e07285ed050107d606e82508367054c05882df24361e2c40f87890efa1e3c3c386690dda22fc2d8830d09ba12c440092750ffa212402683231071004637688bf015a02c416f830d040207d443088a7036624440ed84dd0962090c39e8787037e094c68a9275239e0314046808f052a1edc3b887550022080c02681130aee3ed214acdff27fe464a121c6690dda22fc2d8830d0ece1e043ff8823269e186414a9546843f02c443c801900560bec16f94811172087c3c7921b1295087e0588879003200ac17d9481117222fc2d880ad05be252c90d8243016221e400c802b05f6520445c86690dda22fc2d880ad05be0c3490d8791080e22dc0a980dd037e0a6410f88e4805722fc05683dd01620b7c46888c70b621bb40f3921b0f1e1e243c887870ec64854411802b05ea23143348327119a520420388ce864f22fc186820109ba056c3fe81bf0532186408482a5118500ae34180b10606228415c83270ec249d44664019917e02b405882df005600840138019119224c417d82ef0b621bb445585e511e6076c91781530f1e1e243c887631046037433488bf061a08049b581bf053222ba46bc76124e90a6614c8802919719cca6944c1874613041eb48bb8e424e8245cc1e903b622da459c3a307ad22c638183ef07d6071427e847508d60dc243cc879129d22be30c954511b921e643c83ff126d22b6261809d07560f4a02dc05b292522a60b6867f05de54e244fc85b0349226605c802e912f0bcc42f82291ae614a2448c0a101361882418c53d10624fe2447c001001603aa446c6df0da619622b5c1f7186115a618081aa89ff15ac27f85688aaf155caef4707a3b61c1a00dc01b15a121b600d8a8c90c7006c5a0485f803655b23bdc01b0ef506ee00d81ba90bb006caf947df80361f7a1f1c01b07c5024600d809090b7006c9664847803657d2391c01b25251c3600d96068e17006caa946fd8036520a366c01b26911b1600d929e8cdf006c973466b80364832328c01b108d06b600d81ac8c9f006c33746298036466a312c01b2331188600d919c805f006c0174529803614a2293c1f12bb1139e5e68bc689c30e1453a44b58402491a24dc1e323f1123637884e08483077c120447183ce0c6a20ec6f111610d561738898863b139c1aa42cd88de57ba162c0df0599085629f8214858707ac32842bd80fa126a067c121019d0a6e2358a0e82cf059c20e42978dfa328a128c30b298d091629e8d8084831bbc972420f89624a2a0d7c15d1ea5041e314952e816748cc27240b1816221dc0598931016302c415e81ae816702c40ff81af0166101c49780a70b5608fa059c0b124f606ba058c0b1114202c443488b92a16019420288a8816321e445f89090166076c05681af016208040ff9249061a041c8f2820f048a23fc4b1815309be087c38c87890481091610091e5117e076c05681af03fe492418685270056486c3c480dd043e1c640a8815308e223ea10fc2011245083e1008107117e242405981db015a0c3426e8155043e083c90d421f917e02b4100821f0483575c37b834f12f5087e10084dd117e0c34107c8970f1d041e45f89090166076c05680b1040207fc0d79249061a083c08384dd02aa087c47f88e912f619b437b82ab0c3e575c3c7829b037e0a4c822421f82aa137424488bf03b602b410081ff035e49241868527005616c437d921b0f1e1e240df87630efa4854411821f0482235c49382930ffa428c2468423213d090645f85b124361e243b18823242a1df437d84dd015a06bc380830d0cda1d5c3fe890d11da187420288e109ea11a446d421f82aa13740ed88bf015a08040ff81af24920c3426388f311ba24343ab4107841e242405980b1035e087c06e8241117e076c059921b0f121bec2d881af01621c04186810712d6238c30f87fd0cc61af42d5892c820f06bc05887010a4e080428d80190ce6084c35d84fb038207c408395032b82184a10fc1af0e0223a44bd89690dee0aac30f8673097a) (ReplayFast.packedGroup 6 0x16de2db88cc84cb048413242d38bce0b4a0b3c67702cd125e24b83bd0a2a0ee40128d6d8a2e108a615c06300be2006008802e8c9b076c6154429896210a229dc53b0c99137626e88008b870c2c2e148a1803a2282366d5370d9914fe2a8853e9ad329a406c401b8b16234c00d4d6583da490448743338076362419948c191820f52162c281058a0a12577cbd317360b9c5774d5f81621b144b24d59a46e12a26abc2a1054e08044ba4723aa6e1c8a6aacff32b16434a53bc2af055629ea4b4ca7712d1258e4b190c69aa32e6c53282a916fd353e1548c109a9b0bf449d4d4981be0752698c26305ad13062608d3c9a5703cc0a74d2784c20b525c3cd3f189a0b8c645432b86562e1a689c621088930fe1708c3e8107020c11748ab915630a23c0c4590f0134265718b9305ce2ec257ccaf905ce2f8a67ec62d1611339e24380d8904f209c373424185ca090232bc8470cae1a743734cd181ea03f40174cad821e4ba2651c0fb01e600ba590c557164114661918518994302c40d481ab0082216a64ec3e3094523d60e688f499070724044862885d7216c17542d385a6037c1394c7b8a821832176c2ed0335234e1f188d298c712cc58f4941821a126a497c857125d0e5e12d928e852b0a5467941639282058c1cb913492830e0c1be89409117222c9b8852898bb1dfc4b08c31807a3bc2616c531289a0cc260ec03b1da92ca61c191de962f18d42ad43618c6a0d8246dc0b110da1ae2441c88311b62c5c5944c1ba83633da607c03d12cd302e289851f0c19301e80080731ffd15e682790e121d201ce2bc807307be4f94a2f4c018c4a00bc434814e949b06fc5264ab1a3222762543ca87154a29b41558a84825718b40954a87a7ba0aa41578c0094df2a9c5428a490e762a7a468cab111a229bc54348d191a231ea5fec0492bb52fb61ed84bb2875117622e8bc297cb0e942c64b3f9ab212cc2568b3e979b1b840e8844696fb1b5c5be4657908e195a5d0c925297d2e6637081d12b1203625bec58d12e92d86a549507203d2d7e2a8854f20912d262f0923296870e9c1f74b419e7a191479f4b2180b60dc2580d4f9083d2bd629991c895a325d43734299853233ca547c62f11112a36434866e939f27ac4c882a9139d15f62be86790a51209e41386350a5126164db8985055226ca53cc389202d298624395ff08fd250e4a18ca486c30d842ad4a4593d628a415589ce92d32fb44b48c9c83cb07944c44a0f942e0fec51241b582a606d204ccacb0131269e78d86431e39234646882ad17c925fe26b8af507a925ee6468ac30552304a4bccd3d1a8a12cc59c49758c6e18cc29449738fbe25c61f184a68b0f161c373496fa34219724b6c80527f125ae08482808d5b098414046a58d4a1ab43734969855a2a3a4acc95912d244c4323912692d31914325912a92cb07b40d14963870a42ea4b0c0370efd0c4eadd831292bf41fc1c2908292bb51b4405495b908e19620a4c143029207524acd0cb218e190c861495793a60aa44f8495392761b5c444494f8aa224d24a5c62f0cb1250e5f982ad1529248e4918f2a9277181c37f86b89273072c0e281a683331b5c3678658832306640c881d4926f21bc5e2493580761dfa498c261005d24be09581d4925b15448294929a0020f7c7ff477f8a621dfa493c3ef07e924960a2814d03a9248e3228f2e923f2d5c52882af16c1247642d81d4922f035c017491580a65422489c545168524461878261110200ba487c62523f524264e48a0505562792482c2ab178d2406310844891ff0f8c25248fd839a071c0d248fb811200ba250c7df094123e66f682028f734eac53c87b891ef320c1548c0e91eb1b7425348f3877a3dca478cc6905562ff2477cb9914c20aa45be48ed8ae61b1a475c085010221da474cc6307fe31aa473d2bb096e1c82472c87304dd003e037800e91c7161c1dd47fb8d2616623e4c573064614d42e887c92401144601a936e882714d42b98323091617443fd85110f6246cc20948e187c60eac04448dd9de23fd40bf8f4691b712cc2568b2082d305a446cc165005d235e8d484fe919301140a0814711022324054818b10ad234e04283b891a30aa41578c0a919f50a4ab548cd875e19ec6a783f2826f0c2c08681369193004444080450d8a02a2463c1f1023e55da462c1cb23ee46342db83f0918714bc8cf48bd87be102245cd247116f4d4c21048b583160752457c08303a922ae33482e50829229e316846f0cbd138e29c820480b7138c02d455789c6155a443c4e3110d22962718b488af7138c2bd480989c62022451c4e3180d0bae27182ea9043138c41048a189c636da354c4e30d51222e27195f8910b138ca45488189c655322f0c4e30bc121fe27195f690f3138cb02487789c64772439c4e3257d21c62718d268cdf138c337486b89c64b0242bc4e310ad19ae271866a90d3138c8dc46e789c61b9a0eac4e303a92196271805b06dd218629791ab0bf105ce01a80331e8d031e063817301d920e62e291fc8fa714c419b47b7846e0a123c0c44d1a6100ae2e8802a8ee31d348d493ea8ecf147c309471b8512276232dc133248517ee21385e51bfa4df21a6c34d0e950cb619683028bcb109c3304413ac120034209459586fe51922bbc9ad134e12b44d4421f843e2ca2218c7d3086114fe01c8dfa8983)) (q (ReplayFast.packedGroup 6 0x3a5a44cc0b711313b56a488ece80471b4c0114ed3ab163c8a711c6d30ab516d636885b484b356fc12c958b1c453b3e8bf8cae9d974944a174ec386ca2c5a5d7c78108892eb65d789b9080e2eb275fc197031e075275ed42f076e4a742064ebb831e03f475b81d493bb27ac4d282e113b93ae64f58a2b05ce269275bc0890c410a3614691869d6b16aca4845e78bce32ea759c9bf17522e9a68dcd4114520ffc68d45e18c520a92219c4330bc13ac659b840513493aae69b8eaa9d5f085429e8533229d32f65038cdf07fe32f21b0c6d906c13aae7508ea999922c7c2588cc09d4b443c8f79008987f30fc6374ea1a00e562c8864e9f979212b45e04e9d97862ba42598bb30b562f2274cccf918e60b8c6204cbf8da232fa6a6cd4d173532fe36b86df104d13062608cbe805b2e5c5748bc91782077401692a284b340a47e7902504b23f7a74bcfc52892408a74acf331e123cc40398f0a8f031b5c36f86e1104d13063c084c09d2733144fd84071985233e46793b89d23021c168822e85af096c1cb86d705ad39c673885969cc715cc7314e8f8fbe12a2745c19f248923c64788cd89643072c0e98b2082df386400e801f02dd348e323864b1e8132966458c11055634f2648d2db1a4614a25bfcbc717360aac5bf4b7b978e2e5c1558b7a90d721ac6528c9090cb016c0ea8865016e00ba5facbf518c20aac6584e8992ea4a1a457c07f115d39365e38b7796ee0aac5c94c9190d63932051c0a3013a1892442c0d711092f5e31694e6855b0ab45eb434f8bbe0d3a644c48326a62a1a588cb11191212c46484e87934a288c2588a2a9d0b3c14ac58f36991f2cac1708c72982b30541548c8e9d0728544f382af131924b61ae836508fd1a562a7892c862f1bc418b45f18dde1a542f84e7f9bb6133a73ec1e90be139ee5c9954f178d38d671a89ee9633558c4db4a4394862bdc52382ad163139e66638a9b055e319273bc575280939ce4cc896908062a1a738d1f5066d320e0e78c82876732eca1483b29a1731dcac98d0a9cdf2f1c5cd82af14c939b67f68fc91f6e01cc7f74e6ba1aa562c7fa4931ab6e24c416b412384e64ee40914e698142026c3914e67a0fa42fc8228073217939965958c7305c23102731c53927e2461a2f0c5e1083d08a61149570994b08a42944a9584fe4f241424a838a72508a526d0bb2b163fa2434c0bb10d106fe0df8a4d152a0b845414b0b9616329272ed0e70c8643aa554c98d07fe2aa272ccff72b16435a72bc5c509fd394e4ba82a686d74d4c1b594970ab20a9a727d1911185393695985289c9701f44714e47888a29a231dc6e70aae18ea690c0131a4139164ba82a292ab25542314e3d8a6214dc880433381920cca2fec8b7277117de06d827282df05bc02d45038bfa140c2fb49a7934e3c8271dc1c3247d28be2588a2e9c6f036c1384e1f8dfa0faa6e4cb3519160b846264d4d971a0b8c5e94ca59c3e30d41728ca499db00b45cb4b5b848e562c6dd8dc900e63732582c60719da3532415cb5b160a20ac6484e199c320dc25d8d10b07064622501ca03176134de6328cc905ce2c7a5f6cbed07a9344689485c5224d301e7e58c071f71310e6218c7905c634425adcb5b16092ce66a28b3924ea34da71aca3b05c6277a638c9e707fe31c2719cb07159a101c4ce4c87990e323c22b8a8a9c5311bcaf345d7a052175c7ef4ceb8a7a45da466c8cd2b16441c884905100e6421a466cfff1f963ff47dc88cd200133966758ce508ae2aa2625c2e71895389e2e290168caf168432b4e23a156450489e8259211938866718a0b07fe33d270fcb0b1631386e50891869c33485c2ab4ad18d4e1a745684e158e0a15ea708c35d074a14a2698c1c91a61383633b84fa9bfb0f8c2544df98cba18b41058b0912252df636f8b7c8d131a242404df784e254d44424d498076486221fc621088a0e3c22440db81b6352221bc43f086e0e4a1b0c3610c9d37d638187010c211b0e38186c286f30de4aad4745a94a148c3a243b98b060ee2557caaf19fe115c687460f907a1abc30749618a9e25826f9c6ff0cb1378630a8587aa6a21fa2c1c5830b0d0c9e6f083269be351d454d4ded877a46826f5c60f1b5937868f98a1307fa33a25ddd4dd177626f41fd89c09bab26fc5db83ff17890dde1bb8f9a94bb297453a4dcf847a36b2352c2af178d19ae33586a5016116161f683eb038a073c2c24dcb931a2abc2038aac9b6f144c9e9488ba462222a1bccdb721ae0de486f4dc58b4e256a6dbc381070e4332508c03d142136d637f895a95a30c4456848fb90b623ea32bc5a70cad36be79d817d1f49254e17e89528d9b18bc3664c2d8a0e30b260ec0371839284601a80391db50c9e1938a10918323041ed4dab8a6606c26d4c2e71851366e210827c99e733cc505840719e9195e37f86569b2f171c2c04b3b83fe03849dc8227005d2c165828b3b05c62c426c9d1432b1640ba623c40707fe311a6c7c6fd07e1363636b86d90ab5362e2a183bf068136264ba87229b0f0a8c319860c8fd7148c3f54d81931a285422b8a0c9afb3b8c0198efc9aeb562c8a24d318386068a59fc4eb167d20e62968838837b07140de44dd83ba1372450c077114102460588090919b0ddc03940c78066031a427c5391ba100662ef80188cf319e46984677808e535a0efc1df109d) (q (ReplayFast.packedGroup 6 0x1c141f98781231e0e3c84b844887e70a1426182b1078603f42d185a90b56029c11a84810e0a1e0402f838f209211240e78088878f216c0d44325855e2932135cf6d218a05fc788415d872205720cac5ab04a63a7414f83252189057611d8195004609ac08081ef099206a40ae949e84d708d40ca80230b56112c1ba829f149a0c942d58235002209ac19c8375053e29346a689bf080e2f1214fcbc71cde55a420390aa84d7035c11a829f2982179c135429f8b561c1411d823500c60e3c14f434d899206aa0cac195004616ac1ba823b00be018c1c7834d14ae2934676836183de02421a6c5a90b4600444ba8723294237520cac0230b56112c1ba8011046a08ec3828063071e0a7c52b8a4d064a2eec229819503550c961958b1915de50a47828eda85d7101c5ce429f8b52168c1888d8912ea099c15382a3004a52844318c831bee156c36c8d6a84cf0c446c4897504ce0094a508df70545097e38084bd113504a6a2894c1023a228a059c45d14bd008e5d990eb29c243ac011927b176643ac1428023047608d4a1f83750fd604a40598a9519761b3caaf838f11a239b4ac5904720fe433c03990cc816708ec0948bb321d60a14011929d056208d4a1f80f501fa03940f780111906097c10a80b284bf4b2c27e40b3802209fc12d828702e20dd42258c2b071e01a404488cd113202cc72c8c711886365c55440b381663a0c1ff8c4282532ecc3f593d121d60a14011929d056250fc07a80fd03de05c400893b71d7a15fc8c6832507ba2264034801d03aa04a454a82eb230a11a4aaf41298a5609fc1ba828704b604a412f829f071e07f4014429f853e3fac823846121990a7eac58e991fd1097e1ba80b3071e07f424c40b381660a7cac5825f068700dc9798a74853f0a7c102874b0e9a1db48d4834313b244dc32288c28687419483086452a190a7e80b8fbb201e191472789d884bf3bec7808eeb0ba2191479b40b381663a14ac5834314e902ce80d9069227600ae1a6820480472ecc13f829f21d608d4916823b221e50fc07e801101660d8412f83272a260ac434180f501fa0dd444c8089005e0d7c1f986e50046065c75d802a86c3217c54a863719060a9a059d0eb053e2ecc13f8235245a08ec2d385a10d06443ca1f80f506ea0044059825f0bc617a4272942f06c2463cabd802b890229a4468802a86c32ecc13f801121d6443c07a829f0b42169c11a922d0166097c2f484e5064a007407e942f1132178c07284ab032e1aac1e383610dca421c175436190e60d846b443c788962344784932b152231dc2c08aac81672a548839353016650ba14fd0eb04760a7c8c582351766443c07a80fd00220f1c9db808900be00ba1e3d0eb04760a7c8c58235221e2ecc07a83c70d13022461543c78a2a08ec875829f231608d43f58bb3221e03f4008918d078e50a454a93250b5b25cc38543c784fe1faca1f8375056250bc1e38a950d12474453484999d3256fa1e3c25b2ae21b5c36c83f1078e0d6c53488d100510a7e11d82350fd62ecc9e8910f21d600440c784cf28522a5414f87eb1b6e4edc2d687df0c72356214fc7eb099e50a454a93d104fe1c1407a80fd00220a7c8858ebe853f0a7c24c8628a21f0a145d9510d8142243a885c899064d442636887808d1312041ad8688a20f25d429486fd06ba156a87fc1e92a3543ae8758bb28afb15f416d50f9a6a612024b9c3b1064d16ee6db93b712e512661538c8309320ec42dd86e680573fcc87c90d3005643b2875c065214d149615185250541397672e90e4a17f43fc879864321f530be195895897bb2f740aa8153055630ba855cb9d055e299a853c285213f0104ad75097846a233a843d4ed0881278e23a8ade935b087c4cecacd080a1b8e371899d13c60b844d645e187d60fb436985e098e331c463c507d83a61b941f74b21838a2c82719ce3320f32b342008b0682bf0d742dc83ea8113057c04450639976550a1b0c36103a24eec5d74bd187de0fb42dc8370975b2f445d64da988ea36a41f74bbd922a019a4e1c1f101b526f64de94e3177926f64de83f71385385651383f7142d2c764d08b2507fe2c723aec75d088116b670a85aca0bb00443f593b71c3e0c9a82ac55f159906561e183ec831b06540c6885686ef0e141bb4eaf802e539210aceaf042a406c297901695d7115c57550498ef61c142408781087d41062989228a07f22641f84bd1a07e270c2018bd0a07f101420089c0a0470c3c1354fcb87c63a3a7e2c40d2a06344a5a1c02f11322d0a570cae113e13e961138261185519ae395866a9f371aa40d14b13838a13f257bcaf7085e2c4a5c7c61f171d17860e284fa848327044e2899b048226d2133c2670bc13e56702858495c32b844f74f8580a2562c03a4f5387de0c9a22ec45d178d0bae07e82ea86c30d844134f4183de132498f408383de13240d4922b010536a60e28c848fe713243f94c3f9d7e34825c4c09b014200ba4c9cb8917260b8457145eb90be193c2f545e197b61782229c1cb038a068a172c45f08a6264a10fc21f187e36a415c82e5043d337e6358cdf05ce2c9279ed0092b16443a79bc55110c12b861fd840713d10cae5f0832b15c138ceae28acd1c66545a790c55f173931fe1ff8c7e9e131fdc4f9c9f313cd3c162038b3e9db7101c3fb8b9c9d2f013c25b43438686) (ReplayFast.packedGroup 6 0x421c18e42eb853e048c1338069047608d41ba801108ca1abc2d086a70c06217c032806305d623446aa8c1b03fa38ec27d446582464f14133429f8246099c14f85ab0c210a7e13381231bd61a9c307806906ea019417b8d5509ea306a091c2670a8201a411d823500224ddc56492270cae017c031829f0c0224c409185a310c6211c395884306ba0652091c60100c6019402f8ac90a8236dc9db81230cfa36a45f442958a664f342b3412380224edc2468db706ea11940ae85bb052a364c14c862d02463f1413e44658022489c23285e310a20c9a14fc2670022150414f85a3108e210c49b44a9859a0652246cc830f05119626784d72826503c42e8d9a853f01a456493770022195c6e7826780d2197414f4069872201a20b5cab315860ffc4c84167881a21a407f415d8356462c07a88fa81134f146d686550ca615ea034c16700d208ec11a83750022022402f806500c605740b582670b56168434e893105d623447328a4c85d7150454886030a824d4c067910727c63b2a133c16b02ba018c032808902ce01a4225823b046a0dd4133426b959a1b8c2038b0684cf15042f6801128fe4efc30693c504fa148c2ed921f2ade0f4c0728e4501aa0e542528267105629347528a4313321ee42e381db16220c643c787871672119415782ab096229ea133ce6b148626643dc81db1d42090658581bf0de6292c157890d17e505ae0ae838f02ce150400884750c0e180482e88630e5616e40ca415d80ca02240b3806906ea04040ae85410476184430985ab0bb2177c1518a571cd609ac595415d8112059c0328063071e01a42258375002211d432a815d0b56168443682eb0e5505762a082350b1e004411e8dcf27fa099c90f8e9d02d502260b3854100d208ec11a80110356463c8c5805f071e019465081ef02ba120412080f5185602242bf910910e622b44b94241a93e4cb4309415d847601a40b381ab0a82018c08182350022017c42d82d5194207bc0e38065071e462c22583750caa194c0ae86011b1e06520aec57b0a820044120848d27fa379c0ae4241847615ec2a08011048212362d5886d0cd60bae2dc83268483463c150858f02d72274735848d080e2b5a0b3c167053e11ec23a80632b5e24da0b3c23b053e01a48c5888d08ea0e3c1f8819480d308ec00888f708de11d412086550ca61abc2a0883f05d6168c03484d302ce0424300805f071e018c39583e30db212a4210923704f9059e2a086af28121c546b081671d1e05ac6154069802208ec47b846f08ea090432a865305d60f242d186af0a8220fc2f6847b0c7a12ac22582350b1e0dd40b884c30b5a04242a4815f071e018c3958a910db232ec03487eb1cda23345c385f11a391fae508958b128237ec74a8071227d01a60b885ed06ea03d46158d1d119a01a44a08e6d0be2322c71a958705c6311a2f8c5f107f60ff433dc957132d17c662293630be116b647b8241047608d4008846f08ea195432982eb2812163c22584ab08f617b435784c3243e2274246840703d22f5462a85f0891b26dc4e2848d13690bae3578541107e20f426b84cf1b6e504c3f5867b0af6546442e81c7267d090647b847b08ea08d42c78011122216b42699429214e12ac225832b113a090491e82ea8b5b23dc2d6888d08ea004448b828501ea03f447c81949283562c24c8e94922f23dc2d683c3111a11d45dd838f07d516b600888f71222066423a846f046a418c26784d7282616b4254842104fe2eca2d6c01112221fac5d98285152a03f431785ac922316843558dc4913b270453281e117a62e6c5c68d4d113923de11a8011053e1abc2a08611278651fc9e2883f277e176490f827d079223dc1ba838f10562332486ca43055e500a47bc23b046a03e426480fd09020e3c2f184488b3b25a447b43b38b3a0eca46dc09d266d225e2dc8ec2912b162c748467d8e062f5a114c67d0451154e1008916801f154c007470783f21c1a184c309121921763ef8d588f0308044884689912a225a214c1dd085106ee2a081ba8bcf02c442e43cf8dfe236a192c2a912810a7e032802282bb3a7c5e14023879e008c192815d01650656a239453141d05761df83cd046a1e04142918b01ea1a22059c023064a0efc1e683cf02ba16ac11a829f02022f1c05984f509ee1b3c0e082db185d02ce0598194853f05c4a4c80b3053e3fcc78d8aa921c90c96011815d064a08ec11a8aef2b9e179a577c0230b52168c2d5827f079e05741ba870515de463c2f34aef8022394c55688cf175e29a247cc35f16850c960ae802306ea16ac47c95cf19da2f1c5cb832514bd2aa60388498879f008c0ae8aa9050a09fc06b83cf2b9e010407f43cf955209fc142802302ba179c2d5870501ae08d42d485a3079e0f241e183750022130cab58c2b0112073c7298baf14d22ab622e8d549553008c2d584ab02ba163c55495cf097600b2554c0230792057447cc375016623e2548cc831ca523e614f8d5487e7029ca94415d82ba0fcc11d828511f2427c00881ef01fa017c1e34969855e2f9a47cc15d07e60a1401184c9213d226e037849886bf0d7c81f487389020ac42244781867a56ba2f3c0632b5d178e0e481cf1d6d09ae135818303023b5a1f9c3f3214e057224cc03511f111764b48999080e1ee21f9c15d004600442d185a909024d4c05385ab04fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c55f895324f605c40c5848706ea065c92e8f46832f562c7b7951521a1062e09184c501fa0c0413e956b00d2185c55f895324f605c40c58ccf1fe63ddca8a90ec831749ec03489530246185c1ba84cd18363552091c0fd00d2254c30b830124f6580412989390c06182c0c581970246306c53241238162048c1934197890e333c532418b81fa0c042b480a10162026c03492c90e16094c4a988d081fb01a418080b101ea03f438a81970136064c0c5866e832f01a407e960104f20be418092c912a6185c93d8683231e08fc1528e0507b2306c4688511090e161424040fd81fa24bc29195bd032e063c0ce80f500d2254c30b830124f62bdc243848101622b8433786e1087d2bde0588af70726015c570802e95ef333c06c80b10cde2b86115823e925f065c0c780f500d2254c18080b124f62b844978ccf01b252fc337492f833a01a41808af7060201a40ce927b0162185c07e80f5099a2b841c98057005e2c441939267125d2c4603f823e95c301a4570819d06022bdea42823e95c301a44a984cd24f612042438301016203f407a83271132499a497c301016203f407a8899032e063c03489530c2e49ec53480d9125e5654aac9106941f16ac486c2671da9185e30b826715ed185e30b890d0a8a2b82486c90d0c2e151418080b1141e06ac22991bb047e0054a428b110602283c5894b118a8a0fbc37e8c330bbe0be2486c6170602498402480a7099a462c48682f907ae381411f490d8bbe09e409494348a2343dc7f990e50a223c6a30bc3010d7e572c59c92650a2a063c0cb8b1b047e02c448681d300fe185c17c80d70cdd2436180890d0d7e572c58d8b11047d2ce6180890d1636572c11f84530d7e2c46a428b1096370c04ae5904b15c2145484c9299121a2c6c1c683ea9637572c589d27b064d2c4693d8f528b0b0c9c1ad8584960f03c4a5c40698b560c0493d80691da92bde2d5928295df1b4465c4ae1814e02848dd40c183ce0302548cccf2aa92a264f3840518f127d60cc86b6920700d46f79202851b14f4146484ba7424b1c6e841b9837202f40c447d59206192c323903a8d2f03f43858a9489b717141c28e70894b2a24548442f88ea210c5c58846882b1014612430b89b6105464a89f516362fcc61b81e9061610bc08b87d4882b20ac3778697082a1294425484d99b631a4378821f0d2e21343c892092bae280255dce372a2209c2474c8e913c904ae43c812a827b043c22a813c956b078c22b861d055e2b72559c4750cb92ab6157845703c2043c94a8b46952311a41ad8ccd16260fc2544c35b0da61b7c2348db8865b0a041964a859422307248cc91924f9294e5a982a914a529ee9dd95a694e30aa460649018c5a2402536cff523de4352532d0d323de3fca525c2a916f1291e03394d515aa120c06c48b7916e233a507c4cd035527de65789f707fe329a05dc053017525764ae906b22ad27b61b284468b5b072c2d649c586160c1c5f149c1998a26de65a83ff13f526d652482e715090d161a293451b5d0d167c38f2902fe44920bcc1790689264e1e683cb0d7d25ce5938c6d19aa1cec67049698c5a51ea4aec54f0aaa41ba4abcbfb153a045c53649418aa2085a48bc6c5029d244617c8e7e921b1b4c36c86b8920b046469548fba062171481946158cba2c2430a48f79a1248d44c948e58aae0dc246cc5390bc51a7632a86530af6194404485b90d3a221a466c6af12211ba62ba86e8915b108414046a78a5a17144ae93ee8c771a74353863a913b301467b82ab18e521ce6708c6f0556300a434d52729861bf242ec5450fcd20f62e291108afb02c42be460f8c1e09ba40dd353019a11f23b3c5130ecd1fae88484488fa3088490547158daa4bb2374c535103519ae4828b808c1f54d418e45f3a1f63dec0bf8f1c8be3192c8b545db8a5e176a2f1c5e3207214d481d45e38a6614bc296903c8bc3461cacd8cea8bb7190c2f945bb8b7a53aa161c73524fd079616181e48b5b073c0718898894b1f4457b44a186b6387a246cae1299e101c63f446583c6079c4c841e583d2079218ed02311c90bae009801f06bd0b564c18a46853f29c45444267847201a212cc0e30382053a120c64b28ad083e3688e2283af079c90980c0837f0b545ed88d882bb1b9c2ad87de82470e3c6c740b393da0a12034c23b046a0dd400880690246150c12085ab0b460f241df833d01662a4412c82670bda302c306947f277e128490f827d01ca017c1c6806502ba06fc4158e66837f26643dc845d07fe573c27a84f70bc2167455a8abb14861ba40eb81bf041d0966564865d02120e3439540b3824609041df83c90b5601a412c861100ca02ca12ccac918a20e341f581948483048c2a18069071a374a091c069047608d41338123053e0bac2d585a304b2019403185410bda0dd4008860d28fe4efc2ec85db243e3914232827d01ca0dd400889990f72090418e882b14863f14ab78f3d03b6321c06a864b0df60c6425283d30f1e0e543c38b3888cb3554526882b063b463cae78e4684831ee41ba95bf155a573c27b81d70481096603482eb078612ac2d185ab053e048c1338541046a0dd4008860d28fe4efc60585d9243e09f412c8e4500be01940318fcb063a039400889990f721174ae7882b14863f1464386fb0c9a2f7462b431d949a20acae7870514d2) (ReplayFast.packedGroup 6 0x1540c847eb838e13f45cc47b3839646345e84759942a26344f3942b14191c3631087ea8d2f2cfcae3460f896628ba2bcc5792109175609282a0833b022c0ce8075033a47bc02844c58722019a0cec19d26e61b540e384c509fa1b540e383911c1913160ce86d5098a13a41c88a6089d3074437080d914d2333c1c68446898b1b7437281d3039a1b84032814b28d24b8c06c83c10796130425383ef29fd10fe0a595e8833b10fc36a81c70dc2067402e814b01b24ddc262922309fa1302262c0110daa071c3bd809f09fa3b520cec43f098a0674022c045099f3abc07f44c5887e071c36a84fb1d5e0fcc76a443f8dc2011426286410a8a49848bc809f11ea00449b68065087e1b540e386e1270219049c180d909f229a2262c08b06ea3e12249c15b09250ece1c8814b00823abc99980ff05f6052c02083911d5e03fca5f858525c64dfc28d8517271e0ecc243847f0332240418ec31d08450f9e346828c87670e449c7937f0a2e052c7579333008203fc033805500a652fc28d81ef10e21a5c54a862f0ba90c7691083f4843300dca2e40ed8076086407641498a6e13a2051c1ed0292028c0a781ed00220bd45c2924101421892134d20100e24e8a0a4c0f102c20c3c0f68149034e21dc03b82f52315069e008866e8293028c0b0819f019a489c16c87590cb9028e0b0830f002211e423980a3034e03c407c80f702922264134819f12220ecc21087b3099e1bfc066860e84d300440d380f102c20c3c0a480f7113203e40f682f52456033418e82690db254d4a6082d8863b1b3c11982da84d30bd418e82330671069e0f6801105ea2e1492080a10c4a228c05d801103da0bd49208b8501421894451847302c2069c05184791222108423d889904d20f9c2628cb7099d13160b086ff098a19d471f889087cf1b4c36c85b907ce504438685e6814707b4008814b118a21c40518b84918b052c17a931c91232c841f5484b806a4aea408c5c51fed1fc601a939924c51fa601a957e8ee30a145e347159f923fe49f48fec8df335cc4ba45818ba217e22b4c2672505144622f85808a03099c58244ef8a02461a220ccbf088112e60e281cf029d0d5e6418b7d054d0a3601a828d0a1249ba0c0c0111fce42dc2998e2f06ae0dd41c2838906fe42b485990af0086015c2c2812d029605340a28f6b09723c3c33b8881216a00bc06191c9030208dc85444b9a16e0d5c1c490b3070a42b4021837f215e16147f3814b1ed614cca5a84b921721d3c40b87530e5e00e409680570022083441c90b120f6021c01780c301d512e685b8357071242cc1c284ee86af3f9c288803d006a42b478784b91fce144401a8f0f00723dac01e90ad000200c40089043216e15442998e2f0b8a159440387a10ad21614857945f06ae42c41ee807d07820af405d88c503262a322c2c057071a019a2b4c5111fce42dc84e80351e1e00e47b5803d215a38bc0a588c9216619741e083cb0c9642c485a9603236a13b466c838d215d144682190b70aa23f9c2998511217217142b445118a2208ec78745119fce42dc82185510a6614442b4c8110ac9144685b85c52172427482190b70aa23f9c29982091bf61d4c325879d216629d4277d0ad09cb150c9bf44b9a78242e2244c0410296540a1fec5330ee252d217cc62f1be50a6693186c70e9a14149e741e580ae010c1a3851316a21c2441d8066835b14b42b2929b23f906ae0428ba081fb382c3d54095832e01a430b809521b2440407e81ab035a1e7ca568ff881fb185c0348197012a436478f803701fa1e7c0d6c7551c023fe207ec19700d2185c04a90d91c7a4fd48804095832e025407e86171e26435c2968683035a1d3c40b85c50b3106b630b92031fd503f60cb8617012a435c07e80a70b8a2ed20d5c0a1032e185c1ba92b5278d025604a80a703c902560cb80691c7a0a640d6861706021a0c0b884ef1e3a00dc17c90e71096420ca4281ab232e1e543cf879b0f321e8439387e9102e025c04a859b0b320024282840507fa0f6ca0c43fda1f61a0c0b8848909ca379c25c938507fa0d5c86f44ef8d060d8a14cc19700d2185c341829921ee434c1b190f4890315d426d43638a6e0e142e28a4e85330a6467e8481014e0d8a14cc481014e49ec14c448180d2185c180927b09024b2458483db1835120693d84cd09022c243168298890313341b1d27b18350be603894b1258e4ada0f2c0fd176506b607e95cb1765065e07e80690602065c52b86ff1996065c07e8a5715ae1bfc93d8d5100d20c040d686710d7a13345ca8a4b080e26320d6c1e50d3e01a430b836324f603f40cb8a570bfe079436c83010c0a02c40d68b090a522b5c2ad8d51125a47ca0f2c0fd032e295c18080690c0a02c40d68b090bfe1bfc93d8d510c2e1af426682f924f603f40cb8d5115ae1be4255844b03ca13bc3f88763099a01a4180823f04362e545258a53242a263217ccad70162022c0ce819b0dce1bf48f9425d9cd2463c1534197a4f6065c87c83010dfe18bc32c825d0d3e18bc734918f0f05097637f806901fa0c0435e862f062239a43c181c90386073c7cd4197965a03f40c5ca5f178e0abc5cb41238162224469840fd860201a40c5812301fa09f430b9595099a254c058927b1daa234412e8c2b013608fc698822b1ca5062e09184c501fa0c0413e956b00d2)) (q (ReplayFast.packedGroup 6 0x396c347926e84434dcc04586d50dba1ae4110828512062f1c71886451cc108860288037126201040a5822123de3702498c2470aa203646b8945692070c3c0e381cd03460a14195422186220c3c9b980511c0a0884498868f1bd2392474d8a57120605c4ad7493180a20c3c70280371262562c42085731b9924c61c28050925f3b24abc8de491c315d429b48c99d5e0bec99946f591320fb2227c44f0de9231659882e3160522d60ee882c90e314b4438486d85fa08fa426cbc71b462eb23a2cc170016085a2edc6430bb6141c2b143818a9e0e042b3457ba6524dfa24bc5290c9e15ec35e4017892e46ec00a80170e891486177886c804f009c42644b5927e1482249c66d09250d7e25a8e88825303e4094402180420d7a450c19d1191227e0ce88a0898b16ac262458580861612445c119160d18d631a89ec8bd70cbc542430982ca349a0c9c193033a22d20f5c1eb21fd0b06160830883ff169c2f5401b83fe006a29bc5371ce121ae058886a90db02c4498484d803a2382356cbcd11150d7e009835e878f02c41e3467f86ea26f20b6c16d0cfe55c232bc4c72b91156643695ea8a4318bc38541d983b2076c0ee8988898b099c6544415888a110c2ac836e86d32e2c3da432580861312185c1ed113d0a5e550898b080e2a8a0f2c57327fe471c8de840523e106d6634840718d502ae0af8513068e18ec0da85b907d60da40af85210a3a144c32b8db704760f4c055865d12b613c40b7c7c7175a08e414240ab836a18ec289851d0b7241f41f583ef03ca195c6db815f06d208ec1e984ab039e148472981c501560d941ee830b190a1c0c6d194810896221c991816f0cc608d415c82971a6e0c9420a884d070a3c2c84586ad1f99213678690911fa21ab60be8aa8882b1d8435683851e72105481346ad9e66404420ac17d11350c9619287611f260e147cf43259eca0e147b342978d5a163c4228983254a0a5c192841513ad2116646840513d51c5e1c28f8a8d5b255c34fccc11992319426e8b1e861706d431d85b907d60fbc05b81e50cae36dc0af836904760f4c0e781c503960d94290851f27fa2404269830b029e489c7579518861718ec0da85130a3a16e483e83eb0ab20fbc05b81e50cae36dc0af836904760f4c26985210a3e4ff448085ed0956073c729858f01560d941a5844b110e1954331871704d608e413e824d108a213491e830a8caf16e41f5855920fa148432b85ab0d3a37ca14bc983254a2b1a0f2c1b50b720fbc05b81c503960fac1b4815f047608e435641b58c7616e41f780b7039e071405583eb06ca15641b4815f20fa148428e85131ca623144ea8da3131a053c76a89d503ca112c6d1808b07a212ac053823704661a7c26994291c6606d414b85ed0f6e2eb214bce33108a093413e8bac836b24bc91e8297185206d4586492f9402335c63486fb2ba5211606e892f074221142028d5d18b2246464d4845946e28b451d89b113a2277c31386ed0b622112497c403080248f44f848c582be24bc462498d8a42147c2898ca30296185234fcdb50d3e221a4bac405181124be289834707a91ab66af9323034518ee35685b907de02dc0e781c507d60d941b4815f20fa24bc28983470a3a144c2908e530a3e11f4260897526463abc4c6863b18f526366138b7b14c925d623e8521029e328c5d6492f8a26148449789d5007e00bc23e8905175924be1a383d51da9244663c8d0f0556302231dcad10c751ab62dc83ef016e07141f5855906d2057c2898347118a4b5435683d107aa13244ea92870a3e144c3068521046e23d46768b7b23022f1247ac90105091ab6462851302be0d1c6a5851d0a2616e41f583ef039e14840af8369118a394c0e292d5290202dc28f84ab0992183435684f111ea24040a78eaf184d2406651932291eb163c01646ad8a3e16e41f58365118a520428983ef038a4b5430684c9095614740e7852102be0da4729858f20fa13f470c8483029600b43568c26918b057c67d47a3a44e2b242c645959eb616547cc88c52b1516563d18ee911ea4ec47d980431f62171448883cb1f5a16547d5838909da25d466b96030b0916567d888f50f463ba49d88fb30b8a24042ca891107963eb47d08043068e144c28d898d06fe3e743848b511f46327424585851462231c497498d91ea0d1c28d85131f621e8c77493b11f661714480859512220f2c7d68fa1008625d43848fa3193a54fa4bac8f51f621e8c77493b11f6624047d0857327ce3e722cacfa100ae24542ca8f9c925f100c6a9491191ea4b8a480c7a31dd235bc47ac7a31dd23ec41c68f9d04ce3ecc11993e91ed1136603294f0876b0f0426c92d323750c9e19384d9076921c62e283df295e0d4c40a47a38f463e84438838d1f3a099c47a8fb290e321c47d9928307923eb43d18fa11f623d6c29982391f1e060c48148718f463e847ad80351f6214cc96782088f471eec3d18fb28f77150c1df826706811e8e7d885c51eb614cc0219263296e1b1c3a5874d1f3a141428485750f8a46a402b838d0aca3da41c481ff010e3eac01780c3068e144c5a88709084a10447d1419180fa004401f8e8110e218940c843538a9e1e8c8d487bb06a61584227840891eb15cc7d8945923c123161c28fb0914714cc2e291bf0d8d224629980fd28bd21de2108289030121c64ea937900a6) (ReplayFast.packedGroup 6 0x17140ce8f7f00863d2429c8f810a9e071c2b08643234216520e3c0971f1a17147a485391016205c0e391fd1ec5071e7a480971f1a52dc1198ed8833b1c5c7a48f5f012e3e347c585c5181d025e7c58f490a6608ec76c82351ec600d413391870e961d4c8de87250f3a025c26d8f7e812f01bc01a85430682362c1e485ab1f06212c04b8f890eee37fc25883dd07f232f20cdc19b1a32101465a419b87fe0fe4662404da6aa132c0cd89a51456289c43d89af033a16c41ee83f7016a26dc29389eb1d7212ac25d927d14461e3c3c484dd0e761cf43b18cab0492092c01980c5009a239a0cdc065033506fe183830d16b1066e6d193550996066c6648b5d163e331c48d8cc5015a16c40ed86eb136e0ffca408ea919820554632869f1a6e48bc39d92a30c9a1e3c3c4808f018a1e1c3b19273104601340ec419b9b464d54265840507f23ac468c8d431a8252043758d350962199c0aa81db07f221140cd82e70e764a8c3c7878b011e1e1c40f9273109207920ced3550996269450b8a2b29023a1c51181550cce067451084a508da047c4fd8a3303361b443c784450f0e12420ceca27135e16c418693551456368c51486eb0996269406e861d0ffa1e2493e89ea833749f442241698ba2032c72f40ef801e270c75740d98faa29f47f940a580ba01840b44051816208cc05281be80930124a008a7305562a2a024cc151589003e37080510daa4e0c06c800f01de074437281d3038e4dd49c7834725c6144c28b83cb077a0fbca5e8049025a053c0cd847d0976107c0e6819d1b7e369472487ef1c71073606c8ddf05763b320cec19d1bd2367476894b71d19067607786451439066e07781d30dca0fbc37094c507e901260778051068e144c0e986e5001e4b8c1de83ef297a4e3c37086d52706010c0ce81d1061e0c4402487eb098e120c2248a7b033503660ce800f01de01440e886e503a61b8442e957d0fce4dcc1de851307de52f406c814b091255d206cc0ef03a61b94028800f2afa0ef41f787e70a2652f442e937303a21b540e386e101b213f422384c0833b003c0778051033a1324971419d80a203bc00786e503a60904971404981de0672007c1c7039a003c02485af11f9012602886d50dc24e0c36a81c709f601220d4ccd30ea22014322868d0a0501260d486d50dba014407780490086576c35b800f12f235c4243812d048e0a346d982c18c8a1652146c0ef03521b5436e80510092010caed86b712f235c4243812d048e003c0e6828d1d9a37a42708cd3007239843a98237065a1cbc6ce8ead02fe039a146c0ef00a20d1c28b852b0352003c18886451bbe2dec9c680c3184d091e0d486d50dba014407780432bb61adc00781cd1b7e390c6d28e490fde138471c8e3127760cb20d4c0ef271e01420cecccf19cd012602886d50dc24e0c0778051271e003c6d88ec11c8237646698751100a14cc76393bd0c8a0a042c08ea2801f03bc02882470dba0c3c36a83050622067442e87e717fa4dcc29585170d6e4f2c0d480491bb239047608d911ace3b1c7158ec50c8a0a3400782890d0a0a645ef8bf10e6e2bfa024c1a900a203bc42e86d50dba2ff435b93730092071c37082c109f2052c2448a4685830144077885d26e625e457d8d70835306740e381cd035208c402880ef0fce146c28b885d26e655f4024819d03a2074c37088c90996052c06c84c100ba1114362802724710aee6d987ef1d4d0ad63a888050b010a7e06e82c084ab1a349b74241877a249a0cdc3030335076619180712889068e2ce829f157103be028839101de1b543708065270613a20cdca57065638c2077c6d500a2071c1c884fc80f70764ab982d4802f0ef400b407580ba0184017405180a2146403a8dbf2af2014203ac0ef0472014429880ef046201d401b81a31bca12046dd4075848e1544028807b05da01d40cd803d041206743a58d9d1aee1db41448744844314c497840ef80a2088411a80ef047636fc7218d79034700f410487530f3a136a077d3d700a203bc72d8ddf007a461c3a587530ed61e740d187a900f5068e70b82471c5a523414482bb0a120952077c22100a2105c15a80ef00f60bb40cd827f087d03be09682470aa200dc077814b04820362077c08b038e073418881a304ce03bc13e8e4d0d72157c5e346b9848e0c3c1888af11c3a0a245c040ef84ce4eec0e381cd0116068c18780ef09c216ac73244e1861e2c2c82a821e856b105c0968051061e071c0e683110dc24dcc9bb847908f60bb40a5808b006e068c15a93bb274e222471980ee856b052c23d863d025a073413e82b5070a23da20bc22100a20c4427086b9082e09f4133838526f5105e9bb841704ce1f1a20bd37301621b943708057272a156c3008417070a2d6a35cc4e104420144123830f0622295c13e8267150e4c8c3dc837b00ae157c7288e251c260a2415d8bde89c3088418783110dc24eec2708a5704ce3abc13985df050a010452344e1861e0c449b985df04e6099c75740ef9b82369c0778e54856b091c6e08e1d04121de415a44db8a621382110c05104424f5c176830f011608fc702892f09b614668f78dde89b700dcabc8dcd0ae6136a176c2ed033a066a110c051048e088403d8075033600f40ce8d951aee36646ce823f0aa2174c10d85191b090886028892b125e08847038ddf1d9a))) (q (q (ReplayFast.packedGroup 6 0x8069a9835f0905069e309862f0c29064655893ee829f019440d4137860204a604a85df026e182c094826d04e20484a25814303da49ec9a99471029d04a60b0922d012a177c10081ed0322035c094807f064506461198964826f49ec09b84cd012a019476a41378286177c30985df026e02520a1c0690602050c0518094828706440a184bf012a063e229833c828706440588605012a08fc0f680f10286211c964822b031e069a0a1c09503da064411f86ff0bfe181430386150286161c6198447061d064637f91e70162181c01f80950136029c0c880cd08e64e9cae8888b048d04de07c81ed05fe4b2462d89391a3e0a9c2ed40dd81ba04da34ec0dd10a9170e06e85c28d1303749b5463b81ba4bea318c0dd0e3916ee06e87408b6b037438c45af81ba200a26fc0dd0ffd132e06e87fc897f34c43599494834b07b40d2949503960cf223bce8b15dd11361c8957c878f01549914339a1fa171487d43358896197466743159986318c664419394060ce4684407983264c8a03bc07700f216ba175cb4f0cbd0a6e1c387d2832701540298192839b060c10c41ab806e0cd2040c0810355064645081908343116c2268abc8237233430385b51111004e2658013028a07b40e6927b08ee00fc08d81a10bea2ecc17d827d00ba1e0414d41cd899607345d9429b9d320c4c65441cd823607b402e806105f602420d0c01308ee11b423c84cb03da051402b8b51285a14743d981d507ca18ea08dc14b002701940f68013039e0f1c0a780f91695004e1758013083e046c0d08191807e073208dc2eb0026107c0f6814f0392259414d811b285a0bec18a8163174d046e0f682eb0026107c0a781c90536132c5e8819112ca0bec5d940138022004c00e811b0a32243a20fc01101ee050414643c783da00440e78053016e245a19ec01100c20174146431589964b8a175c1ed09ed016e02d836c853712fc00881ed023e231c07c80f101ee107c0298899082a48e428f86312a5906fe14d89af0d4e1ae452a81bf16b20aa45aa862f10860cf214dcb590d3e0cf44d786b914aa078417583150f1e1e1c0df847509be2b6c1e38c5105362d8c25d840b18ea2da462f8b70878f0cf44d786b914aa078417583150f1e1cf43c48307078d137e0df893316c50f1e35c8a5516ce043c26f81bf08ea26bc0f08adf18a22b6c25581b90e3205545b484bb16c50cf64d78b6b080e2db2175cb4d135e2db434e82eb16d6099c0df847505be2b7c56d82e716e2181c57795a285d71adc5b641bf96c606fc4d78b6d080e2dac0f7869f04ce22fc93c80a709920ffc36983db16ca0bac19e83c705f62d320dfcb6d135e1a2456d86a90d7e06fc5b88b6d16b226bc46f878d03ce2d8c34f88d5089611a41618b66837f2db45ac89af11be1e240f381bf16de1bcc34f840705ce2dac5b186d507fe2d94252948116ce2da426f861d156a12c42dd92a28dab2db45ac89af11be1e3441b8b6f0de61a7c1ff95f116ca12945b346bf94aa1ae6032869e8d6f101c4d746a98d3e2d645b782af00ca2952344c40716d50b5e17e952105ae1a241cb46a796ba10145b646a180ae40fa34fcb6d135e1a762028b5c883300bc20c88fe8cdf0aa45fc45e19a9e2b02223c6710d424b12219d2c90ab6003a012c4c7004a1c049bf84f486df205ca5743678412178219fc5ab268d038e1ba819b1c2900962d284c70a8a1afc17e866f0b4a131c38085450d6e19d435f947d248a232c19f833b0a2e144c008823709ea314c27d83d70382070c0e280e3004a03bc13840e38332120a012c02507e210cc1b380e316850096471801d004a0dbc22384488cdf1694263854524f64d1c9aa81008bef4a1c03344979eae00ec80b400f801e125a2edc00f0bed069e00781a68b5f003c5d04191801e06422cec00f11d50636007818c8357003c0d54587801e22ba220c00f0881160e0078aba8aaf003c4724543801e1a72044c00f0111059e007816682bb003c0ae4527801e30fa219c00f086514660078ebe8a07003c43244fd801e386227cc00f16910ee600783b881b7003c06d44ef801e160a274c00f0b0d13860078826896f003c6004491801e249202dc00f00b5122600785568903003c4434455801e2292223c00f101110fe0078820883f003c3544417801e2202196c00f10fd0c8e007866e8623003c42b430f801e1b9a0eac00f03a90c166f88ac108aa34b2181cb332676518469c42ed81ca0a0a117c00f115e08ba16ac24d29f50aee301860b0a510a3600781ed1239092e00780611801091e02e802e848310141fb8a0883cb12dc45d41d9801e37820e9c2ef0edd07465148d41080e34f20e6c0111ac9071e3908725236e1d4c2778b82833b003c36886d70dbe0b6c44240979f163d240ce8f7f012e3e340e385c5039a0ef41e58f8311da3b620e6cf89033a3dfc0e683911f0e13b41c68f8106ea025c7c685c5038e3d24a5b93ef1db2203c1e087c1117a3e0a0e6c1c7012e3e347a48539033a3dfc7c481cd1db20f047c185730b8a07442ca868d0b2620548d48819100a1afc02180b10d4e3e0402b85db1f0e15ec60c8c9d050a2f3a0e8c19d271e3dfa0e6c0971f1a17147a48539033a3dfc01a91870d8e1d3c3a68505102e46a43d685650b2a0e249c08f86838f06747bf80431a0e06747bf80430fda3e1c1c480971f1a) (ReplayFast.packedGroup 6 0x25c9c78285020a066402187b50a2a144caed83cf0a5618f412281a9225a4314005900683531a345e4400b808a025c01c938f0086576c3da852b020a18f41228285041206a415a874b2242416425f800b214509168999131201a334c3a691a91b7a417a082c045271e0a1404b80430d821ed429595db020a0f041e58993178e029c17c8ba7048a0f9c18e881d0eaa1e4c80493bd1fd10f9e2af8405175a19fc89694811d0d0c7690087ad22350be68999131201a447c2e280391cc504169c780432bb601141428bc709c6041489990cb2262403482f92630e961db417c911913b20a1c1558f2116ed0be69c790cb008a0a145e3895900861ed428994c916ea2dea082c045271e0a1402195db020a091689793bd219104169c78045050a2f1c4ac8097020a4ef47f48245296e43042bd90bc820b01149c78285012e4024863905b048a498c891874b0af612fc3b691150e364292022c0432bb64e3c17c8045099e052c4ac865d063a04140a081470162017448083358b0e08fa18ec0f3178d011617c80430d820f2c05880450296051c0a0831d082e072c25b431d8162052c0a381412c06105c188890117590be602186c1014e4e3c33280432bb6019c18e82f91e590c761e3804300ce014c28c938f0d4e07540f7831d12b20cd4892912b1e520f9c802431d80863abc1e385850f6a145c360938f281a11fc243844903320c72353d38f0cca52fc0b080430f6a1454aed92c48ccb052c07c89590cba2f1a17cc0432bb64e3c02b900b2266445c897803506fe0be486443b3a7023cbc2bd8f2707660ad615a879287670ecc04b44e39e563bcc79686a70d56138c791803d1c021d4c3ce94ba89c73cac7888ef30a66199479493811246138c3a691a91b411aae2a88f068ccb4e3c7958f110c96112c797865d0cca2f1a353cf2b1e220dd43538391071a3ca479286a98c96153c14a46a786ea3b4a332cf2b1de63c449568f230bda09fc225865d1246199478385511186218440385d10f423c9c2108cc7084a0e343308f248d4720c428382948ccb0e24795400b8ed61db414494770016250225bc05d096d179e450809d0d8916ee058910d1a191386099938c85f31914a7942498b761d94124428d870e20cc977829a83ff02c498e828c80ab2b5c2028984804707fc01186b5016223340fb40238bce138435a86af05f2008c05894bf11ea015414245e789c20be40ff85ab05ed0be635782f889c3169c35a80b10b423a2221cd33519b9103e2078dc7080619ea207c40508020fa64e889ef055226520ffc1ff09890b3e2438ccf005108460f58329162907fe1ba840f0b56169c2d083750d6a02c435586a30d5e1a0c9ba95c3091253243848b51297a179c212843909c20f742e581ff0f4e0fa475a825f24f613cc236953103aa05cc167895f0cca435c86d90d10a5e032c20887cb042119961c290c721ce323c3b0440fa6ea0ade0148b290712435a014c2b7005243ca15bc2b7046e430c1199081047643dc7f98693109e20743aa84e28053299415b802923ad0ade15b82351fe63c6c01a866506ea103c1c68d548ccb00a433287b514c919960218a64881f43d487b8ff3282e437215bcf1b210243d420782b68c370ffc99e440f8472430c0378ff3006a08243a987250f3a1b24a3184db02e643cca2090d2856f3fcc87a90811e360adc87b43418052103c1ba83412399103e6aa8029081d184e6d183f48bdf186c33285ef0dd6132c41a459387462482209c4031989059616f80df02ca09f419540e78066242c073808d0ad5102601f878087170e2c971439da4c64ae445143998e021abc27a42ad855a184a1a9caaf19ca0ffc6c041f793321ee42028a8682f3173434e417383ee3b5c35b8f6f27823dec7be852d0b8a07dc76b86b71ede05e42a2859506a60f041e58f731ef215cc3468593102a46a47a38f7b1efa14b42e286b71ede05cc7ae43538d6e3dbc0fb8ed7008e1b0435b86a71edd05e60fb8ed70d6e3dbc9da86b71ede3dec0fb8ed707820f2c0bc946882e705cca2a41f79e8e1adc7b786a91efa3dec29685c524c61b1c7ae874d0a0a05cc8d241799ef23df47b983d102f20e347b841798b8a15cc1ba852d07be05e43d287e500120e441ce8f7706a61eba0bcc5730f7a1ec440b8409073212b42c941739ef615447be85c506ea0dfc1c48f711eee15ec9c08f750b2a05e40fb84131dae05cc54187c911e63de2209c3cb07823de42098f728d531adc3548f6e8d6f3d1cac583851ef51ace00885130a3a3a22354c0430d520dd4aed46a9ab723d1c7bd85330d52480c9e08ed68d530e347b8874b0f421eec7b9945f1eb905e6021805702f23b5446385848d4f0e347be8f710d4e3b5c7bd94b71e8d1a9e7bd823327d23d8234fc63d152108b629181c9039e18842ed822d05b50ab653582af0559184e5408c348c1f4994ae78a688c0b0fbc05c88b08a231bdc28845ff838234022bbd459295d12fe21093530e25127e690932288a7099c11f43518c8600e43c98dfb0ea2141c4028350888f052c02ac05300aa149a131c2ef04c60a0a19ed38f0cb9007600a801d0b3a019a03cc8a100f24de2191c7510a1247a2138c03904e10bfe17f85768603120c629847c85ff183c51a84af147509c63c987530e5e1d2c3e2849f239612c48ea426d9c9a091eab3840316fd)) (q (ReplayFast.packedGroup 6 0x45c48a88387207a00f43e883370f2e46a483b86492209105e81e8065082e454420fc3752b15105e8828375072216148b8809922ba45dc2088381100e1e843b690770cc217944ec842510ee459a208c5392b590f6616d8d8d0af90b16178876e848f49f43f19274847b0ffc2e885350f9248042d9881309961f143118410845f004c64541a581e206920c7c2fb01e234c40c7419d8a9e154483640f98bbe176a07bce0507b103c6117819d01f2052c162865d01e203dc00981ed0022019402e8311271e179c42d86c50a0600740b183d51d9d08be0f6819d01f2052c16280a30cba091c11e80130022019402e83110ca21b1411788db07e90bd6008903f07e9091e00881431be6105c23b419d8296019400980f900ba0044362841f062207b42c380f101ee2264123885b0bee160c92382f50339091e5d382470052286422c8d248b07017403285f7248e18cc2c143a7874e0f521dac0c31d5e04b49c64099959602640144397870a259a16bc2d7072d0ece29c91fc804f18ac32f4015802a009a09bc5eb076501a603481368043007c01042c388ae0b0a0b3cd2102cd011e02383b4861f14c4417412b82560c3a2d0c38910e102c605886f88b3b004448041b983b606e22afc6ff13e9156612d82a0831b0634690452b8396363a17fc2ff1106101434b451b9c06334a28cc8111ff114261f786d924ed0b5e31b82d688932cac2248cf889e7234c24844f189ce3b540328c1b0052372c99582af13e6342a273d2e309ce11d467944e7808625ba1b7c36f0e9d13961c4802889c708dc06b428d8a620a3226cc40113dd133e4e8840113a512fe6358403193512165ce86a514cd11ae3358b9c889312c4678444383ba079c4cd44178b42169c42343e7985229fc1548bd887cb1c0c4a543e1aab2217a1e7d611000d0f1e00886f48777167465141b38dfe06cc187431182820f1a185c3d307aa16ac2694085913200bc04283ee858b144c28f862b0c2902e605c83e501560dc2122c869207d000601885eb07660004220938107220c2c36083bd0f6a144c44682c5048a0faa162c5eb07660004220938106160664446839107ea13c443c80310d8213cc96a927908d611e43da851700ce0c44162867f12ae4dec6848b930936296a185c3cf0bd60ecc000844107224e04018937f0bea144c28a85170a3622340cc855907c20f5c18583a307ea11e4235870309f63abc919950486174dfc28d85150bea0e4418584790b0a52fc757903f07750c2e18183f50616007c350430b96860c2c75743e187c200e401a8ee487c33bfc0198f54864b0fc405c8324879f17ac1d9800109ca1102000c44904ce17ac1d9844908860f841c683cf0a9e0dd4000863d082e0f9c29685c5236a158440387a106b2109424280171e9e00cc77c4485aa4a1362221c4430893112c2f5833d0765110e01c8035089617ac1d98001006218f41ba838d00223b74564865d1dce153c2a285330ace201c3d083592362109421383df1dc23b7c2ee95d123420ea4395852887cf00041f083e7082e0f3c213852d0b8a153c3e1835888833b8c01c8d7c88670e345a844179e0600cc7ac43e79ea200cc77d43e19eae00cc78043cf9dee00cc7a643b394223bd40198f4a8533079c14c41d5a6b6021604281d4869f18bc391432d94b21214014424193ee090467483f914250c7617d828285f317bc3a340ed819203b215ac0d712c50ac6243802885331bc46eb8698845b573c8dd41a7838a57ea094c2851759041629c829881af0014133800a808b235c40a402b81661842002c00b071a0e44021805f00ca00148d091bb0cba256428b8bc7008a256432e806506ea02c413f95af01ae00ac0828ae5253a557c15886d30eba40fc1a9410584fe1974032805f016229a45c4823f26323e9454a402b92ba449c14a9004800b0cec015851f013a00140828c0b004a04a4107851f01622c5c2198a6923ae5542094c02501621bf40ca4105813a2564142827f2b5e154cae794a11a49001604e8767008a50d4002409d95921caa015c105013a00160029009218e44bc82d9115214a14e4144802a800b00141ba812920163fa47dc8fff1faa14b44198289156104a600283750252414c3549044825300141ba85510a1a0a543a6864b235243249f790bc800b00a482b9113224e44a480290a1034e4fbca0b82890a12201c00283e0813b0cec1ba81030aa6561432e8959013a04a482b9127200a1fa47944129813a0cec058860f192208fcab5822b0881041619d80b1012e0114082827d0bbe14a42b681a703520ad4059867102520094534931903e608b42218b3b119d0ad61ba863d056a04cc0b541a9874a387a0d3d113224e4f9c8944105808a025c19d8375020a18f45648df9034e0be40d482b485f337d446a832d0ebd069e1a781a6856b3fa4863853f208906a656b8d5111de34442288a5e820b02c4308951f25b2009422084e7178e00a468890aa808b19744ac87708017011404b80430f6a144caed938f020a18f432e82450016445c805912f0a9e00e41bf8dfa8017010c3da8513020a4e3c32e82450d82002c1de938f111a011414281a920123ffc49483eb06fe2e92122c57b16a220ec2c241a9a71e197433b81a91e56083488e41a98cee010c31e8045012e1ed42958cd30e9a46a42e293ef05320ecc792400b808a) (q (ReplayFast.packedGroup 6 0x70c4a240a18da218bc180409b8142026c36641cf895a39f20b2c5ed0639036e0b2806502ca01240c581cf01b605ac1ff8d1b055e31f20e7c0630022033c61588f929421b7c369838f23da0a9a0b2c04d1cf2101406d415d9d5e52fc00880670e16226402b8d0481b728a44c882af13d502a605681be809302a46528049009a2272054ca45080e536a03bc01101e20bec0f6805d09724904125405598da0b9c593402f88da53143688a32803f004400f802f015201dc14395c316c201541ea8abf074a08143a8880501b605744cc825d1309057606d95c300ee0a1c202897a81b702a402a802f157e2d84a50801102c60dd40ec4055805e02a4a50801102c60dd42d585a9047208d41898055028a052c030805d00ea07fc0b283d913590156ae18077050e01541ba8eaf047208d405485a92b8601dc143802f0022036c020903f10d207da06dc28504fa177c1398d8f03960f6203bc0a9039e16a42d58011005e01dcae180db02c60dd40ae863d059608e4189840304022fbc61282e70f72307c0098afc8597101406d415d81b610140ae4265888e1f1a0aec0a9039e16a42d58011005e01dc0b1837504ca08e411a8313059619e4566815d07e221a41008c22859716a437e88630e56156c31b8c2284cb02a40e785a90b5600440178077003e0dd45c08b9d1ca608e411a81c906220c4c69883d917c1073e06d8ba901522d8455f802f294200440b1837503b2570c01780db0022058c1ba81cf04ca10143dc4265803e02a45b08abf040a1d44402802f07aa0e94008825d8c7a09920e7d353039d036e05480db005e5284008816306ea2d8455f825d03b3052c03a83b503b1097600f80a901b6570c5b0825d13662afc1028751100a00bc1ea83a50022261c4cc89c704cb21a4576872b0a5204242e585f9291d09761ba8163015200bca50801126a626fc0678075039f120c3c188692829036e11c80a90b5216ac017816306ea0c4c0e7823501b5073e1ba815d07e20fb436f86d3078649e412e84ce82bb014c3e3931c81b700444d68b1907b219e429540a9805e058cae180db04720c4c05d815d00220dd476a8a89080a2ed460480a90ede343c73282af00262aaa0aec0db04720c4c1ba8163005e00444dd89cb1daa4d4c054876f0eb2004c73240db82c6570c01780bb01b60fb41f581cf0dbe0a9c4ba89ca81b72a241ba8ed5002202040ae8405176a3024067935300ea33fc555942b01b6343a0aec0111376272c067935300ea1d6406dc62f0e0621a4576815d077102ee54483751daa02ec1548479155502ee1438911080a279c1558a1481531c0c31785430cb101de28a85230afe387a017c01f06ea00bc11a83f517da0902017c67f16c2007c1ba83f5048200bc20283f713d201dc11c85ab0626287c17182e713b63d044d1407793d21bec11f8abf10da0f6c17d82ef143e12ac4d189db0cd2563c1658736805f0dd412083f50cfe2d8400f8163005e0fe464081e700ee08fc43683d507b60b7c17d82ef1a5202042558b2f189219a437888c12b1e4a942b686c680ef32041ba824107ea08e42d583131a520b8c1738c491e822cba017cb61003e27c401782390b560c4c51f82e305ce27847a089aa805f27c411f8abf10da0f541ed82df05f60bbc51f8395095612ec4d589e10de228c4ac782cb0925007e1ba81632b8601dc01f802f003e0d3c09f401f86ea058c00f803f00ee570c0178eaf01521edc11b827d0bbe019c029823b002207dc5768d8f017619ec1fc8c8114e22ada05dc40507ee0dda054c0110cfe40fc36f872300a900be1ba81632b86007c0ec8b61046e0c4c11d8abf00ee00fc008812d00ba00bc06191c902e202a405d884d175a18f49aa8b1906561014132846a817700fc0b1837500ee08ec55f801f03b22d84096801100ba00bc06191c902e202a40a68237062608cc3db827d0612033c2ef93b901b626b405d89532b2a4d540d4870d08f90dde4f4898f0552273200fc16306ea1f1c0a5801e83b30ddc7c8837f1f2d07562868e0126c23e5a0d1c54103b106364cc87b907fe068a09fc48326a607da06ec0dd0806101456940dd932e10044ca40bfa7c622b2041c1d507a901e681e8477010602fc20b841100f2010c00887c700ee16541da802e817f10448bb841700f2020c02184771e8600d405f915d06420dfc2a79077009e224407e9161289200443e380810b2a00bc28d94b501860ffc30d874b137242542c5813f0e0d02fe20b807908ee1f1c20b808308ee10449bf8513297a0f741c5857b22ce3d0c8bb80790086165406580bf22ea0ef48b094b50e9646f46ff909500ce04b457a817d046244ca05fc477010615ec8b3859501963d0c0bf8e0e81074544041838522ed020eac5915080f3017403c8595007241dc02b915d08ee105c2aa917708220dfc07e8dfb1af6198203cc08322a2015c8ae850322ed007e00f83f300f1020e23b814b003e11341f98477029634840b8937f0a2a0634226841122ee41dc072805722ba112c20b8f43240612646d5874b00de01b4035876d212a2764041837f017e037414b450386f6562a23bd17122ee0e2481e84771e8645dc04c87e920ed11de23b8503082e41dc81e841122ee45c488280990cba20cc658880707960f043d0917522c2517c276915d19b2580c2c24503a2ee0e248b84477a2ee) (ReplayFast.packedGroup 6 0x34ec0858d35017604e2085ca27015e2cdc0ed84af02aa044420181171989034623680d1192e350a068cd41015e2cdc0468bc4816f02bc45a8b36816311fc01440af944e049c6a18c8d015e34ec0ca84030272331408e8ac30276034469780b10fee12ac05b40d1944e02bc69d8403198a04e40918195191a049c6a1810f08a2042c09d889301ca1fdc25584ad1272034469a413b991a04b451382af12f60a2c6a0410b944e1ccc39a87cf0fea042c0e78d34815f049c6a18013158602bc4f18d41027634bc64682af0de2289c0f3847105861e3209dc469094a573c71040af991a004c56181271a861bc40b88a27198a066c09c89330992350415781bf015a11c428881d70f1a1e3c3c480e50e6a1e1c3be8253047202ba093d27b1a76289c09c8403198a133405382670c2e0f6a091c2fb178904760098d3b144e100c08dc0651989030612682ec816f12b40608d348043350c3778a2705ce2f14010878f2bad0086259875b249e289c2018cc509d60654008802129e221a4166402189661d6c927844b144e04e42018cc509d60654008811b1a5e090c08e80211a6a077405b8ca309710476173875b0e7a493c0dc84288237047c42841178eb61e1c927844f089634bc1ad892119320e54205848e817734ec5138195080602ea089c2d717890446275819482171fd451381e9074606fc18680ad0c6205449388d4303be39f459b84ab0a1203046bf842d1a5d03461d1850881830d6c1d18d7e8177164c66240b1889613ac09694d129e2116c66280bb016200440ca862d10a254f4166843710d2244a05dc4eb10ce12a2058c14312d102be59b927b1a8607bc04589511e821324a408c4f18aa13dc1eb8d3505c6112c1ca815b092a4a249a8849b02760344085803303c902a664681bf061a289c0f380ad01622b0c5478d41055e20b43c78095166e02bc05482be81631acc6468a2700220f844a98d410dee053c0df80b1166d02be0a88153284a313a054c10f26a634ba051c0a9144d023651387f901362b0c054808c81371e343ba878f05ce289c0f38307011e026c60980a9057e043c697950f0c720974627409b8f12079c183810d015216d2047c15302aa313c69a82ef1152376c16a8c12811b1fe43c687750dee002c04681b702a605544fc8c4f1a6a09341778dda811b1bdc00587f90f1e1cf41738a2703ce0c1c15f809b0222045c697808d030a4d3407288c71a750236096894d12a2023c04687110ad61cb47f480eb02e6061c13d84b301b211b469d409b8216044c561800b823a304a002ca27037e02b4186801112a218f405d8c8d1a86079c00280a30de2313c18d82e30016026c3c7878918262b0c39e877d015e0bec59b891902a64aa4060824f057e08740478113052615ac7db40afa18e3fa428685330e9a46a42b1854d0a961a22051c005002202ec6a1863d05de028c59b82e70235028e1778005144e079c00880bb1a861bc418d87890ec61e3c394878d0e6a06fc0518161158608a409e8cc504ce10bc0578d19024634bca78927e824711bc453835b1c52082c8c281270ef6048a09ec375027a0c7433e8d2e8237431c7f4850d0e9a46a415a84fe8137079c00880bb1a861bc418d878d0e6a1e2418382e30016304c08685b502ae054c59b82fb218e3fa42998e0f0269002e33482e303ce1bc418d87890c5e18ec9b2815302b22cdc17d809b1fd212647884005944e06fc05681e70022001416b8b370176350c173800b24fa25ec3c4862f03a6313c33481530c7502ee4a982fd0235002e51381bf015a0b5c0668c1305ce065c62782ef00ca002c6628bb10176013407b42d7800a2cdc6a094db055e1bdc561811d823a289c0df80b11a86491c2ac824d0655030609c815305ce4d340268d3a81635484359801105fa0b5c42f8c4f05c2575c3c787890e521d8c3be80af1a321acc9439353248e22e4058824d00ca2d442db87571a6902be05680af043608fc04580c086572464627428b819a02a44bd8ac3055e35045e2862f000a074c59b8c4f02a60b8412e8a8f1a8509760f38669083a18ec3c441dda32a09720cbd27d0f120774183891902a60a2c2da4005991a289c002897b00ca004c18e40f7880634ea002c2fb144e06fc056832b189e079c0a78ac3032e0abc6a18d4106821074334862f0f124d9431d809b02b634d494e8d3b0806331409c826708a6130c00280f6829f004c0a781d886570bec195434185be0b9c1718b37189e0cae19580f10146351ca6d432b8ede25ea18ec4131a750c4e1238c5f09164a8a16ec55104410b2e02b8556853f1bfc665429da4f6050cae58ed484bb368c0ca413982722aac0fed5fd00ca32a209ccc7319e6078c18395fd195233d437d81390896097460282a9021a0c6c3c6878f0f121dd43b181fd0e06229c9138a0b19de0a74987824d037e16c40569215053e0afa0fed5fd195233d409681fd094a338c1ff8a0a853f086c14f815105ba310212ec139089604b4361935303f904e6afe8ca903c6097467b82af005220b4234878d0f1233bc39a877d021e2ad409c85ed01ca0b2c6028bb3050a501c6a3828105fa2cac620824d269e33e2165c77529f625f45d9425dabfa32a423a86c306820aa4602424b8b7e1a142d7420180862ef20f6c4391409076607881ed248216ea050d35301424a1c153847f0906))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c0af804d11e1057e0af8909080e2ffa0afcb5718d62a1c0af822f080e24220afc5b118da1bcc5f1861f150e242472689c502be2c340b28c2905de05b44398bf50306319c0c281b48307199c0aa8182830b52044744165938a24245f18c6d0c3e1bcc2d8815f161a054c0c1866918de393417e84c5121216c463686f317c6187c4e2815f161a054c0c1866d18ce084c0b24183815a16bc34e8769051e208a0b6ce4d0183004405280c12469059620388f082c3004452c94bf0c421ab20afc1db03ce2c320acc54f0aa241820abc06109e5054640d8048829f3804101850d006a3cd206ec0dd052d050e2678403080a307a089c2672b7101c67f181430b56050c038826702260f247eb8385046a08e47ea827f0325044e0a185a904ce01c40898fd7079a3bbc11c8fe103023f5413f81830d222bcc3f3825282273f8403881810a5e050c197838504760cc4777879f006e055a038c14f028605647ed807102260f247eb8531070a00dc26d87950f3e46f439382670e1e29740b8823504723f1c7ea8dff07fe337a089c15902a23d14045814302260f4a0acc143077e0f0c7eb8fe1006e136c3cf81578e4e08d49038fc728c63f520a8c14302a2055c7eb84db0f3e1c9c0ac83c31fc205fc49e82351f8d05660ac817d04723f520accfdb00e205440ab8fd7070a14c41a141578a824eca0a8cfd906fe153c19080330a8205449c08fd709b608843ca863d277e08d47ee8fc71f6a032c74b415180660544133938e82a33f4c7ef8fd7051a3ed20a1c2670286053e11d8eee828715a47eb838509b61e7c39384c518c215a47eb8cb3047208d47ea8fc705ce24f209ec9a113ca281c12389fe826b0a045d64059826a11ec02c8c930277001401084011d2504d632e804300ca4a9a098c53d082101ce80f8fd100e63f0202cc065067a11cc3099381111a17d49bf83bd00b1049e368843509f1048e9a98421264248ca08eca9b0cde319208dc263184d045ead781008227099c42e4111a93229a2086c427173e1f5c3f087a10e62223c1ac410b89ea069c27b40f79ada1ed2068c239217608ec7898feb046a41fc13390d7289e1d4c392803500de518c36490d504ca05ca060c2610cea56dc03a40bb94d24d4c22e40b7a77e18342ec8444815f308454940a98ce610f2051c09f074d025617d823e811f31ac1ff89e4811b51fc6c34021811e008414e806501290086047808d189a00146458a2503ce34fc5c386690042056c699809b0272130c05485ed062e163c05140a98332488497e4021811e008404dc0a7027100860468c4d1a7e2e1c6458a25083a1e243be9351049a00845e1878d0e6a023c00280af01ca02a417d8ac1231e04c404d40a9989a19a420e87890efa0b2410d878b103e1bec255819f01521a6a057cc8b144a10743c4877d26a209343c5881f0cd2001459e84ab02ca4892010ca25000a019401040a39166514a047cbc3191600140468c4d144a2cd41cf87890efa1e3c39e81531b92079c008808f1a7e4d3c09c824d014602bc1ff873b0312061468b8d33095603941d182830c12180437e8405260a35fc749835d0fbd02be0518b35011a31346458005144a0e7c3c4877d011e34fc9a7824d0cd237240f380af062e17b413f40af8116028c59a808d189a322c002839f0f121df40478d3f2552086c054c58f047d028e59a808d189a322c0028a25073e1e243be808f1a7e4d3c126878f0e7a19a43c5881f1b92079c05184ab04a23452051cc8b144a02346268b35000a0e7c0478d3f02721e2c40f8011014602bc05485ed0c120d5469987df032a0e8c202815f1d2502be13d81988147028c0028c8b011a31340478b35073e1e243be8d3f2552086c11c934f049a04e43c5881f002202a42f683551a660654300860907461bf425394f90b1a12040e4863512d502a61cf89810f11028e6458a25011a313459a8005073e023c69f82390f1e1cf40f380e51a2a0c0c59a8a25191600140468c4d073e1e3c39e81531b92079c0728185011604e41ff88b31a2d026e09681e7182217840868134811f322c002808d189a2cd41cf87890efa1e3c39e8dc90272181c0a982fd0b560cfc49d84ab0cc6493406082c6811b360c5e1808d011e34fc33a82f304ce24ea047ca251916001459a927d0f16207c3c487630f1e1e1c39e82e70d060ae437d81e7060e251c177809b02da34cc18184d3048e317c18983550cce422465580cb047a1d82046cbc3011a360c5128c8b000a0bc413380a30f121d8c09c809b011d028e096897703a6178204dc21b242a06fa047c0a7047d02366c18065158100862028cc2801752045db4005991a002c08980051789002e04d8d410042023c00595b50235002e5e2809b1a821bdc05b878d106e008469793410bda1dd404780af166e02340058d43261e0bf44a4409b811e01945138cc501ee368c047cbc5011e00146a0408f95860c1c0578b37016e2f143c6878f0eea023c04d8d42804302bc59b80bb158600846a080b70146026c5e240a38042350405b878d0eea1e3c05d83071a86023e5618a27015e2cdc0ed8bc5011e0bf40548c13021a028c15f40218c5a00846a188891789008634180210cfa34ea05dc0bb01a200846d18d3a804302bc0108b3681a311cc67e40bb9a8202dc3c780d103e202ea068cd41016e1e3c0688d410177) (ReplayFast.packedGroup 6 0x994226814b093e029caee426f806a37ea136c52d06de461a12ec5c5000906ce03282f6833308442af8199111a06ca12cc2110cb9091617e802384221bfc14f81990002099c35d8da3004508a608c82588423181c49b8607027231d475941ff880a2e9a0f5c2ef0451076e17281da815f55cc05741e381e20972093c6df024d07662c788d8835314540d4407180e23f920e6c00110b10726000897e838f03c40ff4051846e0142023c047057906a629181a8834714e4931832324dd05be6d1800082c30e84200830482530ca40f582450421038e11d8235047203448f78a6d1f923bc47f4806f03990296178840509b1016e07189c0805b00b451f83f91a5100b620283f7143d00ae2d5839912190006133802d121a00040158ac900ba01841fa828900b603cc5d6405b87ea00b40158ac9244e08e400081d9121a16ac11a84b90bfe0fbc8ca82db07860bfc4d681e3224900ae000890d0b52168c1af802d047200040ec80a5121a16ac2d48235005600a40af805d00c2016c089826d176226b490f830904860a2202dc90d0b561c1405284e918f500ae260802d000224342d580a50b52047c05b4001814a24342d585a9047204a4015890d014a08e45d6812904fa177c12985ab0b52168c11d8235005a489c124809d116e0004153935306d60724698818706320d149428303212640bc44d8f3a800302940168bad271e04a411d8001244e08e413e85df297e3abc48685ab046a006413982b92bc6134c181805b030e0d148a19093205e3cec0e3893c82532eb4052890d0b4600b49918057025202740844129921a16a42d183111aae02942d5802d0e0a4efc141816e814b24342d585a90b4608e401680a50cba1c140d18129062201049918d5700ae295c0b080288347029448685ab005a197438294bf0b52168c11c8285057e0c4402b8d5704de05be739832c814b0174052823b121a08e4089812907a60b5c5d640a5921a08ec11c8235005a0f241e180a503b20c2c02e8061049e0fd40948bad24d61672052c90d078608e41fa8129122a4c8a016cbad014a00b4486816f0c0211fc129889707e905be01694bf02de08e415f416f814a2234029805707e20fd2052c02d090d016e486823b04a6225c159402d941e05bc11a814b0636033411c802d119e09f45a2402d921a01740a58061141e05bc5c8831b028a08e40ff80cd08e608d40a6858f00b61244052824f060603e413e802c80b715040d185df04a6016c12180b90e55016e0e5805b2a220f6413941a384fa0a4c0d1431b8472283c0b786110a82052c059416f80ba05ba18cc90d0786537a18bc9a71a462d02189d0bf0be245cc3239168861f349415794368043101c0104305880626aa0dac1b513c90be606b8ffc84531c7c114821a85e717d42fe956b078249a2160c2c102e50bc625f89f084e343ec881817321de09c47fb420f86ba083a176cf3f22b201e481a94b722dd091e4d28a2b13d6091c51142e1a2da40cc7d4853f20e100f601b803d1e0509160f389a88023004412241578022055a0c1c011030501d600880748577004415d41b3802206ca16bc011077506a600881a8810b004404242d5802221a2166c01117110b260088418858f004466840a580220292161c0110941003e008800e857f004447a42b18022328a14ec01106ad0a5e008842e852700442d6428f802225c2146c01111f10a2e0088dfc851300445a1428380222eba13fc0111c2109be00886ac84c70044689425d8022243a084c011021106f600881bc84a70044431425180221dea0ddc0110375093e00883e284930044423424380221bf211ec0110c9d08be0088628843b0044312421b802214a2105c2af0561080e87385c521d102c60c380b083fb27241ff8bf683f7013467d41e980760a320f1c19301ae025c0f481e31fd107a604b819301ae14cc0f490bb19a61d348d49051071220ca0f4c193070e025c01c81930a664d9a0f1cffd00760a347dc41a7a32e1e5401b8531063e07ec73b86e90aba069a0efc289009e25020eec31f0e8606aa0edc98b08ae27f20ebc3d11c960f6a0e9c5330a5a402a0e7d00b01ae3ee40cf8ffc837316bc3b49432836f0bf432b41a78b7a164417c41a18b8a4e420cfc5c5072d066e9c783d4832f26842038b248327035c7524189a0120c3c7fe4187860a06846f8418589764c320c1c06103e212da0b6c5370a0a1dfa0b2c0b92859056e1438c2704dd05561868248825f04bc0aa8bad02be0fd476a8011250e033c5b994a100e905560978155055e07b20aac297025f0c1c0b2816d025e0abc37b8aa71316055453f8669083a1e24528815f154616c4265861d26a62a720aac16d025e0abc551816d02be059409782af131639eca87891f153a187455386f7060e0ffc2d88a971532520454f866709961e2493e8f41149104be502816519c205b454b812f05be015417184c903de4bac61e412f82da2a9454b816519c21bc40f18e7b02be0c643c48a1d29023354333812f24f21b6c368953b187a056c31d80ad123d04be66a8ce10de2078c18c8789060e2c9c4b98155096202f4326812f0b6905b602681fc82cb27ec0b2816d26aa32a20b6ca970022057c263802525aa070c0b6859f0b4a394a0b6ce7b0022057c1e883a51ca6182c9a34165848228749aa82af15460ffc54c415f97ea)) (q (ReplayFast.packedGroup 6 0x562c28c411fa7f21914704402b805629ba088c30f091902169a78d15049a5592017c1f108da047caab88c7005e241402b8041010904160828403080a3572082ca3f080228ea07ecbc7172e2e3c56e40e7880a100451c40d1832e2c8a043c8fb000900b60168cbc80fb02b40f085c280db08bc150406b810e154a033c0cf01fd016e17c90032b62025a025c39d2271011eac58ff6808b07cc22a40359ff2007462e85050a6d00ae00288e9055207f200ec037186100360038009a1ae0024000825d21b1002600390d7208e154400b8feb04ae0074015801f056e015c3e389d502e6284478994b50e961d4c3a8874f0eda1c943c2881701a243642e2826d020a20e48f08599219e41fc285856f0ae21bac1188e05056a0ae40be86c905d236ac004800d00da01ac0f3821703ea039a015c007003a435c8238551002e3fac12b80050b8a4364015804b00ae433401a874b0e9a1e848d487e506b221d41ff842503b603440144035a40608ec789402b800e435c00b80050b8a436400e8feb04ae275403393231e2600c40b992030e961d4c8de872501a23c4c2e290d900520d4486d802b0a8208d483f861b006a20fc11c90d528c642ea01acdff219d00760fd8017a1ae099c86c85c506ea3fac12b904728aa0e744058f13102e08cc1d9907e800f005c00e8007008a00d41e0804709e100d602d803525c501e631f824a806b011401483bd00f20e241be84591fee437c01a8585080a580c5124079808a0ef402d8043254e01e202dc02906ea0e34032805b00fa097478e407da4c60e743a590df0f424134a24866107ba115c0b5407980521f5418b8313073a040c8814045808601e403e91a100f201f4014811303360dd41c680451fde439c1ce8f16808b01141068ff70aee3fb203ec0290faa0c5c1068e5c80f301e427883cb0c7a00a4021811300fa0fd448a80ab0402029c07e938f06e20c4c08883f507de584c0e581bd0946098c92282fe82231b64a3e828f060503f61f586df262e130203ec63d0052010c089838d00ca0cec53494cb0b8a080c19c90df09da0f7c68b83c70586106c6cf407980f20f2c09c4079a932143c27b84f503821b3c119823701ae0b6c4154007802e001c08980790406001203cc01700f201f205ac65d1bda314203ec07d000900d6014838906fa3c7487d90df006a2a0c2c29103034a580ca4e85f302c101f602d80290226171478e9263209a1d2c3d0807d077a0ce427680b506fa101486f85852c06016451c40b58052044c19c84ed0b8a413478e92630e961e8403e87530e4a1db42df853901fa437c3308115289210ac05a83ff10961fc40d8806d02f6055207ec38d0b0a0694b0183150332336203ec4e7142a0ffc202944919620e3486f4079802e016c29c802900860f04740807d064e078c1ee858500f2171486f837d08c2413203cc3c109ce343a003c113000e03f2022cf1d0b423c52003c029008a083478e80072206197409c83cb21f613b43468d3d004a3512003c029008a083478e8539000e470c32090fb0d26138a003c539102620748de8755296a461c0b98007293a0f7c86f40458b8a0e2402294ae803b007403c8391008609747fb86c107820ef478e90fb02071a340d14079a7020974881401d803a4dfc28b857b05060e449c0804300f2040c08883f5078e038409a411198a600bc3678b008207044c2fa83d705060e449c0820105e60a045a540798bea0e4402180791d5e080407b84bb07e901e61c8805b050605cc9c081d9076a4dfc28b85130af60e4402183c7024e48cca9683f480b7044c07e401d850605cc9c081d90722044c00e867700b601e407ec519000901e603c90e3041a3c6203cc12d28e5016e1c8820100b50076141938104ba09c200bc11302d243a400b81131ff217d41e08f1f006a4dfc1c88081220214cc03c858521c200741bf869f29e501e60a58075076a05ca00ec11322020dfc7fc85f507823c7c01a801d00f218f4a7940798226413c1c891011ff214cc2fa84830782109478f8661006a03f200ec39103f5005e089910100520e240b490e91ff2040c00b80570b0a007403c8172803b044c00e40178226413c870801700ba04440b9801d90ba016400e82b101322f1a088c113220200a41c4807980860d449538078802f010c95380168207019402f8113071a43848808029071205a48748ff90086413c00b810302e600e408883dd28924fcc3d541119ff205cc01c8545220214cc1a4917921fa3c7c0bf81112a2a43c2088c54522f23c7c870904f009e0c8401485dd022250ec211908501860792088c5dd0a8a0d248d083ab0752127421d821b0592027453441038a8a044c827804324c2040c84d85fb21e24db41d58250802f044c8808029071214cc02180790cba02641a8838102e6201c3d086610bca109487880170222540a0b4c1131ff205a41598113220205a40148389209e15447fc82090b0a4e3c32e8099143a07b45f581392b9e520413789728413044c827910100520e241ca8ff921c2517c3d58755053e0822159c1132202413c0148389072a14cc1c690e128be1eac3aa9187053f044c01a8f1f046615e20b4c113072a4e0403c828302263fe40b980390722440429987930e961d4c3a887a10f8a1cbc402829f21c215ec0b490f0853f044c880837f28be413a141c3910086) (q (ReplayFast.packedGroup 6 0x2b9c52084a515d502a65d58bb914c6129422b8bca80f349f43c882e70df60c1c25892a300f20a6204cc1391b4602b4007809914be2ba45e48bc10e7602f405440ad880a02b44f18933174502b60ff81390026573c2348a5f178e2ab45df40a987fe10145748ba717822edc26e84a5021e2efa04cd48109765494a71408380ba0ac2018c031234204da012c05d02ad003e0418025098e481c041865701064ce4380800f0106131c01188d526aa49ec4df8bc525aa070c03d80990b4a4b2405482a7274d02a62f6844b054a295c07e840508d22e9a04cc0230ece08f44cf4083801e33ec001825903660112007c00f0b5604e2007c139048a4b540e288d5098e00940418701036e0bf4301860b0d7a4b2400781d71a061efc18040938486286a041c08305fa084a041c0930e0212f427d81c50382358c04c86b104ce020c1d8824081330bf412f40938e0212f427d81c1038a358c05482fd010719cc35d86bd0c0606ec2d583b70b7212241f8406b831a07dc252845c80a31cfc2d74039928629dc56c40338066000c1c9834b006a099c06c804506ea00e40b68004807300e402885951eb21714616853a80a300e42f1805104ba40f2028c03b066e1e5c8d4879b0fba20142c085f9023e17342e788fb0b8a17042e3865b0266378c26f80c50862118a01cc5e32062405c7ab903b092e196cace81332b62255406185cb27b240aa019c039000600d406c82670bc619740228375178e0a1402890391eae377481d813303a213ac11887b708ce3f4478087d70fc21f6c3ec857500de00cc8db87310e4e205c414859b044603ac07480c70126165c2fc86870d0a16c405680c502ee05e2028cbc705020a141c680450006099c1ba825d20423d642a78133021a40b417780e127724c6405f4039871a000c01a80d904ce178c32e8375206640d4818901d178e17142a78561101a20142c09029050217a4070838d000602fc98c8c26806b0114001826706ea014404c803500d6010c1c68083015e45bc09c833b00720c5c106810322be0d248b4403980060114133809906ea0e34057916f00720f2c1e0831304aa457a057c6450b8a0ff48ac4083808a014432583750006099c035838d0c8e456c01a8039026213841b380c3019603243a5916503021db42f4907502b62762035c06b0c8e192cac5914e80d735d4322958b22910146022800304ce0dd4028806b1aea327c6fd957f06ce141c3a8896d20e501ce11b82311c361d3cac58817228e451441c908c80d7000c32e8bc700a2099c0988285046e11048c3874d23521d4440282ef071a0a041ba82e105da17f42c08e5722c501460288595008a0dd435180510b2a000c32e8bc70502093414282671f5e01945e3823704620bec7738f67015e068c03786cb0d1a4bfc24c4051808a04cc001865d28d5011e023800c8097205c41c404584ce001428c841f001900f60068e3d24be05ca01bc0c90cb500d60b985950582191c7d34017813e020a001c03506ea04e401e958b04ce0e4404f8c2b014e017c0318065071e08cc11b80030e2a0114805801702d600dc2a9847500460144135404586ea562c2e28169006e034c06a8475008a045c08081a905aa1824300872b0435000e0018192802f0e44133801706ea00f4ac58abf00ca0e3c8108fc300961e54198404b86ea05fa001d03900e63f448138575078a40dc34981491082204c0018497236e08942a98824807b099c1c88035157e04e40538065071e0dd4006804b02da08cc11b804f040a1d2c3a687a10eda46a401e806b226e4194a24819913b101ae23a802304d650a426983032295013e41e8192809700341c88267006a2afc09c809f1856029c0318065071e0dd4119823702b200dc23a834f00462b5c184820504d61d340c991a902a900de24280cf0f7100d601a800d0722099c032838f06ea2afc01b816d029e1d2c3a687a10eda46a401e913702fa419201ec5c52272153c83395990ace013c4a083dd0c7a065a01bc037007a40646e1900f0a9e4fbc9f381ad100e202c2b785711f9a1e843b688170b3208c47dd82f90322512408a868b052206e201ecabf029e1d348d493eb00963cc201bcabf202e453479a91371cea1b1c901856f0aea15c43a5874f211e1e843b688170b3208c401e9064806b099c1c8813907aa017c031838f06ea562c55f8189006a377480f90391e0206ac01b87950f32238429b87a10eda205c7e8856f0ae216641188fc1007b064c3309449022a27643458627037100d6ac58035007a3ef44b08eea807b562c4b39455026e00f401b880710163bdc3b6881703be47f4777806b1dd906261338391157e0dd4ac58065071e005c0c485c5204200f42a783371f8608843ca804f0c7a1e843b69449042e06661ee8197850e06320c4c3750722099c00b958b00ca0e3c80f90391e0206ac3ca8fc102ff1e843b6817d809e1554a24821707ba0fec1ff8287031a11d41f4417bab32171489b944920c905b6713901882d72afc0ac816b092e40e40c983370a6e1e642b98817204e1fec1e2903682d705640b48fc3129e3d620b4c16b02d20f140b6803b1e9a46d47a7416b82d61a540c4416b8d260d8a0b4c19d126a3d520accabf20323eec807901705f24f9ca2a85731016404440b83c50ff640520aac1590ac904d617b8127819e117200bc375002e) (ReplayFast.packedGroup 6 0xa8c2ec8a69024640c48198fbf1dfa3f3c80985d703f215442ba81dc811b01142a2808d08b902d6118800301b62b2414b867d0f4602d405c8116816b000c02180b481b700cc13b80650006011429288d101b61ee2090c02d000a012428c411f805a23ea08dc02d20623f047f1902b0bf6407a08cc5c50325016e016819303a6016a089c02d0bc63efc818903312ba40747ef90351f9e07e419085d30aea1d22086c4d5001e1342026c2610099037606e80a5055e02ba07ec001001e31ea077d185146500d60af82ce805b002c01a806501de044c016803500b2051c0a08083019a09d492380fc81df04e401a806501de16a401680350b460d7c0b7814b01e2020c080c2390002003c5199185135a2ec40af8a4c81df00b401a81470282005c04140df828e052c07981410cba09ec03a80cd913e0cd2051c0ff019e2342039d32300a60c44080849e806b04e401a80a300e602e600195cf00be2acc08680b88147033401a805f008a00b402080a30b0a03bc06f82c681df049c07f40cd806a000c564802d0082027407a828d03290276001865d04f209ec9138ac917161404133804101fe07cc06a816705b202741198be504920424107865e813b073411f85851f2900d6016932300ae0c447578041006a003404e800f017a03340fb801f0baa4d942ac82750da2035c93c89ac819b04bc0af815d11d102f6499849e813b00d4006802d008202f41fa80a5003e00440974035865e0332016c02d006a03bc02191a1005a019401680ef013a00d408ac5450086000c116838d0216003c022810d011a0632086c003071a042c021800f04ce0a5c05a8ac9022a489c2c6823101ae1b8c56683ff021a2c3a077c0ef0271045e28e800f13c654945f484d5075e1812077c02d00be027401a800300e602e61c9826715da210c564922701620dca04ec139005a01940168045013a117404e802d01720e3402280cf1856037ea508110813b00b405c838d000600d404e80c9821206a40ca40b9805a019401680b90147099c022811108ba028c0678c2a817300b40018045006a2b24913826715da18f40ea874d23521d3c40b8abf06ea562c1c980b1286e02e40d0887520cd02e68a281331f2d02c6300827f06ba0f54084823317c900b605880b9005a016403940b9816200b40218eaf297e01cc054c4b5254e046c027402580ba007c06480b906e22f4428e802481035484030805d0d6617dc92380cf0dae1b7c13b8075010202a2016c02d0271033600f958a805b02c43f9802c811f07c4142870308f2033430485ff120a2b24069802710d501ce8f780eb0019013e08b8098807b003c381867d09f900b60ea874b0f4202c403980ad005a00fc11d809f007a013c02b89d5100207c4463821d01de037c05c8454809f007c002958b0232023c0bd403d807e003c6d18eaf13aa015c00f8011000a562c66488e9163a0b9c027402d824201cc05685df03aa1d2c3d080b1001e00b46d188c718f6302c11f8b5117da007c1ee80052b1605ea016c12100e602b42ef80b1001e00b463d81d50ea61e74058800f033608fc6058e05023e2d446a38049003e00f2016d4bf024201cc05685df0162003c31e86090cfa04c41298549005a52040558395027a0a5469b8192827b00142028246805b00b4a16801f052a23a458e82e7032504c638185df03360f6c11f84bb2476225404984890e5501ce09080b10472481c11b819b097607ec11c8abf05de02c400781311816047c56a848316a2007c0394131a97e0e540ea874b0f4202c40078aed0c021c0c33e8093024a489c165801f000a562c0bd83ff02790496329848109de1a02090c0b103f60a141778239013208540588eaf022e047c56a848300e603ac15b411fa6a603f208bc88d0e060f9421f40b181623b52082c47302ca124207ed1ef00920032058c0b1017b001c02183f5014a02f408c80af055e0aac06e814300ba4a1c06780fc817b0fd4021836900b20b542c28324816302f406e80a5020a02c408c80af08be082a058c3f507ba07543a587a1000218f405880052b1605ec02b89d507aa0e94084854906ca24b414a8187228902c612283f50002007c02b89d507aa07341d282fb1a6204245ba8365081e02c205ec0bd014a045c08cd58b025e003208bc0a5015e007c43e8143055647bc006410587ea0a143db9407022d02f612280cd00ba01840008613014a0b541448119020a073405e8233046e0014ac58309135a013a082c2fb038d02f600f81050c2607340b08233046e0b9c05688cf1762037c41d80bc81d703ac002411785fa0732042c669010904563818027171607ac0e08c8481cf039c3c14085810a17b4912410f859a063a086cc4b1189042e08583bd07da0fac0e2935e8207073476a410183de149c4a240fd8dbe0a22075c0db0271034e069807881d300041ed40e7824204941668d3081c30bbc00540a5814a06d2069d5cd01590326a16801e818f0bec00540c585fa002a061c2cb003d02f605c8490815f039c6ad8403147902b613e800a815316342a3821a81330a040054079850a002a026c2271001002e002886f137e002c5e38099172d002e4df800b080e2f0a005c139172e079c03c800f0de618f45e4804d0016062c52f8cad177d01e61ff8bb7094a07fa005c3ff080a112cae78443009a002c054807915c6)))) (q (q (ReplayFast.packedGroup 6 0x1e405680130422023c000801508e6195432984210036018402e8145029a17dc0198038803711cc056812d004a041443e82d305950056003801300f2084405680770bfe489c030805d003620ac026816a8027001c03c80ad0006004c00780690182000400a881b02410056020801a802701740308015000e01e405685df0006008407e8145029a004c0138023006600e443e801e807302b400180f904d64c7476a4033809a066c11f40238006001c03c8013004e01740118177019e037c10f4027815a177c07e819300d600cc04b80c90076067a009c00700f202b42ef80fd002a04b40018013118e302c2108b51004a007c69b4025832600cc02d837b0119008600380ad000601dc00d8021004a087c0bb8022804b01dc02e80610006009483c816100ea027c76a4025800208fc026826a8047000400180388043001c03c84b9015a177c0f8818325ba03bc2ed401b8016052200ac00700f2000c9c7400780060b7c11b80c701c2031400380210bda016402e8da3002a112c239801b004a007c0e6836c80373324068801b115631a200ac003046208dc00380c7018a00840ae80591b4612e401184d30392135c00a822900e9008e0748ed48043197423c813a800f031406382370472000c010802300c20174003815d2702491c55f80391816007c38494bd052612441279439009205cc08b800d02f203b2003c0230042000c40d82390132008c225802101c208dc11881bf061a04b400193b9000e054409b818b02aa05cc09180b5023200240a78127034e1f32003c0210006001c02f815e8047008406280e1018e08dc1188239025a000c011815d248e4e3c605802702c6040ca5e405f815e02941558142808b13940aa402380c204b4001818b01b2008c09b8547008a033c1af829d00ea0eb409c404581324ee4024812702e61f3405a402380c2001c02480cf250e21f436f82f4804308c411c80030046008201cc0050063057c0d0402380460204090402381d6001a010c1f1118e08e40968003031e4b74010802302ba009c016c02d070605ea013c15f02e6045c199800c8047000c06c817d0a3e331c5a8804906f1008600183470a2e15140be401b82520014664831501a2486c91e878f0f121e2c61d873d0efa207c042400b80e2025c0c9803303d20322001c2670016000c32e92270072019402f801b004203d40cc82cd047e08ac0c88109004e083c0ca40218146018c20680ff2a06035416c803100460084946402380c6017c0118267047e38141458045015254aa022ce65021a11240334031a4c20086054809c8037018c02f82670016011401c80650036039c4e7809b000a0d84010401b84ce002c0019227007202b4018804500460dd400d403180c6017c0c38180803702b42fe882b00e2025c099805a8017002c022806500be006c01880a7026a0b32018c01b00160114133800302e2019401c823f08ba067470280bb023e02c40a0811502260444ad083dd079e09a200dc00b008a000c03295cf2abe1b4400d8e6911a1006e13380030016557c36986cf0da2573c0f7804500c6017c0328039047e05a4048801b185601fc1f7818d26a60a8c051835301b2047c687400b84ce00c4005404d809a002a06fc10f0015023e047800a8173037c005409d813a002a042c085001502a605c800a810f02a400540818102002a017c02f001500b601680868107020c00540118022002a0d0c02d0a310676162800a81830304005407780ee002a05fc0bf0015066e204800a816702cc00540d9805a03620ccc2c70015065e2ce800a83230a5c005418f920a002a0c5c02d0bc506260168c06830f3e9400541818a42002a0bfcaed001505f6613800a8037006c005417b805a29e20bcc02d11b90426084800a82ef351c005416d8ede002a067c0cf001505aeab8800a82d306bc0054107820e002a0b3c02d294d059612d800a82c30984005415d84ee002a0adc275001503ce079800a81eb03d400541598c02002a0abc609001505560168ff682a700b47fa40fb81f6002a0a7c02d1de105260168fe8828300b48184127805a3fc2091c02d1ff104660168fc8822f00b47e94115805a3bf2089c02d2049036e0168fb6819300b47dc40b5805a3fea058c02d2065028e13c800a812b09ec005408d805a3ffa038c02d200901ae016900a80cf00b48034033805a0be2018c003008a019401c804926a61dbc0678c2b0062027c732802d2016401408c8aae806300e403280450092033c615876f00c6114c702822b006203fc007804500660aec0558110806301940228049019e018c07f802d0072019402280490ede114c7028031022209ac1ee819305f2402c7dc9001079e067a018c03300721dbc2298e05006204541ea4031805a00c473281cf0325010600289dd080e372201bc02d206601c480c80371eb100e60058231046e000c022809500ca0234020827b0cba028c04a82ef05fa0b7c033802d01ca1ee41568a43007223444cc806b11f61bb40a983db190e12ac32640a3805a011413a800304f6197406c83750b0a044c05d8585008a0104001840d014601b4085818c811b000c01980b5011a489c5648b8b01920e4c0ca80b102710326001808d159202d40198065008616148d0872b0191023601680b5006609dc0328231046e0bf4001804506ea023455f845d26a6) (ReplayFast.packedGroup 5 0x254072807b05be00140078cc90dda1b0c9ab83e70c321a2439c878918a2486c2558d151619005e11c82310016005c00481190246241c3cc804b008d005e00b80030016001c73c4015818e038400a4017846e04dc07082390022000c000800b000e18f438186c30cfa041c00b9227000a3abc1658273157e02fc01b85c5023500560018001001e002c6648099049a319461c8919163d00460018001001e002c6648007002200641888265002a32240068155004214c4071401580060004007800b199208e404a815b002a0a840af40198022000c00380010016006405680790bbe007a010c14902a61a4c091401f800a003c2418c7b26a600c200cc0110006001c0058005047232240d040118006001c00080730c7a000c003800b0042275402b8011001a05545af90408023007c00380031d5e52fc010803f069e08cc05680790032275402b808b00021c0c005800f027249e4008802a8043007c03c815902ae02b4000867d000e000c7578703297e003c0058cc9027204c493c823504a6008441f80a100323aaa010c0ab285a23a458e82e70311007e000800700063abc38194bf001e08dc11c80e1027205fc0278159240e0f5425d80930249006e007801e8017000c005801b000e0cf42c2804503ee4d4ca6c8166803f01e42a280b28037001c000800b0027004c001832f027e0032009c043000652fc7578087017a4b8a005c001000e000c009801f001e01140b180570036275499181f7001602b40b28b751a62267200fc013047200b200dc70305d5004e00180070036120c9a981f70025006e0018007000201cc0128023046a008400180071d5e000433e800f00f202b40448159069a094c00d8019003e50b405583950279006e03c8653001e02240b69365003e006c0504025800e000c4ea8057003d008e0018007000201cc00380010e06000c75794bf004208fc011867d01a602b416880c2804718bc0b6878326ca30cc2c4812a804304e407080030002007c9038057003712ec01e40018036008c00180070042000401a40218036008c010401b800e006c011c00302750006002800126a6296408f40218006001c06e80448037000c2434017801a011c16e80da802705541c2800c800f004c003800302de02e2009c013000e03ec0788003029601740cb8311028e0334aed81390b4616a46ab81008027001c0a58012802b048c05a868d02a5004e00380950006036400980af03d9004e003809501b208e400181f10272020c02e8311002e0c4409c80fb01e6004c00a802f082900563f385130866042c50e40138fce145c289813901ee48dc0c294810dae54b2003c003000e)) (q (ReplayFast.packedGroup 3 0x319432184650b9100760048001000e000c0394009802e004400c8009005205cc0a4803b00f2055414d879f0e6205d43cb91a90a6202b4126800b0002001c0018eaf01b615449ac801d02e20e6c6a480cb159e049a00ec0030002003c0058cc9037e001c03d821f136a05dc57c94fb00fa1dcc4f2878910590066008800b0002001c0018019000639e200cc6c30239005e008800300160014000800f19921bb40df85b1061a001c11b823104720384063807b002e039404a815b0fa200640048029003a053c08c8123016a045c03782070d0a174c10c91e310a6345431f80508033025400285b1003203640978c6c8033) (q (ReplayFast.packedGroup 2 0x55f2003c003000a002419e800b000e00440ad800c8023000c0028009067a002c003801502ba003619794bf00860034036815e801300140008007002500160df8003001600142d88001001e33240038011002e002400e8019029200a400f80b500522b541889323016e014c29385410041007e002868f198e) (ReplayFast.packedGroup 1 0x30002003c0058cc9000a002419e800701ae006c42e80d918da01541718c3d1e82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32681 : (runProg 6 (evenMask 217) (s32681,get4 s32681 0) p32681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h42 h68 h84 h86 h88 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R Z7240 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2047 40),Z5615,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2995,(R Z6274 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u72 72),(R Z7429 u92 92),(R u65 Z233 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5000,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2291 u106 106),(R (R Z5729 u96 96) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3175,Z6567,Z3175,Z3175⟩⟩,⟨⟨(R Z508 u106 106),Z4510,(R (R Z7685 u92 92) u116 116),(R Z508 u106 106)⟩,⟨(R u86 Z1546 86),Z5128,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2510 49),(R Z5806 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,Z4732,Z690,Z690⟩,⟨Z1826,(R (R Z5518 u26 26) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2733 113),Z6066,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7119,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7263 u82 82),(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4883 u42 42) u72 72) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2133 u106 106),Z5648,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),Z6410,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4134 u26 26),Z7583,(R u86 Z290 86)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5017,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2342,(R (R Z5750 u96 96) u120 120),Z2342,Z2342⟩,⟨Z3210,Z6655,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),Z4574,Z7719,(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z5829 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z6981 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z717,(R Z4758 u72 72),Z717,Z717⟩,⟨Z1897,(R (R Z5541 u26 26) u96 96),Z1897,Z1897⟩,⟨(R u86 Z2788 86),(R Z6102 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3642,Z7151,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R Z7321 u83 83),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,(R Z4907 u26 26),Z1141,Z1141⟩,⟨Z2236,(R (R (R Z5673 u38 38) u42 42) u106 106),Z2236,Z2236⟩,⟨Z3080,(R Z6478 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z7637 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1464,(R (R Z5038 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2382,(R (R Z5769 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3229,(R Z6690 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4652 u42 42) u106 106),Z7754,(R u68 Z593 68)⟩,⟨(R Z1759 u106 106),(R Z5187 u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R Z7035 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4822 u26 26) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1957,(R (R (R Z5567 u26 26) u42 42) u106 106),Z1957,Z1957⟩,⟨(R u40 Z2865 40),(R Z6190 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3694,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z3931 u96 96),(R Z7353 u83 83),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1267,(R Z4973 u26 26),Z1267,Z1267⟩,⟨(R Z2263 u42 42),(R (R Z5708 u38 38) u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6530,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R Z7658 u92 92),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5104 u26 26) u96 96),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5788,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6895,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4680,Z7817,(R u79 Z647 79)⟩,⟨Z1799,(R Z5471 u87 87),Z1799,Z1799⟩,⟨Z2668,(R Z5887 u82 82),Z2668,Z2668⟩,⟨Z3524,(R Z7070 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4846 u72 72) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1984 40),Z5597,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2952 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3732,(R Z7223 u82 82),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7245 u82 82) u116 116),(R u1 Z8 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4868 u38 38) u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5622 u38 38) u120 120),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z3006,(R Z6287 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z244,(R Z4044 u72 72),Z7440,Z244⟩,⟨Z1343,(R Z5004 u96 96),Z1343,Z1343⟩,⟨Z2295,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2295,Z2295⟩,⟨Z3190,(R Z6591 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z512,(R (R (R Z4526 u42 42) u96 96) u106 106),Z7689,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5135 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z5811 u38 38) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z6922 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z695,(R (R Z4740 u72 72) u96 96),Z695,Z695⟩,⟨(R u40 Z1835 40),(R Z5522 u26 26),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2744 113),Z6078,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z7124,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R Z7278 u82 82),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2193,(R Z5653 u96 96),Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6431,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4150,Z7587,(R Z295 u72 72)⟩,⟨Z1400,(R Z5021 u38 38),Z1400,Z1400⟩,⟨Z2347,(R (R (R Z5754 u38 38) u42 42) u106 106),Z2347,Z2347⟩,⟨Z3215,(R Z6663 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4594 u38 38) u42 42) u106 106),Z7725,(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5836 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z6987,Z3397,Z3397⟩⟩,⟨⟨Z721,(R Z4764 u72 72),Z721,Z721⟩,⟨Z1905,(R Z5545 u26 26),Z1905,Z1905⟩,⟨(R u86 Z2798 86),Z6130,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3649,Z7165,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R (R Z7334 u83 83) u92 92),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),Z4911,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5684 u120 120),Z2241,Z2241⟩,⟨Z3089,(R Z6490 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4386 u26 26) u38 38),(R Z7641 u92 92),(R u1 Z414 1)⟩,⟨Z1471,Z5042,Z1471,Z1471⟩,⟨Z2389,(R (R Z5773 u42 42) u106 106),Z2389,Z2389⟩,⟨(R u63 Z3242 63),(R Z6702 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z604,(R (R Z4658 u42 42) u106 106),Z7762,Z604⟩,⟨(R Z1763 u106 106),(R (R Z5418 u26 26) u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,(R Z5854 u120 120),Z2594,Z2594⟩,⟨Z3467,(R Z7042 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R Z4828 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1967,(R (R (R Z5571 u26 26) u42 42) u106 106),Z1967,Z1967⟩,⟨(R Z2881 u24 24),(R Z6198 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,(R (R Z7190 u82 82) u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R Z3978 u72 72),(R Z7361 u83 83),Z194⟩,⟨Z1280,(R Z4977 u26 26),Z1280,Z1280⟩,⟨Z2273,(R Z5713 u96 96),Z2273,Z2273⟩,⟨(R u63 Z3128 63),Z6539,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4458 u120 120),(R Z7665 u92 92),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5108 u26 26) u42 42) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5793 u38 38) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z6900,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4698 u120 120),(R Z7843 u116 116),(R u79 Z658 79)⟩,⟨Z1810,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1810,Z1810⟩,⟨(R Z2672 u20 20),(R Z5943 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3543,Z7081,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4851 u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,(R (R (R Z5601 u42 42) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3746,(R (R Z7227 u82 82) u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7249 u82 82),(R u1 Z18 1)⟩,⟨Z936,(R (R Z4872 u38 38) u72 72),Z936,Z936⟩,⟨(R Z2107 u42 42),(R (R Z5634 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3014 u106 106),Z6310,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4082,(R Z7465 u116 116),(R Z268 u22 22)⟩,⟨Z1350,(R (R Z5009 u96 96) u120 120),Z1350,Z1350⟩,⟨Z2318,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2318,Z2318⟩,⟨Z3196,Z6607,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),(R Z4534 u96 96),Z7695,(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z5815 u38 38) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z6971 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z706,(R (R (R Z4744 u42 42) u72 72) u106 106),Z706,Z706⟩,⟨(R u68 Z1859 68),(R Z5531 u26 26),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2755,Z6086,Z2755,Z2755⟩,⟨Z3619,Z7128,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3849,(R (R Z7284 u82 82) u116 116),Z35⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4895 u72 72) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2215,(R Z5659 u96 96),Z2215,Z2215⟩,⟨(R u127 Z3056 127),(R Z6450 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4164 u42 42) u106 106),Z7611,(R u15 Z314 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5027 u38 38),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2358,(R Z5759 u38 38),Z2358,Z2358⟩,⟨Z3221,Z6674,Z3221,Z3221⟩⟩,⟨⟨Z577,(R (R Z4610 u38 38) u120 120),(R Z7731 u116 116),Z577⟩,⟨(R (R Z1733 u38 38) u42 42),Z5171,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2544 49),(R (R Z5841 u42 42) u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z6992,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4809 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,(R Z5550 u26 26),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6154,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7171 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3881,(R Z7343 u83 83),(R Z113 u4 4)⟩,⟨Z1248,(R Z4956 u87 87),Z1248,Z1248⟩,⟨Z2249,(R (R Z5692 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3096,Z6498,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4410 u26 26) u120 120),(R Z7646 u92 92),(R u1 Z426 1)⟩,⟨Z1491,Z5049,Z1491,Z1491⟩,⟨(R Z2396 u106 106),Z5779,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3249 127),Z6710,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R (R (R Z4663 u42 42) u106 106) u120 120),Z7768,Z618⟩,⟨Z1785,(R (R Z5432 u87 87) u96 96),Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z5858,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7047 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R Z4834 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1971 u104 104),(R (R Z5581 u26 26) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6210 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R (R Z7199 u82 82) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R Z7390 u83 83),(R u1 Z201 1)⟩,⟨Z1286,Z4983,Z1286,Z1286⟩,⟨Z2277,(R (R Z5717 u38 38) u96 96),Z2277,Z2277⟩,⟨(R u127 Z3152 127),Z6551,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R Z4470 u96 96),(R Z7676 u92 92),Z486⟩,⟨Z1532,(R (R Z5112 u26 26) u120 120),Z1532,Z1532⟩,⟨Z2492,(R (R (R Z5797 u38 38) u42 42) u106 106),Z2492,Z2492⟩,⟨(R u63 Z3268 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4710 u120 120),Z7848,Z671⟩,⟨Z1815,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2705 49),(R Z6038 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3561,(R Z7109 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2028 u104 104),(R Z5606 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R (R Z6246 u83 83) u92 92),Z2976,Z2976⟩,⟨Z3758,(R (R Z7232 u82 82) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R Z7255 u82 82),(R u65 Z22 65)⟩,⟨Z943,(R Z4879 u72 72),Z943,Z943⟩,⟨Z2122,Z5638,Z2122,Z2122⟩,⟨Z3018,(R Z6339 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4108,(R Z7573 u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1361,Z5013,Z1361,Z1361⟩,⟨Z2329,(R Z5745 u96 96),Z2329,Z2329⟩,⟨Z3200,(R Z6619 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),Z4560,Z7704,(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),(R Z5146 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z6976 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z712,(R Z4749 u72 72),Z712,Z712⟩,⟨(R Z1892 u38 38),(R (R Z5536 u26 26) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6094,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3635,Z7136,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R (R Z7290 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4899 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2223,(R (R Z5665 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z6470 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4178 u120 120),Z7632,(R u79 Z344 79)⟩,⟨Z1447,Z5034,Z1447,Z1447⟩,⟨(R Z2372 u38 38),(R Z5765 u120 120),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3225,Z6682,Z3225,Z3225⟩⟩,⟨⟨Z588,(R (R Z4624 u42 42) u106 106),Z7739,Z588⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5176 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2548 49),(R (R Z5846 u42 42) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z7013 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4816 u26 26) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,(R Z5561 u26 26),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R (R Z6170 u82 82) u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3689,(R (R Z7177 u82 82) u83 83),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7349 u83 83),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),(R (R Z4968 u26 26) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2259,(R Z5702 u120 120),Z2259,Z2259⟩,⟨(R (R Z3119 u92 92) u116 116),Z6514,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4426 u96 96),(R Z7650 u92 92),(R u65 Z441 65)⟩,⟨Z1496,Z5056,Z1496,Z1496⟩,⟨Z2401,Z5784,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6890,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4672 u42 42) u106 106),Z7790,(R u15 Z632 15)⟩,⟨Z1789,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z5867 u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7051 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4838 u72 72) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1975,Z5588,Z1975,Z1975⟩,⟨(R u113 Z2940 113),(R Z6218 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3726,(R Z7218 u82 82),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7412,(R u65 Z225 65)⟩,⟨Z1324,(R Z4988 u120 120),Z1324,Z1324⟩,⟨Z2287,(R (R (R Z5722 u38 38) u96 96) u120 120),Z2287,Z2287⟩,⟨(R u127 Z3163 127),(R Z6559 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z497,(R (R Z4488 u42 42) u106 106),(R Z7681 u92 92),Z497⟩,⟨Z1536,Z5117,Z1536,Z1536⟩,⟨Z2503,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2503,Z2503⟩,⟨(R u63 Z3272 63),(R Z6909 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z685,Z4718,Z685,Z685⟩,⟨Z1820,(R (R Z5512 u26 26) u38 38),Z1820,Z1820⟩,⟨(R u49 Z2719 49),(R Z6054 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3582,(R Z7114 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4860 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2037 40),(R (R Z5610 u42 42) u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6255 u83 83),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3763,(R (R Z7236 u82 82) u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7242 u82 82),(R u1 Z4 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4865 u72 72) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z2048 40),Z5616,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2998,(R Z6278 u83 83),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u72 72),(R (R Z7431 u92 92) u116 116),(R u65 Z237 65)⟩,⟨(R Z1339 u82 82),Z5001,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2292 u106 106),(R Z5730 u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3177,Z6571,Z3177,Z3177⟩⟩,⟨⟨(R Z509 u106 106),Z4511,(R (R Z7686 u92 92) u116 116),(R Z509 u106 106)⟩,⟨(R Z1549 u96 96),Z5130,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2511 49),(R Z5807 u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z6915 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z691,(R Z4733 u72 72),Z691,Z691⟩,⟨(R u40 Z1829 40),(R Z5519 u26 26),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2738 113),Z6067,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,Z7120,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7264 u82 82),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),(R Z5650 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3035 63),Z6411,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z291,Z4138,Z7584,Z291⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5018 u120 120),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2343,(R (R Z5751 u96 96) u120 120),Z2343,Z2343⟩,⟨Z3211,Z6658,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),Z4576,(R Z7720 u116 116),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5153,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5832 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z4760 u72 72),Z718,Z718⟩,⟨Z1899,(R (R Z5542 u26 26) u38 38),Z1899,Z1899⟩,⟨(R u86 Z2789 86),(R Z6106 u83 83),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3644,Z7162,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R Z7331 u83 83),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1142,Z4908,Z1142,Z1142⟩,⟨Z2237,(R (R Z5677 u38 38) u120 120),Z2237,Z2237⟩,⟨Z3085,(R (R Z6482 u92 92) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z406,(R Z4370 u26 26),(R Z7638 u92 92),Z406⟩,⟨Z1465,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1465,Z1465⟩,⟨Z2383,(R (R Z5770 u42 42) u106 106),Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R Z6691 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z595,(R (R Z4654 u42 42) u106 106),Z7759,Z595⟩,⟨(R Z1760 u106 106),Z5189,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,Z7036,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1958,(R (R (R Z5568 u26 26) u42 42) u106 106),Z1958,Z1958⟩,⟨Z2870,(R Z6193 u82 82),Z2870,Z2870⟩,⟨Z3696,(R (R Z7186 u82 82) u83 83),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z3939 u38 38),(R Z7357 u83 83),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1268,(R Z4974 u26 26),Z1268,Z1268⟩,⟨(R Z2266 u42 42),(R Z5709 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3124,Z6534,Z3124,Z3124⟩⟩,⟨⟨Z455,Z4450,(R Z7661 u92 92),Z455⟩,⟨Z1504,(R Z5105 u26 26),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5789 u38 38) u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6896,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4682 u120 120),(R Z7834 u116 116),(R u79 Z648 79)⟩,⟨Z1800,(R (R (R (R Z5474 u38 38) u42 42) u87 87) u106 106),Z1800,Z1800⟩,⟨(R Z2669 u20 20),(R Z5891 u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,Z7071,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R Z4848 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R Z5598 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6225 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,(R (R Z7224 u82 82) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R Z7246 u82 82),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R (R Z4869 u38 38) u42 42) u72 72) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2083,(R Z5623 u38 38),Z2083,Z2083⟩,⟨Z3009,(R Z6290 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z247,(R Z4046 u72 72),Z7445,Z247⟩,⟨Z1344,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2300,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2300,Z2300⟩,⟨Z3192,Z6595,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4527 u42 42) u96 96) u106 106),Z7692,(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5136,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2519 49),(R Z5812 u38 38),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3320,Z6936,Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4741 u72 72),Z702,Z702⟩,⟨Z1846,(R (R (R Z5525 u26 26) u42 42) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2745 113),Z6079,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7125 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3845,(R (R Z7280 u82 82) u116 116),(R u65 Z31 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2198,(R Z5655 u96 96),Z2198,Z2198⟩,⟨(R u127 Z3049 127),Z6434,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R Z4154 u38 38),Z7592,Z300⟩,⟨Z1401,(R (R (R Z5022 u38 38) u42 42) u106 106),Z1401,Z1401⟩,⟨Z2348,(R Z5756 u38 38),Z2348,Z2348⟩,⟨Z3217,Z6667,Z3217,Z3217⟩⟩,⟨⟨Z562,(R (R (R Z4596 u38 38) u42 42) u106 106),Z7726,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z5838 u42 42) u106 106),Z2541,Z2541⟩,⟨Z3412,(R Z6989 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z722,(R (R Z4765 u72 72) u120 120),Z722,Z722⟩,⟨Z1906,(R Z5546 u26 26),Z1906,Z1906⟩,⟨(R u86 Z2799 86),Z6131,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3651,Z7166,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R (R Z7338 u83 83) u92 92),Z88⟩,⟨(R Z1154 u24 24),Z4919,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,Z5686,Z2242,Z2242⟩,⟨Z3091,(R Z6491 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),(R Z4398 u26 26),(R Z7642 u92 92),(R u1 Z415 1)⟩,⟨Z1478,Z5043,Z1478,Z1478⟩,⟨Z2390,Z5774,Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R Z6703 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4660 u42 42) u106 106),(R Z7763 u116 116),(R u68 Z606 68)⟩,⟨Z1765,(R (R Z5421 u26 26) u87 87),Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z5855,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R Z7043 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4829 u38 38) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1968,(R Z5572 u26 26),Z1968,Z1968⟩,⟨Z2912,(R Z6199 u82 82),Z2912,Z2912⟩,⟨Z3704,(R Z7191 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3994 u26 26) u72 72),(R Z7365 u83 83),(R u1 Z195 1)⟩,⟨Z1282,Z4979,Z1282,Z1282⟩,⟨Z2274,(R (R Z5714 u96 96) u120 120),Z2274,Z2274⟩,⟨(R u63 Z3137 63),Z6546,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4460 u120 120),(R Z7666 u92 92),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5109 u26 26),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2454,(R Z5794 u38 38),Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4702,Z7845,(R u79 Z659 79)⟩,⟨Z1812,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z6030,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3553,Z7106,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2024 u104 104),(R Z5603 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,(R Z6231 u82 82),Z2961,Z2961⟩,⟨Z3747,(R (R Z7228 u82 82) u92 92),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7252 u82 82),(R u65 Z19 65)⟩,⟨Z937,(R (R (R Z4873 u38 38) u72 72) u120 120),Z937,Z937⟩,⟨(R Z2108 u42 42),(R (R (R Z5635 u42 42) u106 106) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3015 u106 106),Z6314,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4084,Z7479,(R (R Z270 u22 22) u38 38)⟩,⟨Z1355,(R Z5010 u96 96),Z1355,Z1355⟩,⟨Z2319,(R Z5738 u96 96),Z2319,Z2319⟩,⟨Z3197,Z6610,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z529 15),(R Z4538 u96 96),Z7700,(R u15 Z529 15)⟩,⟨Z1619,(R Z5142 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2525 113),(R (R Z5817 u42 42) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6972 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z708,(R Z4745 u72 72),Z708,Z708⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5532 u26 26) u96 96),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2774 u38 38),Z6087,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,Z7129,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7285 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4896 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2217,(R (R Z5660 u96 96) u120 120),Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R Z6451 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4166,Z7626,(R u15 Z317 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5029 u42 42) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2364,(R Z5760 u38 38),Z2364,Z2364⟩,⟨Z3222,Z6675,Z3222,Z3222⟩⟩,⟨⟨Z581,(R Z4616 u38 38),Z7732,Z581⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5173 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2545 49),(R (R Z5843 u42 42) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,Z6993,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4813 u26 26) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,(R (R (R (R Z5552 u26 26) u38 38) u42 42) u106 106),Z1918,Z1918⟩,⟨(R u63 Z2823 63),(R Z6158 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3666,Z7172,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R Z7344 u83 83),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1256 u26 26),(R (R Z4957 u38 38) u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2250,Z5693,Z2250,Z2250⟩,⟨Z3100,Z6499,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R Z4418 u26 26),(R Z7647 u92 92),(R u65 Z434 65)⟩,⟨Z1492,(R Z5051 u120 120),Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R Z5780 u120 120),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),Z6711,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4664 u42 42) u106 106) u120 120),Z7771,(R u15 Z621 15)⟩,⟨Z1786,(R (R Z5434 u38 38) u87 87),Z1786,Z1786⟩,⟨(R u49 Z2609 49),(R Z5863 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7048 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4835 u72 72) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1972 u104 104),(R Z5583 u26 26),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6211 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R (R Z7215 u82 82) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4006 u72 72) u96 96),(R Z7391 u83 83),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z4984 u42 42) u106 106),Z1287,Z1287⟩,⟨Z2278,(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),Z2278,Z2278⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z488,(R Z4478 u38 38),(R Z7678 u92 92),Z488⟩,⟨Z1533,(R Z5114 u26 26),Z1533,Z1533⟩,⟨Z2493,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2493,Z2493⟩,⟨(R u63 Z3269 63),(R Z6906 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4712 u120 120),(R Z7850 u116 116),Z676⟩,⟨Z1817,(R Z5509 u26 26),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6042,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7110 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z4857 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2029,(R Z5607 u96 96),Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z6250 u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3759,(R (R Z7233 u82 82) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7256 u82 82),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4880 u72 72) u120 120),Z1023,Z1023⟩,⟨Z2125,Z5643,Z2125,Z2125⟩,⟨(R u63 Z3019 63),(R Z6403 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4112 u120 120),(R Z7576 u92 92),(R u86 Z281 86)⟩,⟨Z1364,(R (R Z5014 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2330,(R (R Z5747 u96 96) u120 120),Z2330,Z2330⟩,⟨Z3201,Z6626,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4561 u42 42) u106 106),Z7708,(R u79 Z543 79)⟩,⟨(R Z1631 u24 24),(R Z5147 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z5821 u42 42) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z6977 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z714,(R (R Z4754 u26 26) u72 72),Z714,Z714⟩,⟨(R Z1893 u38 38),(R (R Z5538 u26 26) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6095,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3637,(R Z7142 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R (R Z7291 u82 82) u116 116),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2224,Z5668,Z2224,Z2224⟩,⟨Z3068,(R Z6474 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4184,(R Z7633 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1452,Z5035,Z1452,Z1452⟩,⟨Z2376,Z5766,Z2376,Z2376⟩,⟨Z3226,Z6683,Z3226,Z3226⟩⟩,⟨⟨(R Z589 u4 4),Z4628,Z7740,(R Z589 u4 4)⟩,⟨Z1750,(R (R Z5177 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2549 49),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7027,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4817 u26 26) u38 38) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R Z5562 u26 26),Z1923,Z1923⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6174 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3690,(R (R Z7178 u82 82) u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3895 u72 72),(R (R Z7350 u83 83) u116 116),(R u65 Z129 65)⟩,⟨Z1262,(R Z4969 u26 26),Z1262,Z1262⟩,⟨Z2260,Z5704,Z2260,Z2260⟩,⟨(R Z3120 u92 92),(R Z6522 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R Z7651 u92 92),(R u65 Z446 65)⟩,⟨Z1497,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5785,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6891,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4674,(R Z7795 u116 116),(R u15 Z634 15)⟩,⟨Z1796,(R (R Z5462 u87 87) u96 96),Z1796,Z1796⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5869 u120 120),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3517,(R Z7052 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z4841 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1976 u104 104),(R (R Z5591 u42 42) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6219 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3727,(R Z7219 u82 82),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4023 u42 42) u72 72) u106 106),Z7422,(R u65 Z226 65)⟩,⟨Z1333,Z4990,Z1333,Z1333⟩,⟨Z2288,(R (R Z5723 u38 38) u96 96),Z2288,Z2288⟩,⟨(R u127 Z3164 127),Z6562,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z499,Z4494,(R (R Z7682 u92 92) u116 116),Z499⟩,⟨(R u86 Z1543 86),(R (R Z5120 u42 42) u106 106),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2504 u104 104),(R Z5802 u38 38),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6911 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,(R Z4722 u120 120),Z686,Z686⟩,⟨Z1821,(R (R (R Z5514 u26 26) u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2727 113),Z6058,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3585,(R (R Z7115 u92 92) u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2038 40),Z5611,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6258 u83 83),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3765,(R (R Z7237 u82 82) u92 92),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z7243 u82 82),(R u1 Z5 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4866 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z2049 40),(R (R (R Z5618 u38 38) u42 42) u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3002,(R (R Z6282 u83 83) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4038 u72 72) u120 120),(R Z7432 u92 92),(R u65 Z238 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5002 u96 96),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2293,(R Z5731 u96 96),Z2293,Z2293⟩,⟨Z3182,Z6583,Z3182,Z3182⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4518 u38 38) u96 96),(R Z7687 u92 92),(R Z510 u106 106)⟩,⟨Z1553,(R (R Z5131 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R (R Z5808 u38 38) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6916 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z692,(R (R Z4737 u26 26) u72 72),Z692,Z692⟩,⟨(R u40 Z1830 40),(R Z5520 u26 26),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2739 113),Z6070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7122,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R Z7267 u82 82),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z5651 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z6414,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z292 86),Z4142,(R Z7585 u116 116),(R u86 Z292 86)⟩,⟨(R Z1390 u92 92),Z5019,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,(R Z5752 u96 96),Z2344,Z2344⟩,⟨Z3212,Z6659,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),(R Z4580 u120 120),Z7723,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5154 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨Z719,(R (R (R Z4761 u42 42) u72 72) u106 106),Z719,Z719⟩,⟨Z1900,(R Z5543 u26 26),Z1900,Z1900⟩,⟨Z2796,(R Z6122 u92 92),Z2796,Z2796⟩,⟨Z3645,Z7163,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R (R Z7332 u83 83) u92 92),(R u65 Z66 65)⟩,⟨Z1145,Z4909,Z1145,Z1145⟩,⟨Z2238,Z5682,Z2238,Z2238⟩,⟨Z3086,(R (R Z6483 u92 92) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R Z4374 u26 26),(R Z7639 u92 92),(R u1 Z408 1)⟩,⟨Z1467,(R (R Z5040 u42 42) u106 106),Z1467,Z1467⟩,⟨Z2384,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6694,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z4656 u42 42) u106 106),(R Z7760 u116 116),(R u68 Z600 68)⟩,⟨Z1761,(R Z5191 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R (R Z5852 u42 42) u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R Z7040 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4825 u26 26) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1959,(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),Z1959,Z1959⟩,⟨(R u40 Z2871 40),(R Z6194 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3697,(R (R Z7187 u82 82) u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z3974 u72 72),(R (R Z7359 u83 83) u116 116),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1273,(R Z4975 u26 26),Z1273,Z1273⟩,⟨Z2267,(R (R (R Z5710 u42 42) u96 96) u106 106),Z2267,Z2267⟩,⟨(R u63 Z3125 63),Z6535,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,Z4454,(R Z7662 u92 92),Z459⟩,⟨Z1510,(R (R Z5106 u26 26) u38 38),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5790 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6897,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4690,(R Z7841 u116 116),(R u79 Z656 79)⟩,⟨Z1808,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1808,Z1808⟩,⟨(R Z2670 u20 20),Z5915,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3540,Z7072,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4849 u72 72) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,(R (R Z5599 u38 38) u96 96),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6226 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3739,(R Z7225 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R Z7247 u82 82),(R u1 Z12 1)⟩,⟨Z934,(R (R Z4870 u38 38) u72 72),Z934,Z934⟩,⟨(R Z2104 u42 42),(R Z5629 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3012 u106 106),(R Z6291 u83 83),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,Z4070,Z7448,Z249⟩,⟨Z1345,(R Z5007 u96 96),Z1345,Z1345⟩,⟨Z2301,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z2301,Z2301⟩,⟨Z3194,Z6598,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7693,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5138 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2521 49),(R Z5813 u38 38),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3321,(R Z6943 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z703,(R (R Z4742 u38 38) u72 72),Z703,Z703⟩,⟨(R u68 Z1848 68),(R Z5528 u26 26),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2750,Z6082,Z2750,Z2750⟩,⟨Z3616,Z7126,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7281 u82 82),(R u65 Z32 65)⟩,⟨Z1069,(R Z4890 u72 72),Z1069,Z1069⟩,⟨Z2211,(R (R (R Z5656 u42 42) u96 96) u106 106),Z2211,Z2211⟩,⟨(R u127 Z3050 127),(R Z6438 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,Z7596,(R u15 Z308 15)⟩,⟨Z1404,(R Z5025 u38 38),Z1404,Z1404⟩,⟨Z2351,(R Z5757 u38 38),Z2351,Z2351⟩,⟨Z3218,Z6670,Z3218,Z3218⟩⟩,⟨⟨Z565,(R Z4602 u38 38),(R Z7727 u116 116),Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5159 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z5839 u42 42) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,Z6990,Z3417,Z3417⟩⟩,⟨⟨Z723,(R Z4767 u72 72),Z723,Z723⟩,⟨Z1907,(R Z5547 u26 26),Z1907,Z1907⟩,⟨(R Z2800 u120 120),Z6139,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3661,Z7169,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u1 Z102 1)⟩,⟨Z1235,Z4920,Z1235,Z1235⟩,⟨Z2247,(R (R Z5689 u42 42) u106 106),Z2247,Z2247⟩,⟨Z3093,Z6494,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z420 1),(R Z4402 u26 26),(R Z7643 u92 92),(R u1 Z420 1)⟩,⟨Z1479,Z5045,Z1479,Z1479⟩,⟨Z2394,Z5775,Z2394,Z2394⟩,⟨(R u63 Z3247 63),(R Z6706 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u68 Z609 68),(R (R (R Z4661 u42 42) u106 106) u120 120),(R Z7766 u116 116),(R u68 Z609 68)⟩,⟨Z1773,(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),Z1773,Z1773⟩,⟨(R u49 Z2596 49),Z5856,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,(R Z7044 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R Z4830 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1969,(R Z5573 u26 26),Z1969,Z1969⟩,⟨(R u49 Z2914 49),(R Z6202 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3706,(R Z7192 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3998 u72 72),(R Z7366 u83 83),(R u1 Z199 1)⟩,⟨Z1283,Z4981,Z1283,Z1283⟩,⟨Z2275,(R Z5715 u96 96),Z2275,Z2275⟩,⟨(R u63 Z3140 63),Z6547,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4462,(R Z7673 u92 92),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5110 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u40 Z2465 40),(R Z5795 u38 38),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3266 63),(R Z6902 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R Z7846 u116 116),(R u79 Z660 79)⟩,⟨Z1813,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1813,Z1813⟩,⟨Z2700,(R Z6034 u82 82),Z2700,Z2700⟩,⟨Z3557,(R Z7107 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4854 u72 72) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2025 u104 104),(R Z5604 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R Z6234 u83 83),Z2965,Z2965⟩,⟨Z3749,(R (R Z7229 u82 82) u92 92),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7253 u82 82),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z4874 u38 38) u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R (R Z5636 u42 42) u106 106),Z2109,Z2109⟩,⟨(R Z3016 u106 106),Z6330,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4092,Z7488,(R (R Z271 u22 22) u38 38)⟩,⟨Z1356,(R Z5011 u96 96),Z1356,Z1356⟩,⟨Z2321,(R Z5742 u96 96),Z2321,Z2321⟩,⟨Z3198,Z6611,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4542 u96 96) u120 120),(R Z7702 u116 116),(R u15 Z530 15)⟩,⟨(R Z1627 u24 24),(R Z5144 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z5818 u42 42) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6973 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z709,(R Z4747 u72 72),Z709,Z709⟩,⟨Z1871,(R (R (R Z5533 u26 26) u38 38) u96 96),Z1871,Z1871⟩,⟨(R Z2775 u22 22),(R Z6090 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,Z7132,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7286 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4897 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2218,(R Z5661 u96 96),Z2218,Z2218⟩,⟨(R u127 Z3061 127),(R Z6454 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4170,Z7629,(R u15 Z320 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5031,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5761 u42 42) u106 106),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3223,(R Z6678 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R Z586 u4 4),(R Z4618 u38 38),Z7736,(R Z586 u4 4)⟩,⟨(R Z1735 u38 38),(R (R Z5174 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z6998 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4814 u26 26) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1919,(R (R (R Z5556 u26 26) u38 38) u120 120),Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R Z6159 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R (R Z7175 u82 82) u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R Z7345 u83 83),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1257 u26 26),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2251,(R Z5699 u120 120),Z2251,Z2251⟩,⟨Z3109,Z6510,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),(R Z4419 u26 26),(R Z7648 u92 92),(R u65 Z437 65)⟩,⟨Z1494,Z5052,Z1494,Z1494⟩,⟨(R Z2399 u106 106),Z5781,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3252 127),(R Z6884 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4668 u42 42) u106 106),Z7787,(R u15 Z622 15)⟩,⟨Z1787,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z5864,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7049 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),(R Z4836 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1973 u104 104),(R (R Z5585 u26 26) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6214 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3724,(R Z7216 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z218,(R Z4012 u72 72),(R (R Z7396 u83 83) u116 116),Z218⟩,⟨Z1320,Z4986,Z1320,Z1320⟩,⟨Z2285,(R (R Z5719 u38 38) u96 96),Z2285,Z2285⟩,⟨(R u127 Z3154 127),(R Z6557 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,Z4482,(R (R Z7679 u92 92) u116 116),Z491⟩,⟨(R u86 Z1534 86),Z5115,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2501 u104 104),(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6907 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,Z4714,Z7851,Z677⟩,⟨Z1818,(R (R Z5510 u26 26) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z6043,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7112 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z4858 u72 72) u96 96),Z811,Z811⟩,⟨(R u40 Z2035 40),(R Z5608 u38 38),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2987 u26 26),(R Z6251 u83 83),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3760,(R (R Z7234 u82 82) u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7260 u82 82),(R u65 Z24 65)⟩,⟨Z1037,(R Z4881 u72 72),Z1037,Z1037⟩,⟨Z2128,Z5645,Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z6406,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z282,Z4116,(R Z7577 u92 92),Z282⟩,⟨Z1366,Z5015,Z1366,Z1366⟩,⟨Z2338,(R Z5748 u96 96),Z2338,Z2338⟩,⟨Z3208,Z6627,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4564 u42 42) u106 106),(R Z7709 u116 116),(R u79 Z544 79)⟩,⟨Z1659,Z5149,Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R (R Z5822 u42 42) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3342,(R (R Z6979 u92 92) u116 116),Z3342,Z3342⟩⟩,⟨⟨Z715,(R Z4756 u72 72),Z715,Z715⟩,⟨(R Z1894 u38 38),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6098,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3639,Z7144,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7292 u82 82),(R u1 Z45 1)⟩,⟨(R u86 Z1122 86),(R (R Z4901 u72 72) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2229,Z5670,Z2229,Z2229⟩,⟨Z3071,(R Z6475 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u40 Z357 40),Z4186,(R Z7634 u92 92),(R u40 Z357 40)⟩,⟨Z1454,(R (R Z5036 u42 42) u106 106),Z1454,Z1454⟩,⟨Z2377,Z5767,Z2377,Z2377⟩,⟨Z3227,Z6686,Z3227,Z3227⟩⟩,⟨⟨(R Z590 u4 4),Z4636,Z7743,(R Z590 u4 4)⟩,⟨Z1751,Z5178,Z1751,Z1751⟩,⟨(R u49 Z2550 49),(R (R Z5848 u42 42) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7028 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4818 u26 26) u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1955,(R (R Z5563 u26 26) u120 120),Z1955,Z1955⟩,⟨Z2860,(R Z6182 u82 82),Z2860,Z2860⟩,⟨Z3691,(R (R Z7179 u82 82) u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3899,(R Z7351 u83 83),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1264,(R (R Z4970 u26 26) u38 38),Z1264,Z1264⟩,⟨Z2261,(R Z5706 u120 120),Z2261,Z2261⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6523 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4434 u38 38),(R Z7655 u92 92),(R u65 Z447 65)⟩,⟨Z1499,(R Z5102 u26 26),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5786 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6892,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4676,Z7796,(R u79 Z645 79)⟩,⟨Z1797,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1797,Z1797⟩,⟨Z2652,(R Z5870 u120 120),Z2652,Z2652⟩,⟨Z3521,(R (R Z7056 u83 83) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z5593,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z6221 u82 82) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3729,(R Z7221 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7423 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4991 u96 96),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2289 u106 106),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3165 127),Z6563,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,Z4498,(R Z7683 u92 92),Z502⟩,⟨(R u86 Z1544 86),(R Z5124 u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2505 u104 104),(R Z5803 u38 38),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6912 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R Z4724 u120 120),Z688,Z688⟩,⟨(R u40 Z1823 40),(R Z5515 u26 26),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2731 113),Z6062,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R Z7116 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2039 40),Z5613,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6262 u83 83),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3767,(R Z7238 u82 82),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7244 u82 82),(R u1 Z7 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4867 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2050 40),(R Z5621 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3004,(R Z6286 u83 83),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4040 u72 72) u120 120),Z7434,(R u65 Z239 65)⟩,⟨Z1341,(R (R Z5003 u38 38) u96 96),Z1341,Z1341⟩,⟨(R Z2294 u106 106),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3188,Z6587,Z3188,Z3188⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4520 u38 38) u96 96),Z7688,(R Z511 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5134,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z5810 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z6921 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z4738 u72 72),Z694,Z694⟩,⟨Z1832,(R (R Z5521 u26 26) u96 96),Z1832,Z1832⟩,⟨(R u113 Z2743 113),Z6071,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7123,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R (R Z7269 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,Z5652,Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6430,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4146 u96 96),Z7586,(R u86 Z293 86)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5020,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2345,(R Z5753 u38 38),Z2345,Z2345⟩,⟨Z3214,(R Z6662 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),Z4586,(R Z7724 u116 116),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R Z5835 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩,⟨⟨Z720,(R Z4763 u72 72),Z720,Z720⟩,⟨Z1901,(R (R (R Z5544 u26 26) u42 42) u106 106),Z1901,Z1901⟩,⟨(R u86 Z2797 86),Z6126,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3647,(R Z7164 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R (R Z7333 u83 83) u92 92),(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),(R Z4910 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,Z5683,Z2240,Z2240⟩,⟨Z3087,(R Z6487 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4378 u26 26) u96 96),(R (R Z7640 u92 92) u116 116),(R u1 Z411 1)⟩,⟨Z1470,(R (R Z5041 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2388,(R (R Z5772 u42 42) u106 106),Z2388,Z2388⟩,⟨(R u63 Z3239 63),Z6698,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4657 u42 42) u106 106),Z7761,(R u68 Z602 68)⟩,⟨(R Z1762 u106 106),Z5192,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5853,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3465,(R (R Z7041 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4827 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1960,(R (R (R Z5570 u26 26) u42 42) u106 106),Z1960,Z1960⟩,⟨(R u40 Z2876 40),(R Z6195 u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3701,(R Z7189 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z3976 u72 72),(R Z7360 u83 83),(R (R u68 Z189 68) u72 72)⟩,⟨Z1274,(R (R Z4976 u26 26) u120 120),Z1274,Z1274⟩,⟨(R Z2268 u42 42),(R Z5712 u96 96),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u63 Z3127 63),Z6538,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4456,(R (R Z7664 u92 92) u116 116),(R Z480 u26 26)⟩,⟨Z1516,(R Z5107 u26 26),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5792 u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6898 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4694,Z7842,(R u79 Z657 79)⟩,⟨Z1809,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1809,Z1809⟩,⟨(R Z2671 u20 20),Z5939,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3542,(R Z7079 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2019,(R Z5600 u96 96),Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z6227 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3745,(R Z7226 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R Z7248 u82 82),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4871 u38 38) u72 72),Z935,Z935⟩,⟨(R Z2105 u42 42),Z5630,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3013,Z6306,Z3013,Z3013⟩⟩,⟨⟨Z258,Z4074,(R Z7450 u116 116),Z258⟩,⟨Z1349,(R Z5008 u96 96),Z1349,Z1349⟩,⟨Z2317,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2317,Z2317⟩,⟨Z3195,Z6599,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4530 u96 96),(R Z7694 u116 116),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5140 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z5814 u38 38) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3322,Z6970,Z3322,Z3322⟩⟩,⟨⟨Z704,(R Z4743 u72 72),Z704,Z704⟩,⟨(R u68 Z1853 68),(R (R Z5529 u26 26) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6083,Z2753,Z2753⟩,⟨Z3618,Z7127,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R Z7283 u82 82),(R u65 Z34 65)⟩,⟨(R Z1075 u87 87),(R Z4894 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2214,(R Z5658 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6446,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4162 u42 42) u106 106),Z7604,(R u15 Z309 15)⟩,⟨Z1413,(R (R Z5026 u38 38) u120 120),Z1413,Z1413⟩,⟨Z2352,(R (R Z5758 u38 38) u120 120),Z2352,Z2352⟩,⟨Z3220,Z6671,Z3220,Z3220⟩⟩,⟨⟨Z568,(R Z4606 u38 38),(R Z7730 u116 116),Z568⟩,⟨Z1712,(R Z5169 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z6991,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R (R Z5548 u26 26) u120 120),Z1911,Z1911⟩,⟨Z2806,Z6150,Z2806,Z2806⟩,⟨Z3663,(R Z7170 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7341 u83 83) u92 92),(R u1 Z104 1)⟩,⟨Z1247,(R (R Z4955 u87 87) u96 96),Z1247,Z1247⟩,⟨Z2248,(R (R (R Z5690 u42 42) u106 106) u120 120),Z2248,Z2248⟩,⟨Z3094,Z6495,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z424 1),(R Z4406 u26 26),(R Z7644 u92 92),(R u1 Z424 1)⟩,⟨Z1490,Z5047,Z1490,Z1490⟩,⟨(R Z2395 u106 106),Z5777,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6707 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4662 u42 42) u106 106) u120 120),(R Z7767 u116 116),(R Z614 u92 92)⟩,⟨Z1774,(R (R Z5430 u26 26) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2597 49),(R Z5857 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7045 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1970,(R Z5580 u26 26),Z1970,Z1970⟩,⟨(R u49 Z2917 49),(R Z6203 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3716,(R Z7197 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4000 u72 72),(R (R Z7389 u83 83) u116 116),(R u1 Z200 1)⟩,⟨Z1285,(R Z4982 u38 38),Z1285,Z1285⟩,⟨Z2276,(R Z5716 u96 96),Z2276,Z2276⟩,⟨(R u127 Z3151 127),Z6550,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4466,(R (R Z7675 u92 92) u116 116),(R (R Z485 u26 26) u42 42)⟩,⟨(R u86 Z1531 86),(R Z5111 u26 26),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2477,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R Z6904 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4706,(R Z7847 u116 116),Z669⟩,⟨Z1814,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2701 49),(R Z6035 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3559,(R Z7108 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4855 u72 72) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2027 u104 104),(R (R Z5605 u96 96) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2966,(R Z6242 u83 83),Z2966,Z2966⟩,⟨Z3756,(R (R Z7230 u82 82) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R (R Z7254 u82 82) u116 116),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,(R (R Z5637 u42 42) u106 106),Z2121,Z2121⟩,⟨(R Z3017 u106 106),(R Z6338 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4096 u42 42) u106 106),(R Z7567 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨Z1357,(R Z5012 u38 38),Z1357,Z1357⟩,⟨Z2326,(R Z5743 u96 96),Z2326,Z2326⟩,⟨Z3199,(R Z6618 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4550 u96 96),Z7703,(R u15 Z531 15)⟩,⟨Z1629,(R (R Z5145 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R (R Z5819 u42 42) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6974 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z710,(R (R Z4748 u72 72) u120 120),Z710,Z710⟩,⟨Z1891,(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),Z1891,Z1891⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6091 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3633,(R Z7134 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7287 u82 82) u116 116),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4898 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2219,(R Z5662 u96 96),Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z6455 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4174,(R Z7631 u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5033 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5764,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3224,(R Z6679 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R Z587 u4 4),(R (R Z4622 u42 42) u106 106),(R Z7738 u116 116),(R Z587 u4 4)⟩,⟨(R Z1736 u42 42),(R (R (R Z5175 u42 42) u106 106) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R (R Z5845 u42 42) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,Z7000,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,(R (R (R Z5559 u26 26) u42 42) u106 106),Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6167,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R Z7348 u83 83),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1259 u26 26),(R Z4966 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,Z5700,Z2252,Z2252⟩,⟨(R Z3118 u116 116),Z6511,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R (R Z7649 u92 92) u116 116),(R u65 Z440 65)⟩,⟨Z1495,(R Z5054 u120 120),Z1495,Z1495⟩,⟨(R Z2400 u106 106),(R Z5783 u120 120),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3253 127),(R Z6889 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4670 u42 42) u106 106),(R Z7788 u116 116),(R u15 Z630 15)⟩,⟨Z1788,(R (R Z5454 u87 87) u96 96),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z5866 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7050 u82 82) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z4837 u72 72),Z758,Z758⟩,⟨(R Z1974 u104 104),(R Z5587 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6215 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3725,(R Z7217 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4014 u38 38) u72 72),(R Z7397 u83 83),(R u65 Z221 65)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨Z2286,(R (R Z5721 u38 38) u96 96),Z2286,Z2286⟩,⟨(R u127 Z3162 127),(R Z6558 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R (R Z4486 u42 42) u106 106),(R Z7680 u92 92),Z496⟩,⟨(R u86 Z1535 86),(R Z5116 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2502 u104 104),(R (R (R Z5800 u38 38) u42 42) u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3271 63),(R Z6908 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4716,(R Z7852 u116 116),Z682⟩,⟨(R u40 Z1819 40),(R Z5511 u26 26),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2718 49),Z6050,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,(R Z7113 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4859 u38 38) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2036 40),Z5609,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6254 u83 83),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3762,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7262 u82 82) u116 116),(R u65 Z25 65)⟩,⟨Z1038,(R Z4882 u72 72),Z1038,Z1038⟩,⟨(R Z2130 u106 106),(R Z5647 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),Z6407,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4118,Z7582,(R u86 Z283 86)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨Z2339,(R Z5749 u96 96),Z2339,Z2339⟩,⟨Z3209,Z6654,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),Z4570,Z7711,(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5150 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3366,(R Z6980 u92 92),Z3366,Z3366⟩⟩,⟨⟨Z716,(R (R Z4757 u72 72) u96 96),Z716,Z716⟩,⟨(R Z1896 u38 38),(R (R Z5540 u26 26) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2787,Z6099,Z2787,Z2787⟩,⟨Z3641,(R Z7149 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R Z7296 u83 83),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4902 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2230,Z5671,Z2230,Z2230⟩,⟨Z3074,(R Z6476 u92 92),Z3074,Z3074⟩⟩,⟨⟨(R u40 Z368 40),(R (R (R Z4342 u42 42) u87 87) u106 106),(R Z7635 u92 92),(R u40 Z368 40)⟩,⟨Z1455,(R (R Z5037 u42 42) u106 106),Z1455,Z1455⟩,⟨Z2378,(R (R Z5768 u42 42) u106 106),Z2378,Z2378⟩,⟨Z3228,Z6687,Z3228,Z3228⟩⟩,⟨⟨(R Z591 u4 4),(R Z4640 u120 120),(R Z7745 u116 116),(R Z591 u4 4)⟩,⟨Z1757,(R Z5184 u120 120),Z1757,Z1757⟩,⟨(R u49 Z2551 49),(R (R Z5849 u42 42) u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7030,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1956,(R (R (R Z5566 u26 26) u42 42) u106 106),Z1956,Z1956⟩,⟨(R u40 Z2862 40),(R (R Z6186 u82 82) u92 92),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3692,(R (R Z7183 u82 82) u83 83),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3903,(R Z7352 u83 83),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1265,(R (R (R Z4972 u26 26) u42 42) u106 106),Z1265,Z1265⟩,⟨Z2262,Z5707,Z2262,Z2262⟩,⟨(R (R Z3122 u92 92) u116 116),Z6526,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4444 u42 42) u106 106),(R (R Z7657 u92 92) u116 116),(R u65 Z449 65)⟩,⟨Z1500,(R Z5103 u26 26),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5787 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4678,(R Z7809 u116 116),(R u79 Z646 79)⟩,⟨Z1798,(R Z5469 u87 87),Z1798,Z1798⟩,⟨Z2664,Z5879,Z2664,Z2664⟩,⟨Z3522,(R Z7057 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z762 15),(R Z4845 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1978 40),Z5596,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3730,(R Z7222 u82 82),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4030 u72 72),(R Z7424 u92 92),(R u65 Z232 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4992,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2290 u106 106),(R Z5728 u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3166 127),Z6566,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4502 u120 120),(R Z7684 u92 92),(R Z507 u106 106)⟩,⟨Z1545,Z5125,Z1545,Z1545⟩,⟨(R u49 Z2509 49),(R (R Z5804 u38 38) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6913 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R Z4726 u120 120),Z689,Z689⟩,⟨(R u40 Z1824 40),(R Z5517 u26 26),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2732 113),Z6063,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,Z7118,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2040 40),(R Z5614 u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2992,(R Z6270 u83 83),Z2992,Z2992⟩,⟨Z3769,(R Z7239 u82 82),Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32681 ok32681)
