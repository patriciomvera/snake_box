import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 6936723450620822208532) (lf 155653)) (node (lf 188431) (lf 13087146028) (lf 188431) (lf 188431)) (node (lf 139100906021021) (lf 783712102706954268) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733389981) (lf 1004406080123928584) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 110510650499205) (lf 3547567) (lf 7748398213060121411620) (lf 110510650499205)) (node (lf 22542605918217) (lf 136352529055828) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1116991671687872552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 122606955659306) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3187075) (lf 945847186716491814) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 918813494458548240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092016033906830) (lf 918844280247222316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 6272523563778688778248) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143619751945) (lf 107212853018652) (lf 990893079265935416) (lf 18143619751945)) (node (lf 135802102669479) (lf 1116991671687872536) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 7896044233139708969014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549853) (lf 6936714439023520940044) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3473695) (lf 7969795161945964691476) (lf 1597579)) (node (lf 2214830105) (lf 95668451278894) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 900805694897848348) (lf 565315) (lf 565315)) (node (lf 1585337443484827680) (lf 1004411577950584844) (lf 1585337443484827680) (lf 1585337443484827680))) (node (node (lf 13624270987) (lf 3342667) (lf 7969822192339821985828) (lf 13624270987)) (node (lf 837765199679471754) (lf 79172353589264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 963880277192015912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1004410481391730744) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 107212047581200) (lf 7969840210036866383914) (lf 3422724115)) (node (lf 64325524332597) (lf 918820090991050776) (lf 64325524332597) (lf 64325524332597)) (node (lf 63228026216531) (lf 136347495596076) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950812216) (lf 6567779555349635563528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 7969939299124273365052) (lf 10537361547)) (node (lf 66524279119913) (lf 927853678659469336) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 102262098264122) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105583) (lf 7969759128750899150860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 7969840197942238478356) (lf 10000343173)) (node (lf 1466531) (lf 107214464221236) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 1134992876326518812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 122605479264276) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3391835) (lf 7969885242734605287460) (lf 112709673787531)) (node (lf 61026049810471) (lf 918813493921382416) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132727140427) (lf 136347495596072) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846332147) (lf 1004411581708681284) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509587) (lf 963877532305375248) (lf 7969840214434912895026) (lf 46731190509587)) (node (lf 134702859460787) (lf 119852807553048) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045651) (lf 963865983540953134) (lf 64327672045651) (lf 64327672045651)) (node (lf 16711884985) (lf 7969759126551875895304) (lf 16711884985) (lf 16711884985))) (node (node (lf 85835946946058649289785356) (lf 113262784528424) (lf 9002983993249698086980) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 1117010363385823256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 8043708269816829296716) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 7453331359479384997900) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 7969939277134040809492) (lf 11208351879)) (node (lf 30239724216359) (lf 109964249923656) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 136347495268392) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3375473) (lf 9002812839971183280166) (lf 5301739535)) (node (lf 32439284441139) (lf 7600869285471334072336) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832738501) (lf 1116988373152940076) (lf 14832738501) (lf 14832738501)) (node (lf 112434676557187077582258228) (lf 1004421477716131914) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 98966046916740) (lf 100066497314840) (lf 8117414170323392626744) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 138546786959384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 9150503893848021368884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 8117450172732132589576) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 100066497314860) (lf 9003002015344788996178) (lf 121508719763613)) (node (lf 1548349) (lf 1116978477548240924) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 1117010363385823316) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 1098955282677628940) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 7969741118750436147220) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 810743601377476654) (lf 1319067) (lf 1319067)) (node (lf 139100905971869) (lf 810733702350274588) (lf 139100905971869) (lf 139100905971869)) (node (lf 121510666272924) (lf 1004418174752014344) (lf 121510666272924) (lf 121510666272924))) (node (node (lf 109960357789828) (lf 3260741) (lf 6789203550022498926628) (lf 109960357789828)) (node (lf 1333096278779019300) (lf 119859854573658) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 110514274869385) (lf 927841584031383592) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1099000916034355242) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 8117540261217354580006) (lf 82209907356971112272592904)) (node (lf 33538930286643) (lf 7896134284241535614992) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583965263) (lf 109958679560236) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 7969624018563054534664) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846089) (lf 878297595318222876) (lf 9002983986652628320312) (lf 48932092846089)) (node (lf 1107986675685277862) (lf 100061195714584) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 927841586313281590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 7748371178268217606156) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3195173) (lf 7305739396888977145876) (lf 1089541)) (node (lf 270361) (lf 819754099167117364) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 1004421473555382284) (lf 827427) (lf 827427))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7748479277853414228004) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 702640709660016656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813212455051) (lf 112155823800360) (lf 113813212455051) (lf 113813212455051)) (node (lf 1076488969238724782) (lf 1004418177973239864) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 89619861700624) (lf 972870983906623530) (lf 10403094675)) (node (lf 33538661720085) (lf 85769423388696) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605092909203) (lf 119854284357676) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 7305649318299359805448) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 7969885260326791331908) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 1117004865827602456) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426767385) (lf 7600977402648716738632) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056415) (lf 801717704855011340) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7748515297854340235284) (lf 11074117765)) (node (lf 55528357437477) (lf 837769597188259894) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1134992876326748188) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 3318163) (lf 972867685371740196) (lf 112710479126669)) (node (lf 11142328850567594819598) (lf 79172353720336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 1117010363385823272) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 1116999919636250640) (lf 7969876243231931924530) (lf 46732801155093)) (node (lf 103916265447589) (lf 95660598984728) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 1135002771931168814) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 6936804508817045258248) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 117658683621416) (lf 8117540278809540624454) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 136347495825432) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 112157702914124) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 9002857861673805905932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 9002983966861419020308) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 981896882039767116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 95663149137960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2031846) (lf 1004406082137194534) (lf 2031846) (lf 2031846))) (node (node (lf 9731956875) (lf 3482023) (lf 7748461264554416341030) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 7600878292670588829712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 927840484519739436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028083) (lf 118753162035263) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 112161125400600) (lf 882806687403638840) (lf 3691192343)) (node (lf 1499191) (lf 95663149137944) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 963869282075836468) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025499227619388) (lf 972852292208951304) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121508719730829) (lf 112161125400620) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 819740897712635932) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241820749) (lf 136347495825492) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 765693305882492948) (lf 1335429)) (node (lf 1269911) (lf 837765199141748782) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 819740899725983772) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031))) (node (node (lf 2885787659) (lf 3211591) (lf 8117369123332002562084) (lf 2885787659)) (node (lf 32438747504683) (lf 79167521751056) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270277) (lf 1116992771199516712) (lf 14564270277) (lf 14564270277)) (node (lf 1917132) (lf 1004411580500721714) (lf 1917132) (lf 1917132))) (node (node (lf 10035389081661512712200) (lf 3539325) (lf 9002812842170206535722) (lf 10035389081661512712200)) (node (lf 33538661834789) (lf 79172354080784) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 981896874993221676) (lf 7583965261) (lf 7583965261)) (node (lf 16577650871) (lf 6567707497755597504520) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252196339615170568) (lf 878301993364799516) (lf 7969876248729490063420) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 1116992771199516696) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 1135007169977679926) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056831) (lf 6272640659568023879692) (lf 1056831) (lf 1056831)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 7969822183543728963604) (lf 4630585349)) (node (lf 1319057) (lf 918841538447507508) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 927827290783072284) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3293523) (lf 7305793448880598712356) (lf 24740957921293)) (node (lf 33538124849165) (lf 702640712344371216) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 1117004865827602472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723024) (lf 1004410481660166204) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 9002983978956046925866) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 98959536488472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 6715425586424339398702) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130745) (lf 9002749773083725561864) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618171440365453450) (lf 107214061027368) (lf 945863679390908484) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1117005965339246616) (lf 16711622837) (lf 16711622837)) (node (lf 16644776150) (lf 927851481917931592) (lf 16644776150) (lf 16644776150)) (node (lf 1153058960071049438) (lf 7231952416195958210572) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 7969885233938512265236) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 963877534855512118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 102258474057768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1004403882979688484) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3473761) (lf 8117513238520078680100) (lf 918813498284261508)) (node (lf 11745419407) (lf 900799095143497744) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 136347495825448) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 1004413780866187334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 10939072536) (lf 972875381953134642) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 109955994976280) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 837768492375031860) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599003) (lf 9002839845076273135624) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 10939662376) (lf 8117540281008563880010) (lf 121506572230805)) (node (lf 138001260109995) (lf 810733698323644444) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 981896876469731404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 8117450174931155845132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 6936723459416915230756) (lf 40133852274697)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 819754091852234792) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3277173) (lf 7305757421183091310630) (lf 11745222795)) (node (lf 133602945179827) (lf 837748701165731856) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920481182758551566) (lf 100061195714604) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135043461982863540) (lf 1004421478253002834) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 117658683621400) (lf 9002893914660080746552) (lf 14429642899)) (node (lf 93694038668630720082395158) (lf 837768490630152216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419557713788950) (lf 1135006070466052148) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020102025498824769596) (lf 9002956938666584981512) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939724) (lf 5637505059) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 927827290380140572) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241755165) (lf 9298276025712291807322) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 6936714443421567451156) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 6936777493816350752788) (lf 1335431)) (node (lf 1826967) (lf 107214061338670) (lf 1826967) (lf 1826967)) (node (lf 1515681) (lf 837755298235498524) (lf 1515681) (lf 1515681)) (node (lf 1585337443753328720) (lf 1004400582834143244) (lf 1585337443753328720) (lf 1585337443753328720))) (node (node (lf 10403029131) (lf 3424585) (lf 7305739405685070168100) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 918813493921251344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 102262098051112) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1004421476105519154) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3473791) (lf 7969822195638356869162) (lf 10805715085)) (node (lf 64324987412517) (lf 85764591550488) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 1135020364117164076) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926621122617) (lf 7748299118475156291592) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 8117477222917199183932) (lf 3959660571)) (node (lf 31339772715033) (lf 102262098051096) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882073) (lf 900822185693216826) (lf 66526426882073) (lf 66526426882073)) (node (lf 909375) (lf 7231889365801174908940) (lf 909375) (lf 909375)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 7305757411287486660628) (lf 2483200005)) (node (lf 417827) (lf 107214463991860) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 963856087936303132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1004406080929234964) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 7969876235535350530084) (lf 81000833945388945089052676)) (node (lf 1351112876580225036) (lf 79167790317584) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8634058123378647646346) (lf 1117005965339246632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 1004418178241675324) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 918841536031588368) (lf 7969822200036403380274) (lf 1220629)) (node (lf 101716973740181) (lf 112155286634520) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 837765193840148526) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114361) (lf 8117315064743311228936) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 107214597963816) (lf 7969939303522319876164) (lf 33537050976269)) (node (lf 33539064487963) (lf 136347495596056) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 1135017065582329928) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 8117396131735627300876) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 945837291111841812) (lf 9597689991)) (node (lf 11074289796) (lf 102265521045562) (lf 11074289796) (lf 11074289796)) (node (lf 113812943986823) (lf 5637505064) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892519) (lf 1004413778584485924) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 3162467) (lf 9003001990056021557284) (lf 1171471)) (node (lf 1071952929991475342) (lf 79172353753104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 819750793317302316) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305913909) (lf 1004423676470984774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 95668450738200) (lf 9002983983354093436978) (lf 99516339626117)) (node (lf 134702859460757) (lf 117653515894808) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 8043681235024925491252) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 7305793433487435923464) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 95668450738220) (lf 990910671452045392) (lf 88521223348365)) (node (lf 1126003273486450858) (lf 927827290380107804) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956382669815962) (lf 1135020364117213262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 8117477196528920117260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760533807327459983364) (lf 3440955) (lf 6789167521225479897124) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 117660831105108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 98961684070440) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958123) (lf 1004400584847409194) (lf 1958123) (lf 1958123))) (node (node (lf 13892968591) (lf 3424633) (lf 882796791798988838) (lf 13892968591)) (node (lf 133602945163411) (lf 900799095949033488) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071978770998051014) (lf 918836583665713196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 1099000919121363032) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 136350381572120) (lf 7969903268128231079992) (lf 963870385950048390)) (node (lf 101717107957927) (lf 98961684070424) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 9298140896832749518900) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598973) (lf 666609716033650700) (lf 16980598973) (lf 16980598973))) (node (node (lf 270359) (lf 117658683621420) (lf 270359) (lf 270359)) (node (lf 12685107357) (lf 85769423519772) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 1004392885984198664) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490065) (lf 7969732111551181389844) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 7231871355800711905300) (lf 286725)) (node (lf 516119) (lf 136350381572140) (lf 516119) (lf 516119)) (node (lf 12685058205) (lf 7379508363183486566428) (lf 12685058205) (lf 12685058205)) (node (lf 139103053766813) (lf 1004410478170505224) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 79174032212100) (lf 3178821) (lf 7969759141945038684196) (lf 79174032212100)) (node (lf 31338833174537) (lf 138551552344148) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039095304) (lf 1135006070465789992) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040943787) (lf 1004418177033715754) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3219847) (lf 972868784883367974) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 7896125277042280857616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465229) (lf 927851479636181036) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 6789032397843495747592) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 89620667007004) (lf 1098979471933440056) (lf 31337759285257)) (node (lf 135801968418983) (lf 1135006070465789976) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 837769593765707830) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549821) (lf 7231862344203410636812) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3490079) (lf 9002812830075578630164) (lf 1335443)) (node (lf 2214830097) (lf 107214061568046) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 7600977378459460927516) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1004413776973873164) (lf 843877) (lf 843877))) (node (node (lf 11476885643) (lf 3490125) (lf 8117396144929766834212) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1116971880478343184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291233316286277107722) (lf 109958679560232) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 1004411580903374904) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 8117414162626811232298) (lf 5570207763)) (node (lf 31339638464533) (lf 85767544340504) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 138546787287084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466033208) (lf 6789140484234552836104) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550643867) (lf 89620667564060) (lf 8117540273311982485564) (lf 12550643867)) (node (lf 66524279119897) (lf 112155823800344) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 1135009369000935482) (lf 8120901705) (lf 8120901705)) (node (lf 2105567) (lf 8117333081340843999244) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 8117414150532183326740) (lf 11074084997)) (node (lf 1351717) (lf 1116991674574110772) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 8043744272225569259548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3473755) (lf 7969903257133114802212) (lf 112710479093899)) (node (lf 61026049810447) (lf 927820693310341136) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 138546787287080) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496389) (lf 981891930814890000) (lf 8117414167024857743410) (lf 15944596496389)) (node (lf 99517816152213) (lf 7516520472) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995624981) (lf 981880382318870574) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812229816) (lf 8117333079141820743688) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127537679366701088780) (lf 10939433000) (lf 9003002007648207601732) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 1135024762163740696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191374874) (lf 927853680941187148) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105593) (lf 846753701128798220) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 8117513229723985657876) (lf 13355835527)) (node (lf 30239321546759) (lf 112161125466188) (lf 30239321546759) (lf 30239321546759)) (node (lf 8486466157489772093634) (lf 138546786959400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 1099000915631702052) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 3408241) (lf 6936804525309719674918) (lf 3154239499)) (node (lf 32439150206995) (lf 810727103401459728) (lf 32439150206995) (lf 32439150206995)) (node (lf 121509793800333) (lf 819754091852234796) (lf 121509793800333) (lf 121509793800333)) (node (lf 112434528969722038816768052) (lf 1004423676739420234) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 107214597963800) (lf 9002857885863061717048) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 810743593928343576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 927840484922605620) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 9002893888271801679880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386137229) (lf 102265520603180) (lf 9003002018643323879512) (lf 103914386137229)) (node (lf 33539064504365) (lf 1134992876326158364) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869853) (lf 1135024762163740756) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 7969939272735994298380) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 9002758786880050085908) (lf 1106053)) (node (lf 1319063) (lf 878300895061114926) (lf 1319063) (lf 1319063)) (node (lf 1135011022429913244) (lf 9150395794262824747036) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 138553297944732) (lf 1004421473286946824) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 109960827576454) (lf 3293509) (lf 6936777502612443775012) (lf 109960827576454)) (node (lf 1333096278779019272) (lf 136352529055856) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14564270279) (lf 100061195714600) (lf 14564270279) (lf 14564270279)) (node (lf 16980467917) (lf 1004403883919212594) (lf 16980467917) (lf 16980467917))) (node (node (lf 10035389073414974177288) (lf 3441021) (lf 6789203553321033809962) (lf 10035389073414974177288)) (node (lf 31339638579237) (lf 927820695592353808) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 927853678659469356) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 8117197971152999383048) (lf 16577880247) (lf 16577880247))) (node (node (lf 84626873552489231146975240) (lf 810737553593761820) (lf 9003002001051137835064) (lf 84626873552489231146975240)) (node (lf 1107986675685277846) (lf 963870381587218456) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 963870381587464246) (lf 1777753) (lf 1777753)) (node (lf 1056891) (lf 7969732107153134878732) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3227941) (lf 7453313349478921994260) (lf 872488965)) (node (lf 270353) (lf 878301994975412276) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 918820093407363100) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1004423672578670604) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3490127) (lf 7969840206738331500580) (lf 1155085)) (node (lf 33538124898341) (lf 6641530507245635469328) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314784459) (lf 963882476215304232) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723024) (lf 1004421476508172344) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12013707411) (lf 107212047745040) (lf 990885382684540970) (lf 12013707411)) (node (lf 64325524299813) (lf 1116978477548142616) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605361344659) (lf 1135026961187029036) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554777) (lf 738665111048454152) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627467) (lf 10939105320) (lf 909834882237677636) (lf 12550627467)) (node (lf 12416639157) (lf 113255335444504) (lf 12416639157) (lf 12416639157)) (node (lf 103972048106303450790821912) (lf 918844280784126024) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023663) (lf 7969795157547918180364) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 7969876226739257507860) (lf 13221601413)) (node (lf 29140078338053) (lf 927848737836482614) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687948871) (lf 95660598984744) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 1004393987374891044) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3375457) (lf 990882084149657636) (lf 112710479093893)) (node (lf 11745452199) (lf 1116971880478474256) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 119854284357672) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315731) (lf 1004421477313478724) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 9002893911361545863218) (lf 46732801187861)) (node (lf 103916265447573) (lf 98959536521240) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 819754093865517108) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255135803) (lf 828737103596027912) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 117653516083240) (lf 972888576092667978) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 138546787516440) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 1117004865827668044) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 9003001981259928535060) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 112163273179212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 963865983540641832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1884360) (lf 1004410480183771174) (lf 1884360) (lf 1884360))) (node (node (lf 9731956871) (lf 3506545) (lf 7969822193439333613606) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 819734302656217104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695823) (lf 98961684070444) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 122610042732624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838675991) (lf 113262784528408) (lf 7748515317645549535288) (lf 5838675991)) (node (lf 31339772796967) (lf 963865983540641816) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 981883680853753908) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 990866690986868744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 112163272884268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 837755296490553372) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369941) (lf 138546787516500) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 8117333085738890510356) (lf 1597573)) (node (lf 1269903) (lf 927837191689322542) (lf 1269903) (lf 1269903)) (node (lf 1548473) (lf 7896026204447548293148) (lf 1548473) (lf 1548473)) (node (lf 1827023) (lf 1004392886252634124) (lf 1827023) (lf 1827023))) (node (node (lf 5033271307) (lf 3260743) (lf 9002812838871671652388) (lf 5033271307)) (node (lf 32438613270539) (lf 79167790186512) (lf 32438613270539) (lf 32438613270539)) (node (lf 13490495625) (lf 1135007169977434152) (lf 13490495625) (lf 13490495625)) (node (lf 16913350860) (lf 1004413779524010034) (lf 16913350860) (lf 16913350860))) (node (node (lf 9731956877) (lf 3359103) (lf 6936804527508742930474) (lf 9731956877)) (node (lf 33538661834773) (lf 1116971880478834704) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 112157702848556) (lf 5436448785) (lf 5436448785)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210760) (lf 837759151358033948) (lf 8117450201319434911804) (lf 84628054252200188107210760)) (node (lf 31339772813353) (lf 1135007169977434136) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401673) (lf 963870383332311094) (lf 5973401673) (lf 5973401673)) (node (lf 1007735) (lf 6936723446222775697420) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 8117396136133673811988) (lf 1409392645)) (node (lf 303139) (lf 927840490224205876) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 8043708243428550230044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1004396185324437524) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3424597) (lf 7453367401470543560740) (lf 42333143965709)) (node (lf 11068316684945203691532) (lf 702640714223419408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8634058124478226456770) (lf 113255335444520) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723024) (lf 1004411581171810364) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 6936804531906789441586) (lf 12013756563)) (node (lf 93091568025198314593222676) (lf 100059182333976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970752647314) (lf 810743596075876398) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018101) (lf 6789149491433807593480) (lf 17249018101) (lf 17249018101))) (node (node (lf 1286173) (lf 98966985670696) (lf 972885277557784644) (lf 1286173)) (node (lf 136351858475188) (lf 117653516222488) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 963880277192114248) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067577) (lf 7453313345080875483148) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 9002902902068126203924) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 107214598438966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 109955994976296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 1004406082002976804) (lf 1958119) (lf 1958119))) (node (node (lf 918820095555379338) (lf 3490145) (lf 9002956954059747770404) (lf 918820095555379338)) (node (lf 16040452263) (lf 918813493921415184) (lf 16040452263) (lf 16040452263)) (node (lf 12249052440094493409292) (lf 138546787516456) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2007157) (lf 122608834707526) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 13086556184) (lf 1098976173398556722) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 112155286667288) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 9150422829054728552500) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598971) (lf 846751502105542664) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 13087146024) (lf 9002983996548232970314) (lf 103914386186381)) (node (lf 138001260109979) (lf 819740897712603164) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 963883575726997582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 891789697402585100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3326265) (lf 747687703466000420) (lf 40134926016521)) (node (lf 127005338427527) (lf 113260637323342) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 837768490630152232) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 1004421475300212774) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3309941) (lf 846767994779959334) (lf 13892706443)) (node (lf 102816485367955) (lf 9297996761853464100880) (lf 102816485367955) (lf 102816485367955)) (node (lf 12322920481182758518798) (lf 963870381587218476) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136355885498548) (lf 1004423677276291154) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 12282159239) (lf 117660831105048) (lf 891813886658396216) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 900818886352863256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713690646) (lf 963869283820683316) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599029) (lf 6051198665889813790732) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414155484147122316) (lf 10939433004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 85767544471580) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369885) (lf 122609103093823) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 7231862348601457147924) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 7231925398996240449556) (lf 1597575)) (node (lf 1826959) (lf 963865988708352046) (lf 1826959) (lf 1826959)) (node (lf 2105529) (lf 7527172387765978988572) (lf 2105529) (lf 2105529)) (node (lf 1585317652275527712) (lf 1004403881369075724) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 11476770955) (lf 3162443) (lf 7453313358275015016484) (lf 11476770955)) (node (lf 102816082649227) (lf 927820693310210064) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033081294923) (lf 1116994970222805032) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 1004423675128807474) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3506559) (lf 8117396148228301717546) (lf 10805715081)) (node (lf 64324987412501) (lf 85764859985944) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 117653516222508) (lf 7583965201) (lf 7583965201)) (node (lf 66528305946681) (lf 8117233999950018412552) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107144219) (lf 85767544397852) (lf 972880879511273532) (lf 6107144219)) (node (lf 66524279136297) (lf 109956800512024) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 918836584202731578) (lf 5973385289) (lf 5973385289)) (node (lf 14093889000144529899582) (lf 7453250294686092181516) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 7453331363877431509012) (lf 4630683653)) (node (lf 1351843) (lf 963877534721294388) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 981870486714220572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 8117450188125295378468) (lf 81000834017446539126980612)) (node (lf 1351112876580175884) (lf 810727101253877776) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8634058124478159274122) (lf 117653516222504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1004421476776607804) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 927831143100301328) (lf 8117396152626348228658) (lf 15944596496403)) (node (lf 134702591025331) (lf 113254932480024) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 900815588623450158) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641107641) (lf 6789167505832317108232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 102265520603176) (lf 8117513256112264724548) (lf 51129237020685)) (node (lf 67624059232299) (lf 138546787287064) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 9150548940839411433544) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 9002839847275296391180) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 972858889278717972) (lf 10134560903)) (node (lf 98967120789636) (lf 107214866874426) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023060679) (lf 117653515894824) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 122606553006116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973579) (lf 3260771) (lf 6936741474914936373286) (lf 1140973579)) (node (lf 1433745) (lf 1116971880478507024) (lf 1433745) (lf 1433745)) (node (lf 14832738507) (lf 927837185984806956) (lf 14832738507) (lf 14832738507)) (node (lf 68727329169461) (lf 1099000917913403462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 107214061027352) (lf 9003001997752602951730) (lf 810733704834072708)) (node (lf 134702322458773) (lf 119852807585816) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045589) (lf 900818889037381684) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 882780299124572168) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 107214061027372) (lf 1098997064119550032) (lf 103914654638229)) (node (lf 1126003273486450842) (lf 85767544438812) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 9298140911126400680014) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 945832893065330700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3473723) (lf 6936741473815424745508) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 119859854393428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 963869282075574312) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056427) (lf 1004406082405629994) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 3449251) (lf 7748515307749944885286) (lf 1187857)) (node (lf 133603213598867) (lf 8043681215233716191248) (lf 133603213598867) (lf 133603213598867)) (node (lf 999912930287337614) (lf 927843783054671916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 136352529055768) (lf 8117477220718175928376) (lf 13745439023113)) (node (lf 101717107957911) (lf 963869282075574296) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1116991671688364084) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050869) (lf 7969660049559096819724) (lf 17249050869) (lf 17249050869))) (node (node (lf 270351) (lf 119857706909740) (lf 270351) (lf 270351)) (node (lf 16980091067) (lf 1116978477548273692) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 1004393985495842824) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522833) (lf 8117306064141126238228) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 747678907372978196) (lf 90119)) (node (lf 516111) (lf 136352529055788) (lf 516111) (lf 516111)) (node (lf 16980091061) (lf 7527082315773431414812) (lf 16980091061) (lf 16980091061)) (node (lf 139103053652125) (lf 1004411577682149384) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 900799099506311300) (lf 3195205) (lf 8117333094534983532580) (lf 900799099506311300)) (node (lf 31338833158153) (lf 117660831318102) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125765) (lf 837769590141796392) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 1004421475568648234) (lf 16846250187) (lf 16846250187))) (node (node (lf 44532435656717) (lf 3375485) (lf 1098969576328790054) (lf 44532435656717)) (node (lf 8929061901273685835922) (lf 918813496337596432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 109956800512044) (lf 5436465225) (lf 5436465225)) (node (lf 16712130775) (lf 6936606350433440595976) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 107212853051420) (lf 8117513249515194957880) (lf 48929945329673)) (node (lf 135801968418967) (lf 918834384642424856) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 918834385179476022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 7453223273088327909388) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3522847) (lf 6936804515414115024916) (lf 1597587)) (node (lf 270365) (lf 1116988376039227438) (lf 270365) (lf 270365)) (node (lf 614467) (lf 918820091528314908) (lf 614467) (lf 614467)) (node (lf 876645) (lf 122604942393356) (lf 876645) (lf 876645))) (node (node (lf 13624369291) (lf 3359055) (lf 9002839860469435924516) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1134986279256260624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416455883) (lf 1117002666804314152) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 1004413779926663224) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 89619861667856) (lf 9002857878166480322602) (lf 5570453523)) (node (lf 64325255864357) (lf 963856087935844376) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438020455122562727954) (lf 117655261069356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259286072) (lf 6936714436824497684488) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698127515) (lf 107212853608476) (lf 9002983988851651575868) (lf 14698127515)) (node (lf 66524279021593) (lf 963882476215304216) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 9298140900131284402234) (lf 5973286937) (lf 5973286937)) (node (lf 2056439) (lf 9002776796880513089548) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 9002857866071852417044) (lf 13221568645)) (node (lf 29140078370853) (lf 1116999922052169780) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964384813188) (lf 9298140883638609985564) (lf 109964384813188) (lf 109964384813188)) (node (lf 1597603) (lf 1004421474092253204) (lf 1597603) (lf 1597603))) (node (node (lf 86321394720901) (lf 3490139) (lf 8117477209723059650596) (lf 86321394720901)) (node (lf 11142328850567594852390) (lf 79170474672144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458688581) (lf 981902372551442472) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 107757508788287) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 89619862257680) (lf 9002857882564526833714) (lf 29139004497941)) (node (lf 134702322573477) (lf 136347495235608) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 95665028497454) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 801715505831755784) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 13086916648) (lf 972886377069412422) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 119854284357656) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191309338) (lf 963882476215369804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162371) (lf 7969840193544191967244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 9002956945263654748180) (lf 11208417415)) (node (lf 56628540153895) (lf 112163272949836) (lf 56628540153895) (lf 56628540153895)) (node (lf 7896134315035445444742) (lf 810743593928343592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 1004400584578973734) (lf 16711999689) (lf 16711999689))) (node (node (lf 3154239495) (lf 3441009) (lf 7231952430489609371686) (lf 3154239495)) (node (lf 32439284424723) (lf 810727105280507920) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758931085) (lf 900818886352863276) (lf 13758931085) (lf 13758931085)) (node (lf 112434676543674628493180980) (lf 1099000918181838922) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966516703364) (lf 102265520603160) (lf 7305793459875714990136) (lf 98966516703364)) (node (lf 9002857884217955877012) (lf 819750793317302296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 927840486801653812) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329235005) (lf 891787498379329544) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 109962102112300) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 783712100156801052) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 119854284357716) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326217) (lf 8117540246923703418892) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 6789167512429386874900) (lf 1138821)) (node (lf 1319055) (lf 819750800632234030) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 9297969746852769595420) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 1004423672310235144) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 109960827576452) (lf 3342661) (lf 801730898994544676) (lf 109960827576452)) (node (lf 1333096278779002888) (lf 138551552344176) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 119310502125705) (lf 963870381587218472) (lf 119310502125705) (lf 119310502125705)) (node (lf 16913350860) (lf 1004406082942500914) (lf 16913350860) (lf 16913350860))) (node (node (lf 10035389081661512728588) (lf 3473789) (lf 6936777505910978658346) (lf 10035389081661512728588)) (node (lf 31339638579221) (lf 963849490866536464) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434513) (lf 112155823800364) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 6051198663690790535176) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054144109948558278664) (lf 878300893853155356) (lf 7453367414664683094076) (lf 84628054144109948558278664)) (node (lf 1107986675685179542) (lf 981884780365135896) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401685) (lf 981884780365381686) (lf 5973401685) (lf 5973401685)) (node (lf 1056887) (lf 8117306059743079727116) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 828743700665794580) (lf 1409359877)) (node (lf 10805813393) (lf 837768497676632116) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 9150503880653881835548) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1099000914021089292) (lf 942183) (lf 942183))) (node (node (lf 24740957888523) (lf 3162451) (lf 8117414159328276348964) (lf 24740957888523)) (node (lf 24741897609229) (lf 7526974222785304559632) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 981896874993221672) (lf 120410282221707) (lf 120410282221707)) (node (lf 202318730371182) (lf 1004423675531460664) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 14161191059) (lf 810737552788455440) (lf 1098971775352045610) (lf 14161191059)) (node (lf 64325524299797) (lf 1134992876326060056) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089990970954113218) (lf 136347495825452) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 7969732104954111623176) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 13086588968) (lf 7969903274725300846660) (lf 14698111115)) (node (lf 136901614297269) (lf 963883575726948376) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 918844282663174216) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023647) (lf 9002812825677532119052) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 8117450179329202356244) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 100066497560630) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990151) (lf 98959536521256) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 1004396186398179364) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3408225) (lf 1098968476817162276) (lf 702640716170477700)) (node (lf 11745452175) (lf 810727101253910544) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 1117012562409111592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 1004423676336767044) (lf 16846315699) (lf 16846315699))) (node (node (lf 83417800140907063963435012) (lf 89620666875928) (lf 9002902918560800620594) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 100059182366744) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672078421) (lf 7896026217641687826484) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599027) (lf 7969822176946659196936) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 117660831105064) (lf 990902974870585418) (lf 86322065875085)) (node (lf 138001394393259) (lf 1135043453861691416) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 1135019264605585484) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 882782498147827724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3522871) (lf 6272640672762163413028) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 113262784577614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 95665028186152) (lf 1646665) (lf 1646665)) (node (lf 16644882632) (lf 1004413778718703654) (lf 16644882632) (lf 16644882632))) (node (node (lf 11745239183) (lf 3539313) (lf 8117396146029278461990) (lf 11745239183)) (node (lf 102816619602099) (lf 819734304535265296) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 98963563118636) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028021) (lf 122610311200848) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 10939432984) (lf 7969876246530466807864) (lf 5838921751)) (node (lf 30239992635415) (lf 1116988373152940056) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 98963563380788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020102025499227422780) (lf 1098953083654373384) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117288054694580748428) (lf 113260637044780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 900805692213264412) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820701) (lf 9298140915524447191126) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 6567779561946705330196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9002776801278559600660) (lf 1138823)) (node (lf 1826971) (lf 927848737299611694) (lf 1826971) (lf 1826971)) (node (lf 1548449) (lf 819740901605031964) (lf 1548449) (lf 1548449)) (node (lf 6241853521) (lf 1004393985764278284) (lf 6241853521) (lf 6241853521))) (node (node (lf 5033517067) (lf 3293511) (lf 6936804524210208047140) (lf 5033517067)) (node (lf 58827831877675) (lf 810727101253746704) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 102260219002920) (lf 14564270217) (lf 14564270217)) (node (lf 2064588) (lf 122607492530226) (lf 2064588) (lf 2064588))) (node (node (lf 9731956873) (lf 3383707) (lf 7231952432688632627242) (lf 9731956873)) (node (lf 64325524299827) (lf 1134986279256752144) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 113255335444524) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 6936642379230459625480) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 900827138327379996) (lf 9002893916859104002108) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 918836583665713176) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901719) (lf 9298122883533751631926) (lf 8120901719) (lf 8120901719)) (node (lf 1007727) (lf 747674509326467084) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 9002839851673342902292) (lf 2483134469)) (node (lf 319523) (lf 927848737702264884) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 927827292662120476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3359063) (lf 882795692287361060) (lf 42334217707533)) (node (lf 1351112876580225060) (lf 9150287701274697891856) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8043708269824413548682) (lf 963883575726948392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202318730371152) (lf 1004413780195098684) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 828760193340211250) (lf 14161240211)) (node (lf 103916265447603) (lf 102258474024984) (lf 103916265447603) (lf 103916265447603)) (node (lf 8929206034056095482002) (lf 9150395804158429397038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 747672310303211528) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15944730714125) (lf 107214463729704) (lf 990899676335702084) (lf 15944730714125)) (node (lf 1531963) (lf 119852807913496) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 109958679658568) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067569) (lf 828739302619283468) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 7969903248337021779988) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 1135014320695902262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393167559) (lf 112155286667304) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023655) (lf 1004410480049553444) (lf 2023655) (lf 2023655))) (node (node (lf 918820095354028164) (lf 3514795) (lf 8117540260117842952228) (lf 918820095354028164)) (node (lf 16040452239) (lf 927820693310373904) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849541) (lf 1135043453861691432) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867093) (lf 1004418178912763974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371656237060) (lf 10939105304) (lf 9002956961756329164850) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 113254932512792) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 7600959377255090946100) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315739) (lf 7969840191345168711688) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 136350381572136) (lf 972892974139195472) (lf 121506572230797)) (node (lf 138001260044443) (lf 837755296490520604) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 981897974504915022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 909804095912099852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 7969741127546529169444) (lf 40134926082057)) (node (lf 819750800901554310) (lf 113262784806990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 900818886352863272) (lf 48933703852103) (lf 48933703852103)) (node (lf 8255266891) (lf 1004423674323501094) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222791) (lf 3252619) (lf 7969840207837843128358) (lf 11745222791)) (node (lf 133603213615283) (lf 7527172381168909221904) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 100063074762796) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754100) (lf 1099000918718709842) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14429642887) (lf 119859854393368) (lf 7969885253729721565240) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 918833285130780696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9150548929844295155764) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 6789068428839538032652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615890572) (lf 5637693484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 963856087935975452) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556749) (lf 122610311200831) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440913) (lf 738671708118220820) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 801722102901522452) (lf 1204363)) (node (lf 999887088542466190) (lf 963877534318641198) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 140750106329248) (lf 900805693018800156) (lf 140750106329248) (lf 140750106329248)) (node (lf 1585337443753328672) (lf 1004406080392364044) (lf 1585337443753328672) (lf 1585337443753328672))) (node (node (lf 13624254603) (lf 3195211) (lf 828752496758816804) (lf 13624254603)) (node (lf 129205167055019) (lf 79170474541072) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 927851479636181032) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 1099000916571226162) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3539327) (lf 9002839863767970807850) (lf 720655664502898824)) (node (lf 33538930286629) (lf 810733698323546136) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 119852807913516) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515480) (lf 9002677715489687502856) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 6107389979) (lf 107212853379100) (lf 990895278289190972) (lf 6107389979)) (node (lf 66524279136281) (lf 963880277192015896) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 963872580610719802) (lf 8120901717) (lf 8120901717)) (node (lf 2105595) (lf 765688907835981836) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 846758099175309332) (lf 4630814725)) (node (lf 1368227) (lf 981891933230809140) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 85769423847452) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1004411578487455764) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3211609) (lf 9002893903664964468772) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 819734300642836496) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 119852807913512) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 1004423675799896124) (lf 7718199347) (lf 7718199347))) (node (node (lf 29138736029715) (lf 927848735286345744) (lf 9002839868166017318962) (lf 29138736029715)) (node (lf 103915996995749) (lf 5637472280) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 918829987132964910) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018073) (lf 6936741458422261956616) (lf 17249018073) (lf 17249018073))) (node (node (lf 51131384569877) (lf 112161125400616) (lf 9002956971651933814852) (lf 51131384569877)) (node (lf 67623924949035) (lf 981902372551442456) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978131) (lf 927853679062138956) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056881) (lf 7231970430594467725324) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 990873288056635412) (lf 11208302727)) (node (lf 98967120789636) (lf 1116994973108994106) (lf 98967120789636) (lf 98967120789636)) (node (lf 118210990497927) (lf 119852807585832) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1004418176631062564) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973575) (lf 3309923) (lf 6789203551122010554406) (lf 1140973575)) (node (lf 1425552) (lf 6715425569931664982032) (lf 1425552) (lf 1425552)) (node (lf 121509793849485) (lf 95663149137964) (lf 121509793849485) (lf 121509793849485)) (node (lf 112434676557187077582389332) (lf 122609103142986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 98966985670680) (lf 846777890384609336) (lf 85771907383428)) (node (lf 6936804533563976614036) (lf 7516553240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9150485879449511854132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 7748515291257270468616) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 98966985670700) (lf 8117540285406610391122) (lf 121506840682645)) (node (lf 1126003273486385306) (lf 981870486713860124) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6241869909) (lf 981902372551442516) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 972854491232206860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3506491) (lf 7231889378995314442276) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 10939662420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 981883680853491752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925323) (lf 1004410480452206634) (lf 1925323) (lf 1925323))) (node (node (lf 9346855575561) (lf 3506553) (lf 7969876236634862157862) (lf 9346855575561)) (node (lf 6863008549520194945170) (lf 900799097828081680) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998050958) (lf 102260219002924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301653) (lf 138551552344088) (lf 945857082321141816) (lf 31337759301653)) (node (lf 135802102669491) (lf 981883680853491736) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9298276004821570879540) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050845) (lf 9002677717688710758412) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 119859854393388) (lf 221207) (lf 221207)) (node (lf 103916399665309) (lf 1134992876326191132) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121517887267174711324) (lf 1004400582565707784) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3178773) (lf 9002749779680795328532) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 7748380189865518874644) (lf 155655)) (node (lf 10551816850932691550222) (lf 138551552344108) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 16980091037) (lf 810733700471226396) (lf 16980091037) (lf 16980091037)) (node (lf 138553297944780) (lf 122604673957896) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 900799099506311300) (lf 3227973) (lf 9002776810074652622884) (lf 900799099506311300)) (node (lf 10920724715757726105608) (lf 1117010366271782998) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512069) (lf 900819985864507432) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 9002956955159259398182) (lf 10035172900632860393480)) (node (lf 1482805) (lf 927820693713305616) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 963880277192015916) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 630578719991365640) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846101) (lf 783715955829489692) (lf 9002956965054864048184) (lf 48932092846101)) (node (lf 828762948696850582) (lf 927841584031383576) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 927841584434233398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980353213) (lf 738667310071709708) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7231952420594004721684) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 1135002774548742190) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1004418175020449804) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3408207) (lf 846766895268331556) (lf 13624500363)) (node (lf 1053944578863022218) (lf 702640709391581200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129206509478091) (lf 927853678659469352) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 122607895183416) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 107212047712272) (lf 882798990822244394) (lf 10134659219)) (node (lf 64325255864341) (lf 981870486713761816) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361377491) (lf 1117010363385823276) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125068344) (lf 7231862342004387381256) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12550627475) (lf 1116982328255512604) (lf 891820483728162884) (lf 12550627475)) (node (lf 11511308765289750364184) (lf 112157702848536) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8120901657) (lf 1135009369001164858) (lf 8120901657) (lf 8120901657)) (node (lf 2056431) (lf 6789203536828359393292) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 882786896194338836) (lf 10000375941)) (node (lf 24741763391493) (lf 1135014320561684532) (lf 24741763391493) (lf 24741763391493)) (node (lf 112163408068740) (lf 1116978477548830748) (lf 112163408068740) (lf 112163408068740)) (node (lf 1089999768120737954) (lf 1004423673115541524) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 112709673787525) (lf 3244381) (lf 945846087204864036) (lf 112709673787525)) (node (lf 11142328850567594852366) (lf 963849490866176016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 117655261069352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 122608700489796) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 107212048302096) (lf 882803388868755506) (lf 46731190542357)) (node (lf 134702322573461) (lf 138546786926616) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1116988373153251374) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 9002812823478508863496) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 117653515862051) (lf 1098987168514834502) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 1135026961187029016) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 981896874993287244) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 8117414146134136815628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8117540251321749930004) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 963882483530252364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 819750793317302312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644882632) (lf 1004403883113906214) (lf 16644882632) (lf 16644882632))) (node (node (lf 5301985295) (lf 3457393) (lf 828753596270444582) (lf 5301985295)) (node (lf 63225878470707) (lf 9150395787665754980368) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832738445) (lf 918833285130780716) (lf 14832738445) (lf 14832738445)) (node (lf 112434676557187076642734132) (lf 122609640030288) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 107214866432024) (lf 7453367412465659838520) (lf 1237015)) (node (lf 9002857885867424645268) (lf 918829986595848216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 9150512901047276126260) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020102025499227619420) (lf 7969885227341442498568) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121508719730837) (lf 109964249595948) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 810733698323677212) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1135026961187029076) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178765) (lf 9002983962463372509196) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 6936741465019331723284) (lf 1204357)) (node (lf 1826977) (lf 878301994572759086) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 7527091322972686172188) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 1099000913752653832) (lf 1827035) (lf 1827035))) (node (node (lf 1138699) (lf 3162439) (lf 7969795170742057713700) (lf 1138699)) (node (lf 1400875) (lf 702640708586242064) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 100063074762792) (lf 13490512009) (lf 13490512009)) (node (lf 2064618) (lf 1004410480989077554) (lf 2064618) (lf 2064618))) (node (node (lf 10035389081661512728584) (lf 3506557) (lf 801734197529428010) (lf 10035389081661512728584)) (node (lf 64325255864371) (lf 981863889644453904) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 963882476215304236) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 6272559592575707807752) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252200188107210772) (lf 819744752848519196) (lf 882808886426894396) (lf 84628054252200188107210772)) (node (lf 1107986125593821334) (lf 100063074762776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 100063075008566) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056879) (lf 9002749775282748817420) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 7748461254658811691028) (lf 2483101701)) (node (lf 1319069) (lf 918833290969448500) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 9298077833243826683932) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1004392886789505044) (lf 942187) (lf 942187))) (node (node (lf 24740152582149) (lf 3277139) (lf 9002857874867945439268) (lf 24740152582149)) (node (lf 33538124898317) (lf 7600761199080276983824) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206375243915) (lf 112157702848552) (lf 129206375243915) (lf 129206375243915)) (node (lf 202317723713616) (lf 1099000916973879352) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013723795) (lf 878300893047848976) (lf 8117540263416377835562) (lf 12013723795)) (node (lf 64324987297813) (lf 2953117720) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 138546787516460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130777) (lf 8117306057544056471560) (lf 16712130777) (lf 16712130777))) (node (node (lf 14698373275) (lf 95668450738216) (lf 8117477227315245695044) (lf 14698373275)) (node (lf 16711622839) (lf 113257214492696) (lf 16711622839) (lf 16711622839)) (node (lf 14564376776) (lf 927851480038883400) (lf 14564376776) (lf 14564376776)) (node (lf 1958111) (lf 6936804511016068513804) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 107214598209590) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768226848834) (lf 100059182366760) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1004400584444756004) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 7969939285930133831716) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 819734300642869264) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140365) (lf 1135026961187029032) (lf 51132727140365) (lf 51132727140365)) (node (lf 16309182643) (lf 1099000917779185732) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 107212852920344) (lf 9002920932959310135346) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 102258474057752) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 819754095744565300) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599019) (lf 8117396129536604045320) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 119859854393384) (lf 7969939306820854759498) (lf 103914386186389)) (node (lf 102816351084699) (lf 85764860084252) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 8043744298613848326220) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 7969876222341210996748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3211577) (lf 6789149506826970382372) (lf 22541666230281)) (node (lf 100617059360903) (lf 963883583041880142) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1116988373152940072) (lf 44535120453701) (lf 44535120453701)) (node (lf 2031816) (lf 122606687223846) (lf 2031816) (lf 2031816))) (node (node (lf 13892722831) (lf 3178869) (lf 9002839861568947552294) (lf 13892722831)) (node (lf 100617462112403) (lf 9150404794865009737744) (lf 100617462112403) (lf 100617462112403)) (node (lf 43435743043599) (lf 1116991671687872556) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110105330) (lf 134155384815696) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159251) (lf 13086916632) (lf 8117450199120411656248) (lf 12282159251)) (node (lf 65424633258023) (lf 819754091852234776) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617969311018801217558) (lf 1116991671688134708) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14020088513050675216444) (lf 8117513223126915891208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414157133615939732) (lf 113262784528428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 918820090991181852) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369933) (lf 1135026961187209306) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 6789140490831622602772) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 6789203541226405904404) (lf 1204359)) (node (lf 1237135) (lf 95668451049518) (lf 1237135) (lf 1237135)) (node (lf 2105533) (lf 7527109337371195686940) (lf 2105533) (lf 2105533)) (node (lf 8657772625) (lf 1004396184787566604) (lf 8657772625) (lf 8657772625))) (node (node (lf 9597722763) (lf 3342663) (lf 7231952429390097743908) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 819734300642705424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 963872580610506792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3441023) (lf 828755795293700138) (lf 9731940489)) (node (lf 29140480991253) (lf 9298140877041540218896) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 113257214492716) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393785) (lf 7231790284410349322248) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 918823944650850332) (lf 7969903270327254335548) (lf 1269787)) (node (lf 66524279136309) (lf 102260219002904) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401625) (lf 1116992771199991862) (lf 5973401625) (lf 5973401625)) (node (lf 974959) (lf 6789167508031340363788) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7231970434992514236436) (lf 4630618117)) (node (lf 352291) (lf 98966985932852) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9150512887853136592924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1004403881905946644) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3408215) (lf 7748515306650433257508) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 9297861653864642740240) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 113257214492712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 122608163618876) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 7748461271151486107698) (lf 14161436819)) (node (lf 101716973740197) (lf 109955994943512) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076883) (lf 9150404811357684154414) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114393) (lf 7969741112153366380552) (lf 16712114393) (lf 16712114393))) (node (node (lf 51129505521685) (lf 100066497314856) (lf 1098986069003206724) (lf 51129505521685)) (node (lf 33539064487979) (lf 7516880920) (lf 33539064487979) (lf 33539064487979)) (node (lf 16644776136) (lf 1117002666804412488) (lf 16644776136) (lf 16644776136)) (node (lf 1056893) (lf 7969822179145682452492) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 9002920916466635718676) (lf 4765048839)) (node (lf 12080947362) (lf 918836589504331834) (lf 12080947362) (lf 12080947362)) (node (lf 127007486189767) (lf 113254932512808) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892551) (lf 1004411579561197604) (lf 1892551) (lf 1892551))) (node (node (lf 918820095555379332) (lf 3539297) (lf 9002983975657512042532) (lf 918820095555379332)) (node (lf 131403384971407) (lf 79170474704912) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980293) (lf 810743593928343596) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 1004421477447696454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 13086588952) (lf 8117540267814424346674) (lf 99516339626131)) (node (lf 134702859460773) (lf 5637505048) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045637) (lf 900818887158333492) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 8117414143935113560072) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 138551552344104) (lf 990907372917112912) (lf 121508719730843)) (node (lf 846779546229620890) (lf 918820090991149084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9224371956933029609626) (lf 113257214541902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3391803) (lf 8117315080136474017828) (lf 79790579942186610048679940)) (node (lf 1035927981531652258) (lf 1135020368882270286) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 927840484519739432) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3375481) (lf 8117414160427787976742) (lf 13892706439)) (node (lf 133603213631667) (lf 7600959357463881646096) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 1116992771199516716) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105268) (lf 1004423677678944344) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14429905047) (lf 13087146008) (lf 909828285167910968) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 927840484519739416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 9150566944242804670516) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599005) (lf 6936642381429482881036) (lf 16980599005) (lf 16980599005))) (node (node (lf 270363) (lf 13086916652) (lf 270363) (lf 270363)) (node (lf 12685107381) (lf 981870486713892892) (lf 12685107381) (lf 12685107381)) (node (lf 51132995575837) (lf 1004384089891045384) (lf 51132995575837) (lf 51132995575837)) (node (lf 3457297) (lf 7748371182666264117268) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 7748434233061047418900) (lf 1335435)) (node (lf 1318945) (lf 981880387217866798) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8043681221830785957916) (lf 1597507) (lf 1597507)) (node (lf 1585337443753263136) (lf 1004410478438940684) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 11476787339) (lf 3293515) (lf 7748461263454904713252) (lf 11476787339)) (node (lf 129204361715851) (lf 963849490866044944) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033081278475) (lf 109956800512040) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 1004406083345154104) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 95668450910254) (lf 846770193803214890) (lf 1204243)) (node (lf 33538930286613) (lf 819740897712504856) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033618231379) (lf 7516880940) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 6272631650169745866760) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 1098981670956695612) (lf 10537361555)) (node (lf 31339638497305) (lf 1117002666804314136) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 981886979388637242) (lf 5973385241) (lf 5973385241)) (node (lf 2105591) (lf 7748398199865981878284) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 7748479269057321205780) (lf 9463472261)) (node (lf 1400995) (lf 98966986162228) (lf 1400995) (lf 1400995)) (node (lf 112163609419970) (lf 1116978477548601372) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3359067) (lf 891802891542118436) (lf 86321394720907)) (node (lf 25841409253391) (lf 900799095143464976) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 7516880936) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577896691) (lf 1099000917242314812) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 107212048072720) (lf 846774591849726002) (lf 46730922074131)) (node (lf 103915996995733) (lf 117653515862040) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995625029) (lf 927837186387722286) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 765686708812726280) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 113260637044776) (lf 8117540277710028996676) (lf 51131384569869)) (node (lf 94902964506261946789871642) (lf 117655261069336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626206978123) (lf 7896134317226884448332) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 7305757406889440149516) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 1098959680724140052) (lf 13355786375)) (node (lf 1368103) (lf 927851487487967304) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 7516553256) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004421475165995044) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3285391) (lf 6936777503711955402790) (lf 3154255887)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 13758980237) (lf 95665028186156) (lf 13758980237) (lf 13758980237)) (node (lf 112434676557187077582389300) (lf 1004418179181199434) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703378) (lf 107214463729688) (lf 7969840217733447778360) (lf 98966516703378)) (node (lf 9002857885867424759972) (lf 136347495268376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 918833285667848244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298289549712696230074) (lf 7969876220142187741192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 107214463729708) (lf 9002984000946279481426) (lf 103914654638221)) (node (lf 1126002723126591642) (lf 85769423487004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241869901) (lf 117655261069396) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 990868890010124300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3350935) (lf 765702101975515172) (lf 110510650499207)) (node (lf 31338833174565) (lf 13087146068) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 98963563118632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925291) (lf 1004413778987139114) (lf 1925291) (lf 1925291))) (node (node (lf 44531361898509) (lf 3539321) (lf 9002893904764476096550) (lf 44531361898509)) (node (lf 8929061901273753084066) (lf 7600977371862391160848) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071978770998018190) (lf 102262098051116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 6051162634893771505672) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 89620666974236) (lf 972878680488017976) (lf 48929945346069)) (node (lf 101717107859607) (lf 98963563118616) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 837769591886659638) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050813) (lf 6125057699778824273932) (lf 17249050813) (lf 17249050813))) (node (node (lf 221199) (lf 10939662380) (lf 221199) (lf 221199)) (node (lf 139100906021045) (lf 7527055294175667142684) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053766861) (lf 1004403881100640264) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195157) (lf 6789149498030877360148) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cee12087530e9a0c1299cc0f501e2009a99bd283262510e62108438a66b004c12c53338c6e006c93e52898a224a22998d3310a7615542a89048a6634cc42a4854520954cc6830855d237143ee3a886030f11401e2178530a007400c803855d21f5400e2a4854520054cbe11d865904b2002c13d532d83320712995c54923754c9e3dd931f0a3e22fc46089151212232c45b932725714ca60cc931f0a3e22fc46089151212203c45b81c5264f07e42b853258f7616742f6931326470894990c8d7038a20664408818a63f06743a5931d8a3e170a98dc75307b111160228444a63319643365317833e009a98ac8cf11f323ec47c5313844a17b430e53118cb219a2987c05d261b0104041530b85960a8a984d04f238214f48de5307a0d6470c2a391e0a60b108401d8151258e10e2298c6cf0a61441e308870d08b6161a87fd00b220e151c87f4531826e14c2981c637003609ea223c04b088d4c06021805d01054bfe0968532a5fb004c00d8082a5f701040ae92f9802e020a97bd2f70a7e14dc85c52f7a19e152c85b52f58c2216c2979c05d04f54bc630786110a594bbe330865d0f610ba611c82e8a5db10bc0968530a5d71d4c1ed52e98f821072973c42f0a611f8e46487e2a5cb010404452e38856122c32b8466913b08f432c827690a3227442852e181be0b2296fc22d0802181496d52dd8ea60f7296dc1a303e14b6634480a7054d4b4e3d986d70ed50a669698298a5af1a943508646886b108421a4299846e024414c52d5a5aa06240c28f74a5ab3edc0c18f7aa35f133c26684c3235d4b4e41f87e6a5a33cec806818522314b3e3da876aa59b08dc04a829884bb08ec12e488b9192222a12dc05104b5200e464880284bb012412e52cb8f061bc2964c7850ded4b1e446880590fe2012962c05104b14b0e31986350ebd482e331920aa583052c0e252bf8cb2035a95ec7a70f4a09c41c792bb842e0b6295cc59d0c394ade34d9206a56b1a6c20880df058d4ace3de851b0c3d4a8611d835b25414ac641f8826a55f21643fe52ad81ae1efc3d852ab8856184c308846aa5531cc439f87b0a54f06142aa8150a54b025414b485992022162951c23b069e4a86026825aa53f03bc08e529d826e14d21bac40f06e94a6e3ee8884a53316342cb8ba2a52f00c421b52958856018c07c846a84f308f403482d304f14a4e1bc920aa52316342cb8bba85f3009c90882f907154a3e04e84b4a51b06940d084b4a51718449098027033e0872944c51b0a122bfa943c91510a14a1630f81c325072334408c90910214a062d39234a4d71bf4935527f913a229206bc74f0e9a191a069c0d3001a035a93ec23d04f149ee04e84b6a41708f490552798e7219a293bc1ff021949d634d86b2a4e71a6c13082c889fb184c07c84fca4e3027425c526f8cfa1a42469c8d511a549b60248258a4d7103c130869b059208041bb52698e9606741e052678c1e1d743d84443809e110a932c6cf026e0c020fac6bf0c8e1c0c37941f383e608240fa5263863615740908152a4c3194402b8452a4bf01ec92ec8290fbb240c3ee525b822e020a92cc12b008e078c0ad5257916a245440352558f8e220a929c0cd039a076410e47d18fa223c437252518e2205dc1c5489b91362404441524f804200342224251806e08dc156864d04a14936324803b0aba10ea223c4e3088d492e2a4812302a54926325832f04a9491e38881770b09491611282070c3a206c48a88caa48720b4400c8df1001490639487330f6148fe0258442a47b05ac37d81930e4a48ee40688d511f948e633f864700420a9a91bc495011548d620781690dfa0ddc0b2c72510c6245447b415f8ea21752046c165001e057a045c08d0016022a919c72f0e7a1ec2918d22502b548be917904506a24092917c357069240d2916c357067a408a915c42909221112910c6470d521b043d8400380060004910522981360b2c152522782b600749128119019948960948127043913f635384fca447184c3538500888310a4220520184820d1c90052218d760ba290fc61309f922564648894a43b1e6c3598913113b2454470488f9202226a3e3c7c7111d21ce2148446907f240441f47cb8f9622723ebc7d710e522be3e888ae91231384223485d8fa221723e5c7cb1121227e2148444908304ac0b147d58faa227a41ac83512062102419c9011065096611d825890b7216c421c8f51085486e11d825ca43308a4289806f0c3e485e088921591a21fde47487f6a42705c40ba8026a42305cc0b78026a41f1d440d285d4a41b037c087520b80d209ea904c60f094a13f2102c20503fe1d241e1876d10ea2454482520791a21f663ec88e70d61481619c812b0601480e2cf859d0b1a2f02900c12b0d8a0c028ffc20b042207c28bdd1ff22de131c8bd51ff899213448b351fd8342069425c51f1834606848f851fb841a084c0f851f58aae14fc8c351ef846609428f6d1ef23ea47b28f4d1e923f60c2418e908ca3f744fc18590a6a3eb47d4857830b228947be8f7832106120c7484951f98f3a47de0d183daa3eb0c3c192908aa3e716ec53451eda3de47b28f8c12b004e190418151efa3de0c541959088a3df4294188913ca3db4254899831922c52bd628d8af4a3d7144c57e51e9a26a4274188915ca3cb012c8f251e7808e058a8f2c4d9088d) (ReplayFast.packedGroup 6 0x4e429d2c5110f7a0f842f793272747187c1148b80a7430b6c69a5327919a234447888e7264d4e7e0378b80a64f1db43ca86b09fd33fa42039326a73b17a46b7539b89fa0b729ccd2b3272f4a0c0e3532798164e2c993538981c213c2993cc0b17024e245738d6f028e4c9a9cac7f7021d4e4e9c086b2a7230fec6778d53016e4e3e0cc81c6a713302c9c4938b8bda35ba9c4d38b18163fa49c48cef07f60b6c6a98d3505221a2c151825721094e3604e80d4a7172e046058fe90bb64e149c4cd6119de02dc9c3822507c20fec6a98d7b03321ef40e392830c3d4e1e2888d7aa70b176c11283e10bfe35dc6b7819b028e167c0e28811119a18743de8d7aa70702dc15d4809902220227f4cd7d269a3fa29c0d37b0c414de60ff83c29fd335f43db8b8104523fa42d2861d119a23c49bc83e107f2354c9bfc7490ed94df60cd874726394dee46988eaa6f3302c6be937b1fd232045c08c0b1afa1edc11085a50c3a234447387f719de4de428a8d7aa6f308849a58ae705b64de29bdc5f91add4de66bd92751a694dde34e82c8a6eb196497953738cae19b29b8c83d11d94dbe984810ea6db04449b5c7f710294da64578888a6cf1a64355536591e223329b1d2b326c34854087535f819207b29aec04d24353fa612b8fe8a6b706946bb534b80de02c40884fe9a6963fa29acc05900b608729abc7b7268900260048822a6972e046be934d04521edc1fc8d530e920f846b7859f268b187499fc8cd11e21db290bc51b242e4aca994c20711b94c9e11283e119de02c40e58811119a4acc6bd530b821a4c2635887fb8ff623b27f4cd5d1fd212545c08c0b011a35bc0a3859f1ff14b8601f80cd257f00540414fe988262e046058c81011a35bc0a38f0d1fde0a0c9888fe8a57319249a2463191be18c2953c4550b0d4a96070810ea52f010c90d52858f6e4a062f9861ca4d704dc3678302a4c7002c00b8162a44f011c91352538bca4ca2924c04724a548f611e934aa4731bec9935235844a4a12916c39b24d548a62cc923ca3e34cc4984491d805a4a9a48dc7bb257124663da9274922f0e7491a4915847e48e2484c39d2501241e12091f0920708f4985490188224b8247dc23d257d23d6210929691d319dc95248d580724922464c03b24c523161aa922c910308fc914424d84660932163c411058d0a5e11b8296889f108c22744538846114a1bbc40f06ed09ae11a826a84d308d41344267846a099a136c23504d90b2620882c8894310942504373881e0dca1b8c40f06e10b1620882c484a708cc129424f8466093a12ac23304a90bae11c82ea886f108421b4433884210ca21dc4210875148e213852288a3108c228481f9102207a436c88110d9215e4408856909f2204427483d910220f23fdc8810ff5081e46a8206902f235440b48a391aa228a455c8d5115521fe46a88c48ff323543fc480d91aa2032418c87f10611fbe43f87ee8fcb21fc3f24009919200223f6c8c90fd922c646488b091cf23a447348a991d222a2429c8e910a5212e474884a916723ec459486191f6218245cc8fb1171226647d889891e3242448348c19212230243bc90910ed2126484884891b3245446c47d3922a1f4a45fc915117d22d648a88b4914b24544524875922a21d2431c91510c5237e46f88f090e3237c43848c791ea231a3f5c8f50fd522f648188bc90df240c4374825920220923e2c9010f8922b648088ac8f3724643cd4913923a1e6a46ec91b0f35236e48b879a91b3244c3cd463191b618c2412c8d90c61208e46e8630840f208c10348219042081a40fc825040d206e40f82068fa7206c10340098fa600223e7c7cf00111f363e680088f931f2400447c58f8a00221dfc40d077d0f0620683c0878710341e144a3884a128a292c4270a494cf611f933e912310a44484445885211120afc60f02bd4bce11e92f2888f10a422352df81924b7a97fc42f25fd4a4e3319292a56708ac95952cd8cee4b32946c42d25194a3e216928ea53b1b3c94e5271885a49c2926c421249949a62069268a4f710b493d526188464982221c429088548fe214923ea41f180c90742578476095a280c6130a010a8611f82a0854b08fc15242a3847e0a8a8f2c42d23c9174630785d0887f10a421f44bb885a12ea25ac42d096912ce21684b2a40b090490244fb8c2613ea27cc61309f113fe30984fe8a5b10bc296427b847a09ea13bc23d04ed09f611e827c854f08fc15342fd84820bf2180c241060114d621785348a5f10bc2974275847a09d2234c42b08d1162630885888b0f18442c345858c221612182c24106090bfe12082fe8607090418142a9847e0aa2235c42b08d5119e215846688c710ac23144658856119225bc42d096d12e621684b88a6710bc29945818c2216022c1c6110b05176630785d88bab183c2ea45d38c1e174a2ebc60f0bad47f621691fca60710ac99e52f1885e4bc296cc23f25b11916322930284b708ec12d52478c22491a932c24124c94d560278872a6a7079c0465351831e4d3e467880b91f6202a9a6c5eb1add4d2e32c827a84f3198c13c481d903a081a9a4c6690c6a1bc241dc8fb107522ee46a88ba90cf23ec4335347a6821b8a9a2c6e3268710e49a0c88b11e543fe0909304a007400c87f533f859a027c1524839a50e20e2401c80311e54cf6034866308d5)) (q (ReplayFast.packedGroup 6 0x8b40ea85310a2a14246ae8d670c2603bc94f808119de0fac6a981a303d635de91281609adf01049ac80269703302c3028d7d0c0235dc3a38d6f0bb62e029add1a5208215748c8534580823fa69ac808297031edc7f48b8104524d126bad3650c39011602284409a6b1a2490f4c818ea24e62605cc0b269a35d405585311af608c40ea8a451486089428887bd0a2a14246b08d5d1ace031c060861301de33bc6408d7d25d20b6ca198d35043a065c9c5935b07d2354c0d3802709be4e8e22c84faa717291452185e31aee137c0d484fb08b2009a9adc69b038e20547abc8e70d5932060ea85311af614446b08cef0a12359c07785f307ea4d6c08b84df24da32047ab921f09f642b4140827921ed4d6e6bd81d50a22139c6b04d7583aa4d342988d7b0462302c3de85091ace4a7c0368b811aea35f497483911ade08942cf814728124c4a6bad34d1af61edc1188c0b03aa14c428885150a1235846ae8d6701de4a7c6778b8107ea35d46bb84a51ade023427d859f028e1234820534d95ce228e6bd851b03a9134e020816083ab33bc9a6938b045a14c45228a4305b635ec69a869b26b6032405f80c5022609746b093a325d250cc3de86b111d6238446988a3250e075426985df1aee183c0d2821c89a7187c8ce90cb03f60aac16341d5a7164d340648d61015608b42ed81e503aa18642698d6f043a154c72053a3a69a4e2c9ad80c90d294d6e9a68d7b05b634d434d938b045a14c49e192e90f7a4f546b0935b0d6223ac46993a2a7ab34d4677934d271608b4298860525be07c40f98d5303424a8ca1853c39afa4d349c5822d1af60b6c69a891911d6234c3da93f727454ec61558f86a73f06bc1ed539d8c761bca9c5d34d181635ec16d8d350d361ef411286b111d6234c9c5861ea7230a94150868927854d365738d7b28024e74573939f1af650049f38a43148a14c49cf822f269a4ba49ea940d0196030ca198d7b0f7a32040558ae704564e44a0a821d1aba184c6b384e5276150ce90883b2a7ab34d46bd8ae7273e4d34115940d0156037c08687f1250e33bc29893d5256a354c147940ea86350d414882a11f3950362988cef28624d349cf822f25d207cc951940d286550d66a98cef0a6234d4150829120fe0ac488f54339fbe467415890caa8632b9c2ed94011af54d366bd8d7d0f6e2b9c9a693af84564ffc30f539f9af64e7c16e8c8101a633bc5738c0b0162088c3de84df09ca505427e93af1ab950be0a381c2a73f33bc6058ae701624e7c9c58fdea73f2b9c6058c8119de02c411185db273e485a9e5c3f5279550b646088cca857089c037810ea85303840865427a7b610e2a12c69901c24c2aa11c8d30c3d5086062928aa83f1a6c93988510d6150760cf81a1004d4d6e29885db0bbe4d6aa0dc1a503e1506687d81ef282f1b0c976541580e61abc3fd811090431fdc410541384be0e32453c8c1114d5046039936ea81f068c96e540d8bb614c40f893e7834a4f9aa05c62128134d3c0ca539181b203e49c8930aa80f1c243d8540589361a7427846c98d921ec2a01c69d058d500695993ff91a24ff647386aea7f708bc96d53f991a618829fbc5310bb617849add35b03e14fd606f869b26154fce3d582d8a7e317cc3db861ea7df06643a483c2a7db19fc15153eb85220f0a9f4c071021d4e769ce8d60a7cf35dc2ee8d6ea7cb06949cc53e3845601c42d293e18c424d3c0c9533f8f7a4cfc95953df81624f529eec80b0fe94f6e418888ca7b301c42d2811127af485431053d581be0a4408692b527a74a1c3f853d18e96126c2e253cfa4220e329e6c0e709e54f2e2f99384a7931d742ec5385844a146c05892b3270a23440ff87f702194e2634c9388a78f011c06742fb8eae069c17d83dea78b22fc40753c3835e175a929c1470dfe494a9e0c8111039244640c8910a6d7071c9b5810ca77f06742e253bd8cb24eee02e927ca7734cfc30f53b78cb249f29dac1a50bad1ad6109811c8a6314c420386b4a73312942eb4fe98b3e2e0235acc0b0d6a3fa29c2c22527313fa61f08fe91af614c467783fb1aa64e2c9c253918d32359a9c2c2250f7a066430f88cd11a620440e382ad27691ad6605938b0a6233bc1fd8d5307c235ec9c88c0b0a362b9c35a82250f7a06649c293b511a6205c30e81c505b62e04209818722361a2c15153b590fa23ac1e187950d594e169c28b80a75f4ec46b345319af635f429883e107f233bc6a993af26f234d416d8ae7269a4c9a9d9c4a509f94ec611580e10d321ac447588d30ff222ac310810f09e6162c0368449092d4c9e3da932725654de63a489190d360a44470928710ea4de416353af8f6a146c57382db1a6a1a6c148934d040b1d243b68205120a4eb694382c68a6335ec6be87b507c2302c29885f3044a4c9c30f45319af614c428a8d5c8a6335ec9c88d7d0f6a102c28d850915ce359c07782310a622e029d5c4a5275306bc3ae85d68a63184c60583e1148a35d46bb84a5035e1d7427e921f09f608742ec87ab0d46115422c813102f214c493e8413071135d611285f303361d1c3b6890f11a621fc30e85c50b2e12646ba93a788aa13ea9d0c14703891e3e22a84ff0f56161a35ac29127411abe35a878f0d5d4e96112861ea72335846bd87bd0a224e946be9391080e302a9c8c3e1044a17c430f88cd1022) (q (ReplayFast.packedGroup 6 0x1bd2a01c0e72805558e246953eaac318443098bad0a122efaaafc2251bdb481c30f4dbf8c22183c2f085eb1bb922f6308860f1bc617746f64885917a2212581c6110c2636fc5818503161136fe30886130a16144c6df555d8f7a146c90392b2aab714e4aaa8e26aab3184430786b70d72389caabc12d0a695556308860f2a99554e2a28e26aaa31b0c978554f83d61822aa6c12d0a5d552e38a85b0a53b10bc94e55498f0e079c305554780860962aa2c32f04a5550e1aa935caa83183c30984b38cfa12caa9fc05f08c91dc63db8770aa7b3104a9dc5e1187523ce3ae81af07b9000e32488ef11e621644458003087154e62f586d5123654de98a8720965b0ffc9754b27965a2c9a35ac2090d6954d61da82a6aa67015c13455318e8219b2a89c6592a253c86790831906363c32790cf11065e3c82a97c65708cd54b631d82a6916322c442f425586560ac412a552b8ea21742a94c5bb1b8d549e33f8690aa4b0b2ca2555238e1a191aa90c67d096d547e2d38ba2aa3b18cc93e551b859649f2a8cc1a50bb1545e2008302aa2b0c6480e551386f209eaa88c80502a151be388946eaa1f00f412a5369808e058c132c01d01a9098e9b4843a846b0fb43724009846a098c1328008aa1b137c937550b824a1af429248dda9a22372a84c18500f9541e26f94b8a9931374a645505825a0572a81c63b0ddd4abe090803b02a24abc17455018f8a1ff2a7fc83304d153f6007801d01a153ee31a866ca99f137ca6754f9830e0542a7bc7ed29ad1f2e3e584a0a9eb0624a4b54f384a64f6c21b54f18e6e199aa77d29b087153b62b192e69037219c40d54eb8c661a32a74c6330d21539e0958304a9cb48ec0c7527b8cfa49eaa71c7810ddd538646f86e2a1ff157487f54df80aa01f292ec03903060a1492e54dd8016005c0b054dba84e094aa6cc055030601f2a6bc09101750aa634480a70551535633b84a0a7f34fe443554d38b7630a2457c523112722bc44954d181ce081aa67c67d24e1533602f8088a997062403e54c98b8e49c2a63c575298b017c23444a3812a19dc25154c3892219baa60c82d11be1b7aa5fc4e510e552f6248843ea97704dc3678304a97319f4346404589260112489c04f2455215e34d82c510ae244aa5bc04d04b1200e0a888030dc520ae3f5882aa96b1e0437b54b38f021bd2a58c09b054152be270843ea95b15d497654ab8aea122ca54c65708d1529e35e81250a4552960968160a947095437188df105911162498444a9431aec37154818d864bfa6d8c59929012bf6206874911b12bde57e851b0a122bda57ecafd0a1636c2a4fd3db23dd14a629485888d931b34364549da05a460c197909c849b00e4126549b832e1712a4cc0c9045a07c2a4bc02f050a192c192925d80fa49741295495a53610d2a49c1af0eba17529eec7b727b9524611480710a2e502aa47c0e901d6009aa46c7490781522e387838ea9131edc2f0861ea85308ac2859428a90f4e1c3ac868ea90b08ac28b8620a9071bfc0b68376a7df0fd414893eea90305ac37d8570a8ff219c43c547d85be1b4c1b2547b8be6330aa3cc64d087151de46788d111f2239c39294758f2e1aaaa39c86d11ad519e908802705de0e2a9cbc2250336178c9cb861c8fb308943ec5465873a519a6ddc39d02d21bf41bb4b9fa8ca2ee42cd8b9e97832f046dd4f7b837a06fc7bd5471a8e234ac2f18bfca8e317842f98bf6978316945e0546f82ee16229f0c22927c12cb62f08b2ca8db1d1c9dc546b8452064a6ddd46b1b76169c5ce546b8b2a165c5cf4bc18b46164c5e054698df61c82679c16902d633caa33c16928b904c609a8131043936de2d2859f1b6d51962d1859d1735518e020815ca8c317bc2f885e91881517e5ab85ed163551763dd82290b4e4f82a2dc1a3043951660d183dca8af069425585d69a6b0a9434f8d34a8ab1a9c07c84fea8a7192421b9341a6821b729c5c16d271551460ed9224a89f013c0b0544d8136512e33f82a4a81f1004a0754498e964efaa23c1a325d551160cd85e525814e469c381af27220f726bdc213267a0f723ecc1990e96178c1e18d7b038d17ee2fd87b5044a14449f887d92771510e9f89441a42a0432a12c7bd04565092410c821021905fe115810f0fe21fdc3e988d102fe1882a1fc03f01994db69b681c0a87b206c405818aa877051411081c4a8731d1c3b654378f4a1c2c38892ed0ba950d60b78386a86722a4468543185c249a29f3c5eb04524f9a967d365259d505647586b0a81b04ac17e540982ee161a9fbc5eb1ac14f9e2cf93dd8c3a4d943b553d5852208129dcc7b727714f0e217842d0ba54e66100810ea7171bfc1ba5387895a06b42eb53618db6052c835534d90120702993c22301624c2a98bd3dd031535f648881c69af7205c43e4d679016206a6b0c51b264d1f6646887950fb1357602380cc9aa701bc9b04cef881a21d43e983c102ce302e16f838a9703066c2e14ae78426175a522c83b0515290e05d87ef111914c6077822d253e07cc8ff81f10082068429848a383e647ec0f88d53023914c630984ff043a116498b41d59af6228c5738cef1ace302c1168b8103aa14c45228a430a2214546b08d5d01924a7c0f981f11aa7010403f941c99df14240ea4b81970235849c381d49703302c3028d7d17024d346bd8c0b0192) (ReplayFast.packedGroup 6 0xc6c39056a98fb601eab0fc5a72c3d5a9e006801501115a963dd82290b4e1882abdc00b2af55a8e866830f21195a862ca8b58ad2b0e8c6264d2796be165c69350b1808e5a52794c5a527c120d641a8268912b20dc44a92609e4f5a848588f2708e23ca2858c47908fe42c2b50cf2d217211cc860569f88e642fab4ec3cb054d5a6e9a88620ad3305240c7569782560c02b4ac1e302b65a4e00e80ccad23168caccd5990c415a3e0a48bf2ad1b1bf4392568b867207aab42c0312d095a26247805f2a5d5a1e2858d16ad0b01ec94dd29b11e9023e04780baad0723e4472536983ca4da2a80d50102a55a061ee945903560352b3fc1212c71502e114940aa7b3089c9ec534b84464d2a17cc64105f159c62d29670ac831774b2055d981225762a9cc7b32a7151b62f0946ca9231694a48525d86464972a12c50d28494f9e3db93e6a7231d749c8537987d64de29b0c5f926c14f8e28b93e2a473165491c567d8aa259f2b36c6532cd95986099966092e708944b9544184565102ac4c64d2b11590e2f19642a87f045ca1f56238072588aac5c0372b1555ae30293549b7f00dcab548bd9b7e22f2a68c41129a136de2d38db6a80b039ca0253d1833a4f429bec5e526f949ce208927292131eec484538d8c9a4e32294c7090a51515e3009456a7e308949f84c818bfe32029f2c60127c923a611b88e891ab08cc46a520f8c1e483a9c6c03d086d136602584d9271959f6324847f087159ee2e384b8914708b44515679895203cc27d52e580be123497254098e225022b3bc6530caa1ec2b3ac6c506761bcaa8dc6592a3554e62ce9538a8671bf41ba44f3a86613ca57bd66b15ed59ce0d285d4ace301d41cc946aacdf1d54b37446580ce11927b3cf6708fa11dc8d44f679ece11bc7af566f834a149c30085d4acdb19e4323566b8a2e14542828b0aacd3018c10e56678a2e14542878b04accb599481083111ff159961948313211d598e11680eb04395456a8a8317065e454aa8ad51520bd0cd619c833503dd598610a965f8d920c0ab2ec61301de0872b2dc23d0856198c06b49738bc618724b8c97112e6191a543c597150d59662cf85ed20cd595e28f85e520c559561708330aca71a7c323544181be146ca2092b2aca30384286869909e5562601e9588ac9f026c153564d8bbe4acab25c22d01924a7ab24cc5900de2b5ab23c22f0839591634c955cac5b14f42aa85532c5a3b3ab21c19b2c7559062c6931f285a186ab1fc225038958f6115850b291158ee11281c6aaa7554c70f56398d760ba2b1bc32f0636393a6e7c6110c1e17c42f18dce988718443078c270bbe310ab1ad28f1dc158ce2b294a6ac6310dc47a803d1bf158be2848d02ac5b5544764562b8c2658a66598509197d589e9638152ac4b19fcb0448b5916a23dab11c32304a54b2e96587832c4318ec347561f8f764e5ab0ed61d1c9e0ca4746561d862e0c4c729561b9bae142c588561985960a82b0bc6110c1e14bc007889ea56308cc46a92b111d1585616583dcaaef135cabb56138ab6153c77c561183d6182aa6cc02d29b156fe30886132b7d583e2008788ab6f184430995b6ac1b1214adc560b967e163459e56098f061a3ab03c1172c0b078c6ae54f9824614f4a7c553590b208e441282eb0ce254d21a8c351252d580e0f1808cac030d4412d55ff8b2e35a26fdc6110c2638149818dfaabfb18443098ea32606399aafdc3392ad157e641987daabef04acafac04702c1536e01e94daabe7026c15255f18cfe2202af7ce9b24b23af2af6c73b25e957aeaf5830b063a3a32af5ce9f06223a2aaf4cdd50bd6376aa94c53f098a54a2af3c5950b4e2deaaf2c05d2bc700fc92d55e18c1e184c04e84baabbf012c44f52178456485aaeec3492435576e00e800d02b9576615781bf0179575e35c86e2abab0c1c04655d38f065592ae8c30702c1573e276959e846b0f9411a55cd8aca3a8aae5c04125f20582abec1b32af955fe0f3860f2afd57261aa921aab8f30fc0588b12aa93183caa455c58cfe0a9aae1c60f2b831e0430355bf9c964c0c72b55bd8a16396aaddc6c5068e52caaa7c60f2a9e1e1430355b98c2216baab1c6110c26558a9ebc50b01c208ac9eb810eab6f39ac9818ec0ab6b555476455b38c22184c73993031dad555e308860f2aad56c60958302891338342448ed8ab5f39d49818ed8ab5b1e0c75e55ab8cfe1a3aa85c5bb2a1556a61ab921aab4f1b1409583470605543e326950eab4b136caa0460d8c1e139c3c0860caa9f111c10782150c1e4d54aa755a38b3e374aad0c35104ad567e02b865108a152fe02594beab3b1844307852f25e2005c31a92aaab3708a43dd861d2b334c54392559782d608a42cb87b72b2b4d4430e5593874a48a2244c6110c2612223e8c7d1111156462848de4ab1f183c3c084e70c0d122602f848908c956362709354ab17131c21d558988764f6ca8755878c7614d2a88d511111956163078c410bc6379aac1c60f0c26029c34484baab031b1418144d589aa55daabfc7850c1555f63b0860aaaf700540665579820613b454d55778c1e184c25a800d10e555d62818509174d55ce5d08511175d55c63098bab0a122edaab7c25d03d9559e3079566aadb1844307929caad7134421d556982560582593cb270bc617cc5e35567976a178c59155658d8a)))) (q (q (ReplayFast.packedGroup 6 0x5f4e2cb8baaafa33fe40c190a0a4bf00bc92f8252af270904bc957cf8076157495c57cd8d721b7ab4fc6cf2d3d5e5611297949b8f178c6e357c58f7a5f12be5c19926495f26612859f16415f1e098852eaf8b14449c957c38522500abe0c7af2d9d5efe831854520995ef632696ccaf774ffcb7757b982560572990d3210c395ede1bb979d058959660a39658a85f0884a175683ad061ab2bdac4e702395ece0c290249bc337842cb8bb8af631bb43a157af894a13eabd6c5a70b3a5dea415c2ad10555d8e98d976325d55eae105821702395ea62158429092d5e9e3a48199122324443b65177898e45dabd2c5db25b55e8e36a859d0bd64f72bd0d26b28dd09ae02b826aa74317e49d052818f66169c940579f8746169cbb0579d90a621a2bcdc32920bd5e4ebc98026ab331eec37d85952b315a7e09b8532a38f5a7c19291b7238e11cc7b6577985da5de41ed569184561eec28b9690af33082c1c65797a30640b4196915caf2b0664b1d4d758be635d2b45c1a32d160f6abc9c7af025e5b8291dc22924755d76215975caf23454c18890ccaf1f429c89f8319233d0dc60b48370af1b1b14180575d885a5d748e2c0ef09f503ae075806a9ecf3d9c7b491b308e64712bc5c31322795e268b19025063644cabc3c14b17715d7631b975c8133026404b821caf0b04cc1e382fcaf071a0c152578185c24e2abbfc5f119515df6051821caa6f1674a9b577b8b2a2ecabbcc21107150356005801501a95dde0bb973d071d53961ce94e4aeeb1ecc2d385ef0c395b260a385f90f6e167cb6453e78e920fac9f352d38dae1eec96957738bc6066c9224d31873a34c2bb8c68305455dbe0b586fb2e8716841d19742a9cb1ecc11085a1028e1b54a72576d828e31e28fbc7a70f42139c3c442f587fa0bd48fb5325828e4c924f3c59f0b362d424f2c9e713ca191abb5c26129055d6e3db975aaed3194c33545278a4e1b42bb3c6350c761aa2a72c1690dfa53929cfc2f5273d5d961c5838902e649f2bb1c1ab05495d863db81450be65b22b9dc7bb2ebd5b8eb9d96e316bd5d7e0b49350aebb18f435452c183320f94960575b8452167c0a485eb2b295d661149538aeaf19e4347575583460ff417683daaea708f41208388aea34c5439156c98442187446788cd10162044b64818ea5a74b4c30e574f8ca619a2ba6c6790d21594e3519652ae971ecc36a8720ae9317b40a3861b2e8f4d3c0c657458026008406a574382921b64a725741808e0572b9fc42f08561602b9ec241085e1b3c323573b8b3a5b8c5ab573992aa255c3234a0594062814323573785e20e2ab9ac32d21ad5cce18d908ea6a3167c114814726a24c4a393d68f16962d5c0a58b1a8e471c9c3c68722ae631edcb9855378f761b642f495368abf1b6c0a5855eae6317bc30c52d3919e233447c88f10e421e4c969563bac76186ab7ec5872dfa1602b97c09f0549501697385d8914f4f444539404ae5b05245ed567182d259c2b95c22902d25c72b94c6d50dae2de2488c911038921de36b86d518f1207643b881c9aeb35d49bf57278f6e4f82a9bd5370c315c960a38194ae47180c9da5721919621d49f748099012062aa72d4e50e415c7e1e282a2ae3b4d4430d571b85da4942b8cc177071d245e1308916ac7f05141f993f10be6233c466880b102206340fe963e8ee335d43b8571782da15c2b8ad7172e2a3022b8bc145028e35b2b8ac14918795a3eb8a968f17cd5c560a2814719d55c4e0379464a6474c8c30f57118a36142456a570f89ce1a52b86c7bb19a15456a8a90cd1fea0c6c846563ba50658ea798c597199107e60fc8f30ae170fec2028302ae132254a9957078f6e17ac30e57058a3e15c2b81c22d2cb95c0628496ff84525b92b7ec1710a655bee0b493e0adf30bb459640b7816e17c49c756f782d250ca9c7c22507d24e3a2e8c5d70ba206a497353f98f764fe2b7ac169269b05149a645738df615ca9fcc22927f15bce3de8620ade305a40c756ef8f7a18629a6c221269a063a318c6310dc94fe66dd85a727f15bb62cb8ddeadd700f421d56e9a44a05e2b73c6fd073a1c92b72c7bd27255b8e2cf85a71a41359e6b3818eadc304cc10e56df8f7a145479456dd8a125192b6dc1af034e14ca91dc5a70f76064c91d8720adb305dc1c656d7807a094ab6ad4ff104d52162d29484ad9b00f4b6655338ca254ca0b2c16529055b4e8b48f4b08e645cab68c5a71a4d36de0998db6ad9f04c429956cda93e4e32415c03529ae20ac8f74d7d833635f4a1c56cb8a0632ba790c7410cdd07e61218f211e3a0c5c7a341cbad5e175a0e4c14b206506560e481f7039506460ca81f903215b260fe81c4ad8f176430556c59aca142c5724aef95de5b1454a8397152d5b161ce83a315b92bbe57781d5072a2a8a6cbcd9703aa353c1ce8b7e9b2f365c1d18397171d365e6cb839517914abe2ae836b0d764abab61cac90a122b0ab60c06504f55afe5a1859f197d5af63dd9690909f213c47656b5ad6a2f242cf8de8ad7706bc1ef56b980d249f2b5bc0532d093cc67908f3096172c2c2818b04ad3f3cacb4f90b49b2705ac0b48d92ad6b169c2ce8bb6ad671b5ca3456b18dfa54e2b57c1af034a102ab56c0670af211a26dbc3c706052e7e6db8b9ead5708a42d386fd02d21eec31088cf1016219c47c9433031e) (ReplayFast.packedGroup 6 0x20d604896d50c4a188c41a8296adab47bcb6a88270c5620fc14b56d5adaa47baafbcb4317be051463f54458826422a9eec5f3044a4f729e2d44703464b6cafb81ee970317945c0531f8bca51149e2931e91831c142c048b78f1a1e2c28f85710b86230445b58b7876262da352c6a50f6106b60d698beb1ab227c005952eb1a7013c0ae589fb16a627c2eb58d1875e591ac66c1af2792401cc6658cf835e63363ae83dab1971c142d692a6b1931cdc2db58c78c861bbac62c6a308be13fac61c1d102b9627e216989eb183121c21f58bf8352009ac5ec7c30e8562ee116929e95cf13e427d87a715cd4f260d793c8af4f0fb4bd358b9acda1ec2c5bc405083962d63aa87590c8d62ce38a866eb16303bc27f58af8cd65da4c5458ad809e227ac55c65708c5531632b94c4b153195c27f58a7aed213fac52c7ab09ea1622c51c01100460572c50c0490199627e33e8646a98f1234a63589d868655a2a91c7092a45533602194ccb137005c0ae589983ce0cfc0465897801a020ac4ac09d008e0342c49c4df31230274068588f80825412c46c4db0d29622e0f28d5cb1130af416e588780ba546a067c117019d621632b866ab10713940695881825a009ac3fc04f09ae21cac3ec02b00f561ee34c85ed0a12557a47fc7bd0c3d0aa6bb882a9243d20f6130968d051220f447f58798dd2594ac3bc7070f615c4e28d9712b0eb089c03795928cc701a43315873957601c4598587196e601bc56f46638cc6119ac37c07500e62a52c36c6c905fd528e32594a2b0d71384a5e46c78d961b1c3d850b78a8242da868c54521a1093603b813d04991b061a482568d7f1b0435f87b0a5930d3439c92c8838f088c1fa80b1038d22c635d81252c7222c4291586982ae056499c537781ce4ddac33c7a3041e0fe420e4eab9d560872c32c7030e02191ac31c44928a9593e33f964eb0c31f0c1d89858b0bf1a6428686b0b0bb1a64286936eb0b71bec2cc87248ae705ac2cc8572b0b3100cb235857a70249d2c2ac66501ad5b7e03a96deb0a71ef4c29547588aa515238ec7b90a36614c46788d111f2239ca3a871cb0a708ac28d8620b0a3091415d584f84c20ddac26c7050b0d221e1ab825c8bfb221c2fe584b87fa5162c24c46d2bbe3d9ac23c159019607cac22c67d0975610e32f87b0b08359dc333583f913e13a2c1ec23d05b160ee96c82d8a7e74fcc1c758398d361ac4921c8510591053601c825324860532a81d5030d1d60de31e868eb06b1b0c29658338c661a3ac18c46308d2018c90f405f80be021a0aac67b0d1d053e3dc8515272500060aa8001029d60be26b926eb05b195c247866aae6f18cc33d92a90cd1557e3de955e97bb17b45ee52398bba48e2b91c70b2e6d5bde1ce96f6a73f1d749cf53cd8d3a4f32b3ec0312cf90bd63ab82f4adb31d44b9156d18e225b62b5cc6632d7114a60b88528a8af1d64a2b54478802511a42bc41110ad507e208941ea8231464a0856a18f0e1e041b34d279a4e5b44b50582b8f761872ba3d1bf1fca131c8e8520384525d1a88bcfb5222e0ab484e4de1801e005c0444a87a4065dec6f04979b0562a1c4bc582b8b4e16544b8577b8b4e5deac14cb570b4a3412c13cb570b2e346ac12ccf104c23372c11c58d0b3e2d62c10c6472e72165c4fc4d0b9a1614246895777aeee491a9b8c5150a1e14146e1428da6e20a32c0fcfdd2396131c8d9581d8ca61aa2c0dc455281142068f893310aa614e48324fd58a9a152c8db4fa5a5b213a2463c7a70f56162410885d4910f231c4434f9f898a3f527c7c0a50b9a06c27c4cf991f3e42041578f890a8a3e3a7cfc2b105563e7c2a28fa4b0130ab488f54f38c9a00f4a79507db012317a7bfcf7f055e41b27ccd07d05560ac47cc4ff79fee5f9ebf38ffc9fef15142ae8ff6b03319242195807807600f47fa426d80ae09b2bedc649007615749a186e6ad975b2c2889806afb35f6cbec56ef8f7a481cb77581781ce49ca32ec65d04ed5bb6b768bb70b1a2efab76c59f2dd9605687a8f55050242aa798c5a71e61604e1c68304b0230bb498d4ded8f7a37b2c07d203301b2cf42d38cc0b017131cb66562fac5e3422b65d6cb196d60262848c56b00f1424653580584c25edac01c2292e39535604a94d4b00314f42a791e0afff15542a6853b20c53d0e7a186530cd20ec4bea4beb876e2faa83ed07d055e3e0a7c8c2b105563e42890cfc521560ab48904f0185563c02840d08720fa151484057fd8a122fc25eec5dd17b93d0e7a197f8aff7155c95c57f9846210149744f438e825d3a78fc2af1e3d3c2e78582ad1e855fde1568f0eafeb37242848dbca84f543c326803d284d5fce81390350a8a40babf8c1230a8e4c12bf7d50f27b64e32bdcc3672f720d7abf6c54525715fae32e927cafd31974169927ca30f00c495c4f719ee215742a391869ee345c42a4916a9ec73d8c78b8f190a8a3c727b1cf630aba151c7b84f639ec615247ae57e78a8e434abebc2812fad09960078264afcb1ae4372489b913612827f9d0b71fe6152485e563b8be20894b1d57e39e9a428414090eaafc314544ff57df9ed243241409102afbb5f7479ad7df1e6a3caabefc283050a41cabeed0e7213a0a047a552718d3e49c48e24f3584fe3cd2bedc5a30b4a2d12beccca50b3a327abebc05324bd5f563d087ab2f61)) (q (ReplayFast.packedGroup 6 0x38aa339c087258a39822b3d5470239122623680871cc24c640288ecc84d308dc04887c484cf04f41838421010e3984c5f82671df61924c6b924d110622344448859100a237c0a881530dc606e475e833d06923a6c756839d2c71099ec5f8307010e39841a283571d363af411c81b902a61ff43e284892a8e383209ec0871cc2099c77d835b2aa2041672385471de502f6043926d1cc10146028889e811f184430984873155021e0438ecd297e023a043c08f010e03fc7764087817a3834a1f864d011e021c47a96cd111a0a0414288311cea3ab4a878659060e49e477d832f06560c64af78e4681ff183c30984bd097e4a3c77140bd811e183c05e94cf1dc502f698c8eed0c265a24a9a8ed8811f021c6fa860f0c2638ac01a813d1c1a5a2476c88251d9a1934134808f08da125421c8eed1dee223426687ef080203ec08280ff10be3b8c274809309da2c0c05e889b1b82159c2b486730cea066c30b932890bf38ac01a8087027a38340478eed104a3b34266864d04d211b421c888d0fde100407d86130c1e6114327c015312d100605d94d701263a1cac18ee2811f38ac01a8087104a3b3409e8e0d04d2184cb448ed90c9a3b34715860f0c263bb498c84cd0c9e10e4446984508021fbc04748258c2604f470680872d123b6424995771dda193e771861309da340c28a8d168803184c07d8af684d3099c77d95511de614e477b84953191099e2ae85452c56391a09ece2b04ce3bec1348ee3027a55dc766413dab063a1c048864b006a021ca1f813d0802110e52188f484d3099c77d864b1c5600d404386110c26024c22182811cea4c0c32c8ed90c9e3b34a1f84c704d1193e0368e2b043618441078613027a19ac2488eed023a3bdc2768b090b1a2c1a221c093084a122401a8087046647bc3278827105e3b343e287e30fda62fc723813d00f602ec23684bd0885099e24482668c9f021c326943f30151226308861300a60154ad742679c56099c2008ee309863bb2200c4bd2a81099e71587a9042a193c77195831d0e02442448ecd2aa23bcc2138267023e62fc09284011c8d193e7158087084a024c2448ecd04ce62fc32744019d36013cad386c5068e058c1ee84010de9099e01a808704661f343f582668c9f01b4715821b041e184c723804f113e121c776811d1db2040c2768ad4891300d4043864d287e09a647a888d0fde099e05d813d82063bb2043c087091238aa043c13d289a0af4a838ee32b163834a7588251d9a193401e8087059639d4776828100a612fc42f88f51106223441987e504d2099c03e864f072a49e4756413daa0e3b8cac58e0d29d62094766864d007a108411986110c263a1c15582ad012a19dc75e8e2b1dda12fc44d88f509da220c4468ed90fca4c0c73a88ef00a6217cb42807d0f8a0c1c07d813d2162391aa83c0872b063a1c15695ad2a0e38aaac5c6132b165a2476c558ba9d62094766860f091238ac77694cf1dc654d625f84ed271a220c3e3888f2b3e39d432c805d24fa53541658e86a9d7209498c8ecca87f11b4308861308e662ac76c53198c263bb4237847d1db25a2470644898912021a412c087297e38ac244c2ad05623a1cb128ebc810f3bec2448e8705560ab475e8e2b010e0c1c19783191c8e496474d40879d0e183ca678ee30cee02547768efb0c22184c4128e7526063b642769319007e045c02e808708da226c2498ecc913712fc44d938ca6333bb430794cf1dc613b432582431c1a11dca5f8ecd097e226cb1848259d0e183ca678ee30cee10947768efb31ae192c11988ef10be3b34aef84931c1a00bc1298827104a193ca75485f8c22184c25f94f308da11bc23e8ed92a7e3832244cefb31ae192cac18ee331b250fc197885f1c56024c33f84891d9a1574ac5888911be1b9448ec7610d1d122633f832f007262fcc6b864b04661224413825311de39d4481d525002a546a477c27f11dd1226ac18ee3084a21643e2891d120639d402b8053091124761da83c505d63a6a42fcefb287e0cbcc5f98d92b063b8c21298d70c96026c42f98db1d36247442c953505d6193ca7583b52c3239d248ec32f0072192c4138253123a63744408e74923b192c1978039104e094c3fe98db317e08643d6863331ba39d416593bb04ee38341c5891d1dee1d042489318b1bb0a042228e0cb1b7026c19780392b063b8c21298d70c9608ccab683c51de60a9c15086710c660b2c73a94eb104a1ff4413924b04a606cc14098daa9d7184430986511db2121c231485f81366364766885f1d360f14ae2485fa87e3becc5f98d710bd23be2098eac90bf157419780390c9657141da82eb10be216444588ef249a10e437286e3097a11b43b0871529d619b2b15d5551de550fe77d864b31b2391c33f8691287e1a3c3b09583047e635c3d487ad09d210a4aaa89131de63bdc29d962b048a5f9447788ad31ba3a6c36881250c8e148c32b85651db163761e2833f2b62240c31a8e750cd60a042498e0cac5719fc34895830c9650fc27495551de6244c77b853b2c563bb2a1fc4bd0cfe026c0f1888109ca50fc6ae8eed1cea3b3470680fb00a60a0423e9684b1b750fc70658d98f521e8c3c495aaab5b0aacad658bf82460484c5f58d78d761ae4c5fce9b2ada3bcab6ac51111fd1dc63db8770a03f5b548118545203d5b562ae854722a9) (q (ReplayFast.packedGroup 6 0x1dd610287c1167a2d5c11880bd107262dc1d78707011a2de4974824507f6215c47682570ee923b615082a3003a2c223bace4d1fd641e4c3b83270eea421a42bc0bd16460fec5cb8199167a2d5c5bc824507de023438383af16d225b44b797710ca6095cbb28feb20f20b7c19383bf210e21ecc3c885328062eaa427c455238920e65dc8205167a2edc3dc8b690d362d5c11880bd164620e497483ab16f20fbc15b4839967a1ee45b4869b16ae0f8420282c596f20ade1228289856a213c3564205976e0adc5dd8b570f822e241188205316e2de459e8393048a23b442b879710da09841628839051123b63e08231316e2de416f82e1172e0fec975931b01460b6ca254857856e2eec1028b3d17121f0411898b716f20e4c42b886d85b62da242bc69b04c23a6c162420597721ee41024531817a17cc59142b7976e1ed4102cb89167a0b6c5b482611dc502f65db80bd1d5a2e8a05ec53117720814209986116f20adc5dd822f017a2eac43688ed153a146ca12822b0156215a476c0bd175614c45dc8205075e2e2459e82b717761ed416d8b6904c2039c284983890db02f45d58531177208141d78b89167a0adc5dd87b50bb614244368a9d05b62da4471c0e7283d02f62988bb9040a0ebc5c48b3d082661845bc82b7177602f42ed886d153a0b6cb258b5716d24a5c1f8824504c241c4c19827690db14c45dc82b7177661845bc8b5707e2358205ec531177208142099861056e2eec11780bd153a146c59e8b790456215c12e8b5707e209148534857a5b607c45cb81a507ce51b45da40bd8c260324b2580ef017a07ca102c2b717761ed42988bb90f8608bc4b6896f083a0f841fc8b57172e215c5b48ead05221a6c9bc8ba3040a55c428d85db153a03242f08509176a2eac0d294872c9603bc0f694511add215e15b8bbb0a622ee43e1822f083a0fe45cb8749081a0b6c54e851b07c21ed41158d610bde17842ed8ba3176a069438f80ab03da215c5d5869930be5b9447088e30b16236447886f90ed21b4c3a14857834a183c35380f927ca129410e94510eaa174c280857d25cd1c7ea1293b3175514c615b8bbb045e2d5c8b3840310da2e5c1f5853105b62a745db871f30b21e746b085ef0bc2176c5d18bb5034a4f940f88bab01565092298c86d172e2d5c5b48291056e2eec1f5916708061ecc117896d12de3ab45d1885717120eacc2c87a1176e42c434d9379153a081428485150192176c5d585311735215e4368b9716ae2da414882b717761d243d986fd176e215c1308b3c90db459c2018b57056e2eec3d9822f03461c7cc2c879d28b25d545db828f17121bf44368b691d5a42c45d18a9d29322cf43008261176a1d1c42b486da2ce1c7cc2c8bb70f3a5d545c4840323f20b7ca2c822f30ce0b6c1668a9d167a516c28d839b02ce1abca19879b90da23b23b1c51b28011c7e8b38bb7056e2eec1d58b890dfa0e443d98ebd05b62a7428d86af11ca23ac47388f911a61c7cb4686fd081e1ecc38a977b173e4acca3a876317561a643cd516796ae0adc5dd8b792e521c5437b9167167a09141d082572149459e5ab82b717762de41f897290e2a1bdc59e82450826095c8574ebd976e0e4415b8bbb0f662da434d8b3d04c23af492186aca1631a6c06f851b04564de498592b70c3e2e5c05597a49de71f0cc684ebd8dfa0984100837710d2239c5db869b0d593ab615b84bd0d290ade117840725d23af45bc82b7153a0b6c5ab8b69167a2edc779869b1d5a2e8c8588b97278a176c3de85111bda1ac40fd93ad11c142c634d824507c60ad44238849250e21d447182c703fe0f0c3c586ac9d5b2cf45ab824516d21814064949925be47fc0f982151d9a4a8c75642b7976e2d5c75e8b79045e101c15b8ba30c0a4f145cb83e3167a091428d92e9216202ac0f992a3214d0ade59e8ebd16f22d5c122851b045e101c05a90b1172e503c9e2828f0bb60adc426822b0f7a508a858c24507c60aec42488e30d5d3bee0d296d90c0607bc0f88ef789be6252779c28f0522503c5cb4eed81f21b1cb674ebd880e08bc97483910f820eacc308b891772103c37e8ebd05b62a745db851b04565a44acc8b9b17663bb4a3a8baa9ddb1ee434c96450d66176c47288e111f2236438f87450da61e2275ecb69045e101c9748ebd172e2d5c14883ab17122cf4130986117722edc3dc8ee38d360b149438ed991c21ab2766c2a1013e5df275ec753281e5134b454eada81e2e5c1f1829120f53a6ebce83729d0f0eacb684e758f4e1ebc3d0967724f139861cf806f044e051498b934a9c8f16943104e2bb0a6146c9034e0d8f7a614c28d92b69beb088c9ef4d039ee25fca584c6330c760c0cbb24b03ad3e51ba56ac6350cd1290eb74821c91df23bc7d88fb5097e3eca477c8ef22d2130c8b348ef899a45da44fd84509d1217eb4f948106bd209631986688ceb13b444d46738c6e19a2244c6390cd1100611f983c85df491c9054267a8125ae4b68413d82de5b84082c707071503fe1778386817b489426940ad984a17cc6e640879dda021c73086731d9a03fc05e8e2b006e12247068103020a223440287ef0802096412b804d060e04f472398bf04ce02b40a94489810e551c73041058ce63b3405e8e2b006e03fc0438e61091223d421a8649027a3becaa8935d020903fe77684cd01fe) (ReplayFast.packedGroup 6 0x4f4e2f685dd12464f0c4a146458c8a4f4a545c7bb0f7a2a2a322c645278a60dab1cc025002605829e2c22f080e4ba2322c22f004a008431e86370026104cc1b8673075e618432293c502c20a9c0f981ef24f2034410991f705b14f4e0108013019a4f4a780c50b0a3629d277fcf051e023bfab18c7b930e9424686c9091061e428ab15c42d085e54aaad6c6992dc926562f985eb133902164ce80851329478e2d685a38e0a5cfa0a7c5a3029d3dbe353842b085a03e42804f618422082c0f74f5d841a0b6278dd1dd237e15148f14f19885210bc8ee91bf0a8e419a042c94f08da006c2148013124602140388f191eba3d842a38f1a9ebb150c29f8f169e3310a42178f191ede15647ae53c3834a4f0a50cc99d14324f4e214842d09d218f4348530ba8524f4ca014a19ab5a084cb15893f143208ac055842b085a29fc3de851b09f629b434c930aac5718f40648690943310ac21680df01c22862b0cc5a70b2e5864540870514f158662c585972e7e29e2911c0f9244556b6ad68a3930c219ca50cca6d24462862af7c7c10f1156be195908eab5b0c1c012801302c208bc0f7558ba076410c2dd903eaaeb5604935813302bd55ce1d7870707160e2410c81732fd21ec24b9c199044a1eec2ca8973119e232c46688f910ea204493481c5061a0c6ca345535833e055c0f7551d8d9614b2a83c22f080607baa75c5111bd9537e114928128e65bdaa6dd183219a0c748cf54d1a9a20cac43654d1a9a23ff418a8feca9a30c4c19690928b971ec42e5890ca9971df43bb87b0a93f142464e5487a366476c2ae905a98fb177c63e45c5898e1712a40c5df0be217a461d53b98be608949dc547f814a12eaa28c5ef0bd2330aa20c6790cf61ec2a1fc3f32f3d4bae32692eaa873116c3889776a80f1b6c2cf9406a86741a47fc83192041508e192831d2349501e2f58770a8031674c0653dfae2a2ca40a58b7ea563476c82d91cb21924ac489452dfa5be2d0a9d6c2c51ff10bbe27e82eea7235a1c56c53838a1632da9adcd7d026f04dc9235343a172433c2a38ff8a63305c48bb53178dd2191a975c03d293e10e296fccd1074631fa93dc5a716b934de1ca8d36a32b4d6c8ca90370aa241128cac5530aaa4652921d04f0a9a4132903c68707b547e60f38162a3df4d0c37251778e0a16128b3c4df24f502ee04980ba812f025c90f50b1a33612fc8cb5087a10e12fc2638fdca10f472c2668fd69fd71934a6d4f57806e024405d87e70fde20fc44682970c4a10da771c7810d192ebe2858bae9d7b49ac9284899a9a22152241c5152de6233c44c84829d5b1ef428a85a530ad120e28a84829d373a6c7568ab900ea2a4a756c07300e22cba74dcc5315a201bc5a84d7d8e225c625dac5c72d3d2e5e22a98b096d30b84a18947f271525b60c494de8d13014c34442ef85de4c0a344c2832995029e053868905492436363853291db171c299488186320cac197901890db21b418b8329228921b682283112045206e0b4881b2ded21962f38d7c90af5e8492842a9854203cc15448498c761bd2401c1ef088e07aa3bac611280d1c7e364830489e3126c3a5819d27a20adc46181fb115213c21dfc199077d14c635c812310050f1e1e3830484ab192c12a437380826202088c2cb2a3a2202085c10b03f6044217bd5752ae50b16162855b0a9e435a162d0d90aaa435215dc21107b50ade30f942d0b8908163c983c0817b081454e8bb70ec62edc15b82bb1746081454e8b57017a2c8c05885e30e3e2ed215bc2bb1746081454e8bb716ae02f459193cb17760adc0588b691bea51045cb85db0bc60fec9c88bb48577081454e8bb7017a2c8c2f88762856f081454e851b176d0a1e1418724840b2d5c16d82871772081414780bd16462da41488b97058a23cc5db8bb50f721a6c15d82f7177614c41fa82b728710bde5db869b050e2ee43dc8205051e08c4c08931b25d22e2416f8391167a098437e83731eae21a215dc2c5040a2da41488b97050e0a3c118896d12de0aec96e931b042a4ba43a987c107660bdc1be98b8858b08145b48291172e0fec15dc287051360cc3344287840a08c43e1828705b60ec45b4841d16ae0a441fb8b96850f0b6c59e8b79050e2eec5ab8245017a2c8c1f78205051e08c45b48291172e0fec96e931b25d2069c1d78301171218d4130827704ae41c2143cb57176e2cf45bc8245017a2c8c1f9823105120e441d78b89057621b4130828685771ed45bc80bd16460fcc2988205051e4dfca1c8b97176a104c4794289967a1ed45bc8245017a2c8c1f985310ec21f0c102828f0462107420582db16d20a245c4839304c20a1c3b694390f261d145da96af07be0b7c932837327922194434884910a64e0c9bb8ba3094a2eaa143c90b120a243441d928710960a1c9bb82bb00da2eac055929e851308c43e182db16d21a6c3b080bd083a102c3da8b2316f20fcc2988205051e0a2415bcf5712190a2638387b50ec225b44b7876d28721d145da96af24ce0f7c17b966c840b1dd45dd853105b62da410283e116ae2cf45db87b50d364f545cb83f7058908165ab82db16d22edc34d877517761ed42988205046202f459183f527aa2e5c15b841d0f862ee459e82250d5a0a24475824511a62de4c15971b2ef50ade1d58b79056e2cf23bac2db0ee920e671796371cc5))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc4b84a5b8b1a58644b749718b3e25c251ac2b1284d28c634d8a7494331c1c3a14a01a14a44741568fba93fb10442788a0a93df033c4f782b105563e824f7d335019e3e2c157908293d708543d84263807a1934131444d885210bc2268f190a8615648dc49db8f0e1a3a226c429085a10bc825905520c2419c2dd853f0899098e26282632a1524ae32696d690b71c1c1c44125824a0edc175885b2599033e99a80ce920f068c1eb40cf819e11b4a16801b00260222226ca7b2c564f0c4ca8a82883f471453640cf885210b420f80cf089a241c4ed91be920f4f0c2ef89fc889b24ac4ef89eb019e0794226892b0c82241ca598520920f27ac06781e9120e107a4f5c41f085210b44c2d087303e46b42618fce819f033c49589ea8a430cac1949068819f107c4958641085210b406794b30a41033e25e942d0042004c0674907885210b485891908a435d1cb6691ad09923f3a20fc41f1256148420386410dea009400981611309148620f83e1089a24ac32080250026058c48386f51e0228e44ce8521072225bc32086f51e022a0cbb08a3893d7004c01281631309241e4958013004a058c48389859e0227da483c783083d14863208025085210b42908325061645648e991c106064e341da83c51106564c89845218c820094214842d11aa45b4181938d076a0f14441883f0a41235689c8319231114868bc92cd2231107e226892b0852107c8c8938d111a20c429088d5120e10bc8d084292322009400981632082151c4fb4907885e468421491910c8206cc37a8605234614fc50c48d5804a004c8d288d502c24102290c429232210bc8d08521234a151453245218c821bd421791a1085a465c3c091a32c5647ca20fc44d1256107c29089df06560ca4483832906561904012801302c61bd48344907804a004c0b1878120d1208e3db97728fab24bc322ca071469148649589df083e113449580210c7a10b4188832913d614849c68883107e261432283e514b613c44fe82a50bc64744966912e8a4310a400991491082412a20fc44d125600942148013085a148420f91ad271a2234418950f0652058482a4521804a10a4009842f23724e3444688312a1e0ca40b09060883f11344958641004a004c3ea841f1462181451c86f502c23c0220fc2330c82009420f8429085610b4217831d06560ca448396392096599481890510c9a4e3418183011106222c9e4946f06f21f1c5348a6720121484328959f093a208a483c641004a004c30286f502c241a23ead3c30faa16ec4fe47d5a85a006c2148013237e4e3444688312a1e0c44194915720ce241c97e949913d51136010863d089a420c27882a4889b27bc21590c1085e433c21690c3085242e44958641004a107c11b80950cee1f5442292cd076a0c0c84783b72156280422692f721aa47e49a1444d824a10d4441888f115a1f14250844d294d280621490b9285a008401b803b1f16581c7fc47d5885a430c33b8095085643043ea84a109da43224f7c42d218610a485c84bf2191276e8ec84bf23a124ae8d48307085610b48e790c32182432427689ef1ede281c4ed892b1c1a28028e7c021002610b421794272a1e20bc445938d097a473c84380d12e8a281c4f7850323b247540f2854720b546a6214842d235a10ac8d491b309da27bc7b78a0705b920d601a8834ad9b13142688fd6ab2720fc96642bb85da0e241c387a5057550b6bd49686a3f3009400991f8a7ab0c6495c51cf885a10bc262853f239d4a6e94d807ca71f1e943ce8742a6fb1efcbd8508189e20b72782c5bb094509ae328826a9e0310a421793312382354e834854723bd2a2e2398fd2881f103c2088a0e914f177c4534a8994b6008421486050192227a52dc5ff2c55281e215842d238927062c59080935b08ac086494b87d64f524a1c5f3044a1edc2c6937d285a1872322c3f307de281a30fc6990a1237b2278c2db0c8a187c4a184f09293220443649438c7a1a44302983689e313c42ed8f6f1332269428692b311a21fdc4a1894e927b1ee449e49439ede26640708227021e01bc4c0493d81c2617249cc94f080e3bcc4b1493580de089c3d995928c3f187cc1b47f382d6165c9f0461f8c8a13c42ed893904463dbc49a82231ede10b421780b1127a29d4a148f010fe61fdc40888d1271e187c52d8a8b27920ec45448a4107de590a49ec0b11ede24f44a189c0927b02c47b7893d00de25ac4a1d429242a4aca49ec0b1242d24e60d98021002603343e084f10bb63dbc3c3841d04124bf41118935016224e41f783e9127a4acc90b88d10fee50a44b5806f138124f64bb89d31482296c03796f91e060e64529493981624e14782897700de274a49acf010c8218f431b89ef14025ce44d680e11aa64aca278c9470bb613c44918f6f127a142434c955e9263082420e44f19ede24f42ed8641004a0084009842d085e08bcb668931081e13c44a487bb0dfa251c34c85092d9e232c46c87451272546449a894307f2068c3a383db12960c0430293c501a25a2ab67d6a5124124e6216842f0e8a1d2ca8c894289e3176cb6698610c8200941808f6f127a10b44a386990f7a1424c1b8605288e5b6449c893509e2250ab66c63d2d9a25241d793c50d1d5b36215842f28de25047b7893d0b2a251c34c85092ddd5abe490892326a224fab43c6370cd5) (ReplayFast.packedGroup 6 0x28e40b0816b26a2340c4c693c50de907e631b866b03f213c4999842d045224843de801b0ce6168c41489370a12146c4a0816b28d6202c467861d0c7a61844ca96af140e5fe453b463d883e1f520fcc42d12421ef4010841f003619cc2d183b1075e28acb7d81f90a12191230cc92f004110b620f895f12422a0c33985a3085a3c042849861129e0894b72442d9242168c437442b8c9210e2010c0210c7a10ac15390810c7a1a44c1b85a3266a50b4214842d022e27bc2748787224110aec1b85a3266a50b4010863d09e20a9416e83fb022e2a0220fc41f1242168c21587bd0d3a08944a789270c32176c9e189750bba25ba493c42b0d3a08940fd841f0ce62484278895b12a6232c468928711ce49cc48c893912f91a7621589210b46107c3de8a83272510ae20f89210b4613c411487bd085605a40b58a0f272510ae11485a3083e2484b7988cf1016249c2d18921083e08a4b7988d111ce10ac21691c50d3a1aca49bc921003619cc2d187bd2df64f840b3816b14a20ebc15d441f92ce25ac49089370a3620a449f8947083d259e490850912d610ac21691c514be20a420f8a6d0bb617744b38a7092d71454490441f924210ac21685090a363c044a0896b083e24fa4a0ca6f140e25024b5c9210f7a006c2d1822902d60524aca493792f624da4b3c42f085a58ac9e1842b15ce4f2418389210c82009400981630dea259c2848a6d13324d8453b49678c820c1c37a8013004a058c181921b2a29258e11589578a364fd24a1c7bd1f7507e6009921b0ce6190401283af0e760c0497e81f892435a1c4908a530b4620a44e9894300362a144bb86ff02da51ac27888071446218cc2749478bb64f4a4a1c5a300da248400d86732d0e20a44e98943140e29d44bb8a7f1b2608a44a38a6b0a0617a4b8e8149028e2904c3089a4928f25dc2d1942d0ce608a441489211b2629fc503801b004a10a4009842f0e6e1d047b88d03031e05744058a89119e5c1c546494392ee01bc4a3492f8e8219ca0fcc0250852004c21781611ec607e451c49278036168c0c9818f02922714037893e924319cc1d7892092471cdc33949218ce61f0c27887070c82009431b93332eca0aec105841d2e1660da488c6ff143924062f692c0889b0364280401b889a006c2d1892112ee21bec29851b0f7a234495b88e712b63dbc9b3896a889b006c1c88673089a281c4a9896b12c60e4c278895f12b61f0c118841d2ff225dc1fb895712fa1424437444d80360e443398641004a13c422693330f8608c420e82bb12ee5c2c4ab895b043225f4503975d12d661dc28483c910df4de44b3444d8ce61c1c31b89008037006c1c886730c82009431b886f06061134383890189e25d92437d08107225fe4c1b4829a3c619ca226c44d136a0e544dc444d873e0e64515440f90de20a213ec7a70f11006e1c8867309e21f0c13e841d04621134207801b124e037c4d8440f8ce61f0c20e820b26660aea00dc44d072213c48a486730f86021400d899d081e293c0b4842f085a4f244eb85a31046273a226c39109e219cc3e18085003609f420e820b07324ccc52782bb8e0e0e3213ec3910ce61f0c042801b133a10bc21693c90722452433987c3010a006c1fb827d07c2088415d839f028a113233ac7b70c3911364eb89cf13a6179c3a3819b0f6a244215dc221085e10b49e4842b28de19cc38383f722921f0c2788637148e28f450589fd13be28ec2f3819b02d60aec49793332eca0e341e482192eba61da15dc0df2782071a13eca4f07320e544da408587f2591a00dc391229219cc217842d2792168c01284290026057400d90b10c161134042814720c641342a28737260d02162d18025002605748a4842f085a4f241fb860b089a19cc3e1841d0462087c27889a91312268404289232e0e16b446788cb133e22e4943851f02d615c43cb86ff1202264412f82ba80370e448a484f1085e10b49e4842b003651bc13e8149073e0094009815d0c821bd4010863d054a486c4eb8429085610b421786db209e415c8329053202a5f9c82a8677012a414433a427d948e263451e89431475006e320839122921bd4012801302ba13c400d84290c6e10bc180827d200629541ca836b131a407c0a3901a94ab190401283010722452437a801302ba29544c88a2b0db6051c811830b24363ff28a4c6730f8613c4010863d0ea60fec20e8209054a0f7288ec3912789433e5038a6ca16317742f689a0a10f00c494d4085804a004c0ae8084942b1bf450a5009a2f63ee2518c7a50f1128561ce97588d3b1a745188a149f7b3ef42628fc09f233f348048fda9eff3e447bf4a1d8a3e5c5a507c6990d3628747b78a0e914f140c453469d8d321a7451150618a361ac282ad05f0a8a411a828c54508de417a804c5451fc13f3e1cd96909f7708a4b4d4a618a1256b249bc9370a3629824b9c3e50bc625ca78cd34f30553c064908a0712d52a0e34d869912b63dbc4b5490787f2241a540c9ef224129ee1568fb694f30e7c1d281d494d308a4bba4a4b87da4cb250ec42b085e292ca378a6e941f10ac2178a0f28de2872533c20907b929963ce841c91bb1a7446e4a5b87265daa4bdc42b085a14248e28a5e92e31af40924885910a10d22d1ca5b12e229942c585a30b3e16744bd4a6592de169c2c585a3150125c653c86410c7a)) (q (ReplayFast.packedGroup 6 0x10043b797f9075625344d3839112fe263c49bc26102d21bf4bdb4931801208f411f90db12fe0984483898e90a31a6c3de92b510a24182496c3192249179e2f3943a925309844d549278ede122248fc241047a247a483c23b047a18e411f90db20f609fc4839112924b082c20e490984c22422491c22f28352486c448008923f0ebc42d4907875e19a2436c28320e91dbec30824104760ec4c51835c880310043b789e307de264a3b7c3e307ca260a200c9dd145a0fa44c542e7848208f46be86430c7e18e442d8978801300241738401052a26fc28489d088030b9c004840105b62492200c2e700121dbc14a89bf135610044e8476f85ce002414a823b047e26fc07089ab13a21ef434c88090ede101c88f90a7055a50923b7c9ab264e25fa200d42507b308ec11f82af056241fa1b7c3bd06da0dbc99443878bda27ca173c009052a18e41c3840107b221b4173876f091249e41d883af120e247c4968a3312ba1ef40708699261250aa48fc24104760914853908d062a4332483c0190022020c120892913c627744f0895505c201bc7a2476f803208ec11e80110edd21b61c3840107b2104c43643d980120a5428d83d890db002414a823b047a5f74036886d125227b445ac0e10d3222063de822b26dd21b6120823b1012101c202878310da091484690cd061e4272436c009052a262c4968a3301625092404c63f0d1d10060048387052a006411d823d00222514539850b0802104c3b7c0832fb910064ff89450c720b9c52c840113461dbc1f1886d147d1dbe00c823b047a004485390f30502020c7a94401803e00440d980b107d203347e143d98a1224ea1c3c2db00110b9e120823f07ae0f6410987a708010b9631f8690852b03e43538400852760247e1420580de0642012c7510f1100264ec89af12b20a4c50688b5040a0094508891f004608ec11f839909120a544908009141261844c382e511025d0450042e5852628344ac839905ca61844c38405144e05a40128a11047a0d6450b81470bf23ffc140876e85cb61844c38959040a08ec8528359124e3fba14ac489116a0ec44838a088013090411d823d047e425489991130012438a149c293075e1222149c959048208f46be8a1b02d622d40128a11004608ec11f801110b60e241c38a250df21e7c3d5820b042e166420e8293144e4f14202898702b628244ec8199028a0e8c7f7934d055a4032149ca25116a08140128a110e921ecc510829312b20094508840d1216241445c88d90ae61a64224880885271ed43b44009852a0a4c17382e50492091c004492185c2248245ac0251422248c45a8a08924f051c50b4923924e0f840128a11048208ec4918a0906be0d744978a2707da261cc3098c6925f4f14c514923804a28441f283e7130e4f145134205848208ec369820507c2248c8f6835f1411248e4918a09124f0ec42444923840a009450888b587c62762102c8b51412081451386d7144a248c48389d8924722d45048205144e1b5c51280251422090411e885b141a0b844ec89af1243090411d8393048a4222483c9af048a0094508824104760ebc50682e12889081645a8a09040a261c0128a11048208ec20389af091227647798245141a0b8484548b5840a261c31c886db0c219a2404c4ff142508162448809144e1b4c4368a09040a05144ac4205942e1b4c4048a2710da0094508819912b2081411085ed0389081640788751026219c5048025142206640d98023002225640ad888107220ebc506816905c208141ba486d848208ec1d8840506bd20260d9880910da285a440c241047608f442d8363141a28241ca82e1028a405a436c6d3048208ec36d98a314120ec41b14809944a1b5450b476f844220245254025848208fc4838987004a0fdc1eb820907b21e7420e8959047a08443d2838f141a22d451383b1144a539450b4025848208fc48389870c862824012931b07ae289c1048213042a0fcc3b788810dea090411d886d215d220600892308edf261c50483f30482008c11d801112b2056c0a288811fe100965048241047e241c4c38025143e066c1f083fb144e179c3a389592876205c4878a271412285c36d876e804b06bc01248b5848208fc1ff931a90df1a8416c48298452167c31047d58b4e4b4a3b6c407045e068c96d944d25b91cd61d598588e571e943cf83f712620f6a390c1470292301234ec7bb2d1919ce37e81691016219c47c818f2dee1c8409c947c857306743a583c30572212c43d46458c9a11f4beb40038d76000c371464187b60f5c34395f28c7b616c45a85728c6f1cac39a87b08c33079404e93c68b47146c57144f18a361444569442da66247c44e08d5288533d9c216842908f611c47b2442f8632528a216c4291eb211d47ad442988f2120423f91a6883f154429d91ba83f315342a585372379033e7e1919d037640f2012c241047e1d741ef40218be61db200dc6b503d5004e01089f70ce6006c0128429002610bc0fc83b130c2057468185a30042248c06741f98042107c4ef4021883e248400d8673085a1ef4b438829004226d44e689c530c205ac9a88980804313c49998619004219cc0fc806d085a4cd4490801b004a10a4009842f00de18dcc30815d0e6e340cbee893f0a12433a31bc6192d0e20a449087bd085a107c00d8641004a10a4009842f1476) (q (ReplayFast.packedGroup 6 0x5a6231ccd27048a10beaf381d4870f136c25942498d7610ba011c02300220582123c4a506dd056e49f815a838b122c335415b8492056c4ee8393048e00643218241047a104c0e290dd05c20c644f190ef07f61bd2124c15b070d091e0ad823d0482002413089e11272216c24441c5801208ec11e8261072641ba0adc0090032190c1208023047618fc11e8639002224fc49c89330b161a3cb0487870cd619a43b084070f7e0fec3a1846d0e2a216c0ad89410e0a24dc130893125ce1114799906f1ffe43bc8748245048e09240c281c50a6124ce49f8939047a090431c866910b61c54335846d00320024011863f00221a3cb048761080e0fec0ad894104c224cc498849121d52506004823b047e28a44b08a49048a0e7c148907892630024120823d04c224cc86e8fff21de24c487283172fb524c6004823b047a08fc837906d052224c249fc0190c7e24ee202868e9273104c00c4937926625841cf8a2892670e641c9895c926329241cc8964925f175444f4929806e10d240dc22510351dbe2cf876e92030894480441f8a9a107a131c53f04c5249e37e8fce922f0f84a6849078f8655ca471c2291c8d236e1148eac8587190c16143c782660f1a12ac03504a921fe3e198b681ff05bc07f485589ae52e2428c013057a002499c483d844a4c8a40dc7b71ae91dbe110974888030894b1f43fd872a5bd21ecd27131610ef611093a086db0ff4b45435d87e65d8217cc6992e010b9628b93d885871c2c17c41c58aaa6002073c221250102261d196aa8033022400c8009048208f411f80e7038a0a4486d910d04c20b8449389b2838b039c04480190012090411e89ab04c2437c170892713b9039e0e280e71de61222073c0890032002411d8639047e27844db829120f6091449f40899012090411f931b003218e44dd8907122e278a00cc921038a006406480e710120ef4120823f26360db41f1892706b9006649081c51012006400882c305ca1814a4c80890d690b0e31f8691038a2024490801f0c0a52640d286b50586124c44f42c3838a2024302823d01ce08fc11d8f7f00124f1420082610586071449088090c0a52640d281f301ce090411f931b0c86008c11d8a4907c628a47a1835306de14cc1ec8a4c8803071449088090c0a52640d281f301ce090411f931b0c86008c11d89bb07c626cc7a1835306de14cc4e183d989ae3e22161c8090f8207140f9802300221cd40b040e7924207141ec89e90586032407342c3877a190c31f86392fc22792073c921038a20241ec89e90c0a526435a806d03e604e48ff81970012104432182410c7e08f431c89ab12aa08a41618d7d13c209841cc8169031650f440380e710c627b46dd98cb14090b0e00989551242071440483d913d21814a4c86b500da190c31f863913f2608416143d9877a14444ff42c382d607144048229048208fc98d89e312420024208823d0c0a52648ff81f3034a04e44fd818d0e96202c4ff869b0f7a236c37c86ff05850ef60e2892110120b9430294990192090411f931b07b2278c1de81a513f61d2c3de91ff00121a6c20886430c7e08f431c86b1243a23ac37c887f071e278437f86fd13f2281420098cb1356238c4f64401848208fc404931b13c61d2c0e28605002260fc4f984990bba4efa1ecc921038a0b9406483d8877b24840e283bd01920b921ecc23b047e0f649d88f9c877b090411f88092636002411f89ff14b20a441ec8f9c86df03bc90f436d94b2144452b435d947e144451742c3871e2782160c7bd12c50afe2d396a5073a19cc46741c586da20f40e28983044a090411f88092636278c0cc8009082208ec20083b707761dbc4aa8a030f76169c15f83910756278437e867310360b0c46d42bf9012090411d892f06b9071641e8983044a090411f88092636278c0cc836d0012104411d823d038a41c484582c1057e27fc3de836f070f21444f041c5907a260c1128241047e202498d89e306da002411e89211252437c1de823113fe4ba434d87bd07220e1c0e2885505920804321863f0c7227cc9a89738838b21fc40b88d30f7a0894120823f10124c6c4f18199047a5b5487b81c50c3a27a42ff89f313f614f45c04929801224a4120823d1afa27e44ff87bd123e26ac4aa8a0304fe0a0491449299252278241ec36d00120a4441e8241047e202498d86391376245e122893b145920f641e80090522241e120823f10124c6c11e823b20e200244dd82611492214648f8488907b090411f8809263600241488993044a100415582af0ede259452e87bb0b4e20f4499895714b120f6120823f10124c6c3b78a5d00125fe44dd8391075620f4524436d86da26ac1b68241047e202498d8009057a08f416e89ff04621a6c97488510802436c483826113c121461c880090ede0eac4aa8a03126e27821b6c36d048208fc404931b0012245c499885114b1245e120823f10124c6c004823114b24ba43de89bb126210043b783ab12ca297452485a7122d24c6004823d047e436c130893886db24c41f48921101208c4974839106da24e611f823b20f618e449c8245120e24fe514893b8ede19a249cc23f047641ec120910d004600444db83ab1366056c18b900e86db08fc1f48241221a08f486d800904c20db44e887bd12a24d444e149319242090411f8809263600244d1869b1262) (ReplayFast.packedGroup 6 0x6de2ed8215041e06dc0f6856a836f176c3d487a30d2a06dc3c484070ad5269677a832f1cb9267e4cf8e491c5e0c6471a499fac6e3a7418b8e628ad7268c30785358a6a17b46e345359852177461242658c761a420dbc6950c1e176c308820f042a1e0c34881ef0c6618ec33f826501aa14d495585db041e08540f7860f0c264a3c4d1856b036e38f47598ed5037a534a0dbc5db041e08540f7899f09da06da4cfc9a30c1e184c6e085e3184506de72085db041e08540f7899f1dce268c30786130b7615946e88c291b821a640db96e48ad71ea410a83dd0bb6083c0f789a30c2637cc71f8eb51cfe3b7c76881bd1886305c6118c2b0ad60eec3de85090d3248724d1d541134613042628ec72a82268c26484c1297e38924d1c9a31d86132c76e49a39dba133ca5f8e2293431ae435d8ec92ada3a3a4cfcdcf188526762ce9312933314cc361874d0f11265635386131dd9264e7bf90db1f260ab483849918f6e4f8a010c7b507ea0082492d3d10a0622fc46597308e570eac395977907161e7449241058f862494082498f8d16258a4c6c5970a12568a4c3c3b12ff124b62c5892d0a122edcb5a858d22ee2efa496c58b175616342ce8bad22ee2ec2453c03f1fd121eea008cc10b3e2d1243cc327030614c2291c1230a8e148a433c64d007a15148f74861930e05c42c142c7858e1e549f548538162510a425c69b12f51f2619790168edb1c143a145e78336179a3a5c7bd0d651cb689a909d062e40b234ec15b1379071e40881c6895f056c4d543b589d212bc347424b8c0206941254371b046609a199c0672cd10cc6332864685c71ef49d242b9835e1d74a49900707b5092e116935e81cb01b494f40e3998e4f141c8869d1186331412582b902720cc464b82e3167e569c0718ac701ca101c3de851b0666603c7dd8167076a26448ce4333875e323465d82e10bba450a198c2b901c62b1c072822f080e503c96d80ab1dee513466384fd06610b8e34e83e318b50ae6117840701ca07bc0d18c9703e602ac12580e3158e230c662869d278a1f043b9964f18b60f8c15c829118d6331c17186a70663509465a42e3842a084c35f89eb05b2198439683810e25092e07288c3198a1a74183822f0f82101c3c487a70ea61d3412581ef03e6067cb30926d299e14d44a489172b160ad6857831b2115092e07287c1080e1e243a98c970f4e1ea434e93c5045e092c63582b5039a593c1da821705b20dfc0328a42856b03943e084070f121d4c64b869d049631ac62d83e3278a1e9c4618cc5072208bc4e491fb03e20684ae282d904be035c1388c8d28620b8459f887910ce0dc2125c69d060e03943e084070f121d4c3a695b1192e1d3c9e28c5b057a0f8c14892a305464434496907a81c703944618cc50d3a0c1c3e0840705b6316c635876d01c6325c3c4819d0e960f8c148874f0e9a0f0c15182b910f64494055884b03e60ad4ad88319221903964618cc50c0a229c65540e38da6101c66382db18d61a6c62d80fb1186331434e8307278a08bc3b68c97033a1d2c1f18291078621e443d880b10c2212c42982c7280607ec10080e501c632d4309824b027207bc0f98f61033e02ac766958105660c5c886424b87c60e444e389cb2caa0cc41998c8d05c6092c77987c919922cfc3ee818f031616a403d48c3845e1f0420381a5241e180ca0c48a7914e08a459f48a78bbe230c46788a691871a749e283911016230c3dd8cc9075e2cfc6468cbb02d224c2461c5df114e234447388c3158e144c3578cc691870b6c6638c6b0a2249d2453d6d5198d1a769e28391045e1f0463d873510fe2cfc6468cc9114e32acc078229198e1444b7988cf11f21a72453c407278a1814c238259045e54d443f8cc90f821cd46468b3f072208a479887bb0ce6233cc1588a70dd632ec97385dd241e3312453c7c10e6a3234117887f19922cfc11484070c0a611c12c87bb057e1e243458cc70f4e1d344c643b5876a08bc20388a70c0a52640f88efb0186331462d83e3132631ac1508291131e448a454c0f7004d229e1178cab132a0874309860f196a331428185df0936229c9e88c6b11860b6c4548cc727122b1a4cac3b5195608bc20380d904362654563965d05b65b2c62d8c6b1d9a0f8c148911e932b08bc20380fb1df633144ca80b518b52656289822b021a1fdc468964d198d264e203822f0c0a07c405582db158e331c3de822b0a36264c10e80d9021a32ec3fb8b3f11a220a24c9c4071d6d26460d28cc5131f177465d498d9392142428a851b196a328456398b108ae191a4c5d6b909fa198a4c4c51b04564d8a27ac4d70cfa195c2438441001600342338469097213d44b789750f62199c3df8854930f1604a04870906011496091852493030c74127497d818204724bdc5ef29d5225644a826a92f300b4a84465b8cb6610a009c013262d0dce009837292ef004cc4f4975802662d24b7c0132a4506b600981ac92d7004ca104967802650724b2c01330a9258e009986492c3004cc34495f80264f3a4adc01330f12566009979292af004cb2948a38026228a4aac0132cd9254e009948e929f004ca33494d80264b5a4a3c0131add23ee00988fa928b004c956494180264a2a0fac01303e9035e00980d6927f004c910493980264842499c0132425009e00980268c8f004c32349318b3e)))) (q (q (ReplayFast.packedGroup 6 0x6114abb801d0a5e108c2778ef50a7e3b3a277c5411371108e103861322ce560c24c821b041e183c2778d1d1baa26dc6f28e811c4a0bd41568423161d13be11c82070932560c30991670bc6112e10d820f0c2630c461e8bf30a120bd47408e2515620ab4211c5671cb50cd611c83350846561219ac5dd0c1e17b42f58c44840f08e410383350896127427684ef0bba17b43078505183d127624e85e50ad1112e7728541089515a630786130bda30ca277c4ef0a8214dc29f8edb1df21214767444b9dbe555422544ef89de15342ab844b2aaa3bc476a84851d9113be77a959d1db5127630786130bba30ca19ac3351dce5554777844b8ab626ea19ac5411ddd081e11c85db0f521e8c30784232b0a1e241f08335040e30ec61e85bf0b820fec60c840d0c2630c434c85090f7a184461c82190f5a1ac490e88e10df61bfc43a8c3f18220f041d78c0a840f1ea43d185db0472108cac287890c22183c30985e3044a37746ea89b71bca1ef434c83fb1b3e10340cc844b09de505446982070ad21882225c60f0c26375422588eb115659449e68b0f05b6350a225c60f0c26375434c874a884708e430785f32a750cd619a85e3136e3b7219ac2390c2630f461885091db90bd634c85090f7a4e2493f9060847306dc2ed820f042a184c19a81ed019226ac22585bb093a108c11c8d6315c6142c76e4239889616ec2118ee5047206dc2ed8215041e0cd40f680cb05ea0cbc1938e592bba3a922ddc5db042a083c19a81ed05ea112c0db80c909be1e0c4d78edc8897112c2dd89ab036e176c10a820f066a07b406480cb0c2618c42fe8d6315c6486cade4631889616ec24c81b70bb60854107833503da032430786130c6226a46ea95bd161d18c64d585db042a083c19a956e8bfb097441c45bb8472176c10a820f066a07b417a8543093a55444438e5c893b08e44e296128897112c2f5844b0bba26ac2fe82f50c1e127412282f50c1e101c667449d880e35e2225c2f5093a112c24e8239135606dc2ed8215041e0cd40f680c901560bd41f086130b7e17041fc84071ae2376458a8da3062e0f0443e87f9285112764d585fd0c1e17846b582451979112e30784071bcd08e619a82391c86271c0db85db042a083c0f680c90c1e184c2118e3f0b763754587850b1c81108e19a85db042a083c4da81ec8473271c4d581b70bb60854107833503da032c308860f0c2655b4c1a852d2b3a38d472486b70c7638f411c95e12436108c71f899f1c5e35a46b58d630c961784225849d0c61271e0db85db042a083c19a81ed0196184430789cb1c8660d472489bb938e26ea4e5c5370a7e39149158e3a939319249a396ea938b0cd44e3855b0a86156477a89c51d9d271e72485410aae390c71d89c58922585a4ddc54d1c890ed635b86b90d764bc474b43358bfa0bd43d186110f5a078caa18335060e10241a5835913760ed43a18a871cbe0ab4ad58e84876b06dc2ed860f0c26244c1da889e937718447098e2d2ab226ec48985b10b5e387c38a846d007a5fea4ddc7a30c221eb471488bd8e862a1a355d2f51c510cd619a85eb0bba26ec45e858d0c26183c6ed8def05f22f1a19ac2f50d56178419a88e110ea101c1f082190f5a35c4347863b07f2104cad88da3071650c46c843358d56178430983351bb237ac3de850926cd26f6006801d02c11aae17a84070c1e184c6ea86111bba0bd410c87ad1bce1edc347863b136e379434c86ab11c20fe42098d9f2b622bf41c586ff1b1926ee17a89bb0a6e150429f89bd12261e0c76749bd8f063be24ddd55505ea26f4778854d137526f6aaa89131d92155c4ddc7831de926e62ab8ec89357100c17a47918e8216c22fec5fd05ea183c2f585dd080e34aa2fec60f1a3a17846918335880e0bd630785fd05ea0cd469185e11a390cd62f585dd1a550bd610a85db041e07c40f781b7019617f44dc88bd1d6e02aca4c860f0c260bd42f585dd0b1a376c4d5822b01c20cd44dd87910c4126ee3dd98611be10cd63d482150c1e35e41f189bb1b490bd610a85db041e07c40f781b7019617f44dc88bd1d6e52643d482f50bc22c5419a8d7107c6368c4ddd56907b50cd63098dd901c208ac3d183352c8d1e4646887f713590cd610a8bbb02d64a4410781ef02721ea41c883350ad60f6c3c88da3033a359a17ac7a90f4608543078de707e20fac6b58d9f0e6a616417a920507b526e62fe85db042a06dca4c89ae936b184c8b349af8c2626bc2ee85e11bb2142c58a49af8c1e184c4d5850b2bd126ae58785eb162d17f62ed820f042a07bcaaa81b703e206cc3d487a30c221d843c484df09ca4a842fe89af13563b2a4d7c1b70bb6083c10a81ef0f521e8c3c481f109ca4a840d994992aaa1d8426f85fd015626d44d786110a7e26dc4d589a6936f183c30995911ba926d630786131dba3b1c77385bb0a7e37546f29425161d26c630889aa824b0aac09249afaaaa184477889ab8e6e16c22fec615036e12f476e8ec71dce396c326803d0a9616ec2fe843a935339642dd8e5c903b20749f549a79dc216ec77848398c22183caaa956d306a20e24d1d299174a167c6e244b39cbe3b2c74c8ef104c63b820dbc9a30c1e184c25981b71b8217746de44b39346183c6e885dd1b9106de28481b70c1e184c25982652aae4d5476e8ee72a523b1a2b5c16b1f75) (ReplayFast.packedGroup 6 0x58c360476b86f22274b0a940c8d830cac1968e2f0472393c09595d08bfb0cac1968e2f0472393c0958307289d098e0b182631cba3bd41958eb884c71474aa895550bf9038e071830704c63abc3608e9f06560cb4728935d1c6d1b0607182631d5e058c728832f0ed638da184c01d054d098e071860f0c2208e4745929d1d52098c71b82150436086410789b11d5614f43628307024a021c37a878513b24a5c2dd80bc84c7038c11c8e8b024a56ec043423981c60c1c184831506260c443608263047238da360c8391c91098e39c92f504ae1ce4308826286130b7c18383090d82095cb0e46c186120c5c18d82df01c60c1c10d8219041e08543d686c107163abc72895511d5226c4755853d1126399c482923c9127038c18392971bfe5544754890f11263a8a487c30713962416005921a912711e444946c186121b0409c82df024a2414043430985be038c092808706121dac71b86c1120b4b244cf48399d5e4a8c731476b824a021c0f395d48613038c74f8e39061220e49518e528613038c74f95ed1d76184439c8a8681c7038c0b1c30704ad038e0b189a91362271c092808702c655440718391043218443d686130ed62414259890f063a0c24abf8eb9071a15949818eb2921f058caa8876b01c6241425983230c22184c4fe93031c86159471e49058c260a0c13f8e5d1bf21594b448e568ed7038c1c9839f0722086430887ad0ed6097c1c68b8a8ed7058c36980e3073e0e4409280870c22183c30989a913b20f843c28bbd175a2f0c3a387b70ed6243c48288d3250e58f49bb8a9f05b62daa4d4c1630722049404387a3041e55fc20e4163860e27ec4e6812b09a6058a259ce5d0aca56fa0b1c9fb139a04ac07183a1060e049404389cf1cc637e419082831ca6079c09280870c1e182c30481630ec212f4014804f135212ca4e7c325050a383a259d5551cba398c72a84b30a8a514a071c307024a021c07189fb139e398c19093531ca5273e07189fb064a0c7475f81252a92021a4e6c9cd139e3a72071c9b1024a021c1c8830704321eb44fc838b0d8a038c09c89d90f0a1bd2071c3910f5a08644fc838b024a021c07195bb1c5d038e308861307221eb410c89f9071a4c0c1c586c5060e0c7437a8125010e554418386110f0a276475d8eb31d721594071808c93f327e4aa886110c260c244fe930326ea280c7228e431c7a37dc2b28189167d280e4fc830913fa4dd41c895510c220c8c72f8e5d2b7e16ec2b28b3e93fb38c41918e4a93f30e441838125010e27e44ec89fb0f0a27f4191830b2aca38d24fec39113f22764092808713f61e141838e2f061a559472749fb93f6398c1938e2e93f70c8c1928e4893f30e443d6821904be0e340928087061227e4192831d2a923afa4fcc309024a021c73183212a92394a4fbc74313e7184454349ef89ce1e1c34a43098722049404392012afe57ac72783091ca527b65e08eaa93d30cfc92c49e5863643fa4f0ceaf13c239224f1c103151d277e926888310b204844ef49e18306383a4efc6bb2cfe1924926833511120e74a7049dda4da38ba4ecc9d913ba38dc18e8e3893bb0c8c1948e9e93b33944717831f1ca5275e2b48611030616d424a8e0493a719241b580029397184430989ca939f0c9472749cd861e0c2c73149cb8cae11aa449c5651156224ca534207843608641078215040d26e64dc8e0b08e63b2a4e3ce5f064639124e2c9af1c1611dc77549bba53a3b5241cc8391d7e0c4474e49b988f211c470149b78cb219aa4d7c47908ea381a4d5d587097526a6adf8df908e639524d3c6110c2662aa4d2ce69050238020a9c03b02a64b1c21a48ab8aca498231cc6110c72603a443c035294520e618c832b1d1918c608184428b8312542e045fd8c1e18444cf929d134a390a2e0c6110e8216d22b4c6110c26122cc55444b8d721aec2258e5c89df18443078e93253a3b7a259c6b70d72555c72e444baada393a19ad24d00765442131ca871cbd081e7558e0b030639120dbc92b0c9a4f6cb754125840e049419a873924f219bc32b81b70c2216c424b4239a5423942092c207036e0494aa882390c22184c19a95ed06a21ce427796750de60d341a98a871d963bc47228e5f1d3212cc75d81bd04c6560c8b3844a866b081c19a87a3041e1e0c20e44ef840e18d493c41b7840e086c10c820f042a12740db84450ad213bc2df8e0b1c8a060c75587392c02397c14093111ce516fe3088a870e7216ec71b81891bed16ee0c281871bfd15a609282392acd13be09282390c1e13ba29bc4ed1dc106de027849d024a081caa88335047206dc308860f0c2602343768a8709ae16ec4d38dd489df2f6c2f18cbc893b1244adc44239d263a542768e90824b08e424e82072aa206dc09284231d92135c76f8ee709da023c76a4423866a081c3c19551024a1e8c107854b09de3bc2092c1b7066a1a2c1038783047212743d482150a8614dc29f84230ad2003c00e89cb254204ac1ed82a70b763ac47618ecb1caa3a3c73e95ed2bd61af409245bb811e48ac7708eeb09da3b5a2b4c5430a7e108c11c849d0ad2023cc698e411c7e13b471e45698a7e14dc19a82070f061e8c1078ecb09df57b420e4423866a081c3c182390f520854309958322ce55dc1ee8e7d1d6238ec70f95a7055e06fc5f58e8e840f18443078613040e)) (q (ReplayFast.packedGroup 6 0x183c3d68611150e4df430581e50436184c08e96bf167659145484049842a01246fc835b1cbe0624223876b017a14e472a808f1cae396c2b29560889708541c887a30c221eb445e4447809237e4016835b1cbe096c10a81890722038c30886291cba14f4a7c87ff0fba1a242598bb286b701246fc8215024a021c10d820f0c264bd41ad81830896583422384d51cae384c08e8e592af2396a225c71501c639542b487371cae398c239844b2f9d0d6e97a8715009237e40718e2f0ed615a439b89131cae398c72a844b0a8a11cc8c34215842a1b041ad4537904a1a421adc125010e086c10787fd06b614dc765890f088e0472487c35b0a6e3b2c77589051c16012472f8125010e267c714890f2b4a3b82487c103121e038c09280870c261384aa78aff1df213b432597d72b65267e1ad85371d9604942238086921f0494043890f088e38a2487c125010e183c30984c3070e3b8229bceeb120a382c0248e5f01c610c43268497089256cc14097d729e6040c4878e2886b7184c7758af71dd624144d38ed7024a021c10d820f023a0d6c765890f09ce183c309928f0a6e36a2487c60f0c2612f425f9634920b11b44d389c51dad224e236889284c701246fc8e03007a098a449c9a7135e381235ec3e90d7a0baa401c4970cae19a23fec21513e60ec4271476b9cba555471745bbac5a16ec7678e490a72555477a45bbac5a154429d95b51c75138e271852f81c618446b485970f5d138e2cf87ae89a716342cf8b9c893f36cc2cb8b9a88f319fc4ed435b89c648fa12dc46d08f212044d38ed2842b086c10c820f042a37fc12d846d2b723aac23c89a71d45096e1078219093e086c308821506b656e4755825b0b7655445ce8ea9134e57321adc20f0432127c6ff80491ca2038c10d8611042a183c26985bb1d56124475089b11d5e4bd438a835a89a700bc071821b0432083c10a84d31d4214bc3f0880109223aac3148ea9024614f40a846298f4618443d69551117914be0178125010e01f4afe805500f23a9c08184471c35134e071864d2fe23aa4aa8956d1d5e0d14745449f809239446ff821b0432184410782151c6e127c75584d30b61149600a988a89a738dcaaa8ea9005e038c38a87370ad2244c7578ea31d421ae423997ec893f049404395551d52012472887a30c221eb42c58a870e8655fc74f849f1d4214e426980e3024a021c51a958f1c35127e092958d010d0d1632489e484b7086c10c87a30c22083c10a87ad0e8627b2103c189040d08e619e8256809314949ae852501c6049410d820f0c26486c024811d0472358c57196451ad908e611c876b068a2784308860f0a4a096c2d7921b001e14bc2488d031ec6127c0c185451c750d16308860f0a4a1dac12d85af2436003c29784910472038c5bc8345093e340a12dc76b0a4a08e407187a30c221eb43a18a871df239141038b790aba096c76545bf9c1e38242a28e028a4b1dac3d1820f083a1dac3d18125010e183c20298590c15127e77a8e431d92382477381830aba55c21add7cf0d6e1ae42968ea884731dac10d8219041e0854aa882391d52127c1ad89b11c6e3aac2dd8524893f08e43b5821b0432083c10a89b11d561ebc95085be847326c411c86292aa21dac77883452542081a1a2c0e30c22183c5bc8b7d0a3e2dea11cc6292aa21dac10c87ad06b60d144d8838b1d32382c7228ef1040e00b411c846d0ffa3b2c2a3849f06d62e223fec76b06b626c41038e451c160d5c75d820f024a021c10d8215088e200c714811d1dd606e44f142398ed626c410395511de239144d3805104723b2c2a38b9a8c5304940438611041e08543078a870c52062495087af06ae1bb4305926d03d51ebe07186110f532de42c68b7a8c534a84aa88e090b7e37dc292c53d0179127e21380e3024a021c30786131c8a081cad98123260a01540a886290c4e188c3fe87c7115a1f141c384510a4a127c7704791a4da083c0928087042a183cb08476ba4da17f412b83490f52085419b83db0f5e086c1078259001a209498882a705b2047416e45fd8762095a269c46d134e08e64dc82391dad098e0718e032572383a0b1d56d1cf1038e0b1841301c508e623689a71c0a11fc760416382c6038c39c8307024a52d4043416382c608e41838125010e098c2fe8e631d3a3afc1948e4902561e4477c889309a6383c3b589052b1a3b3a482c53908fe4baa449c125010e0aac1588e891c5a19fc27386908ed717f40b18e631d7e0ca472482391d3a038c18387a9042a0a043b58e768f23038c360c74125e917f607186110bfa1b043c88eba8d8317f411c8e8d02c6394c1978e3902560c1c26986c090730174a8946c184c614ec2fe8125010e086c308820f1c021b04758808f088e3acc70e8eb7023a15940818b0c8d8317f40b18e5304723a3407186110d820de44d283af301d1b062fe81631ca60cbc71c8e012cfa222446f82630a7608e4746812b0c961ae4071830706020ecc31d8715123a1b7203ec02f00a60a0403e45fd84c6058c19585fd1caa15141968e2f0472393c0718839120a220c3e388931c96544c00586c0920b192411c8e4f060e049404386132cfa37e402096891082395c0f284711c2600dc21c489382c60cac196883904c617f471786c10b16002c02089cb1cae3c9c455483981c618443c88e5e8d83) (q (ReplayFast.packedGroup 6 0x124b448151029a04847728edb097e13b40028ef9092a36ba090c0430246023c2a38151007605340718125010e048426684bf1c4649b430682070366589ca3c41219362023c02185470c260124b4481510076038c21a8883111a1f1c456880502423b8476894f9115658cc7528e6d10723a4a090c0e3011e00ec02181230a8e054421a888d100a20c4441885902a6184c0249689024253e40028ea30e720d4472b950f0c720d3419d8eb30d7a3a42002c08f0086151c01d8151086a220c456888f0f8e05342b284ed000a148a090c08f0086151c01d8151086a220c44787c71362184c0249689029a3b5c27695cf29aa39ccc438e848087058c092808700865694107404382c6086c0a8808f0092010c77a956d1d3a0484441938d2a8e398a090c121029a058c30980492d123b6c276815101c61f1c42c888f2b9e001473b823505d1010e0b1821b0c260124b448151029a554476a84ed0086220c3e3888f000a0eb41318e96800b18bc31680048087049404387812aa2058c10d8151011e04e4024938d1cba010cad4879084c7048430980492d123b540a8814d01c61f1c42c95cf05d239c411ac36926e9086e0a6808f097e098c107c21b2aa23b7a0b1c14d011e083c0b184bf04c608d4277420f811e19240a8803b0aba083c21c4163811e19240a8803b0aba10e4441888f0f8e184c0249689029a0494043860f075a08d4748838709de0d6cae78163310e399211ac08f0c92054401d855d0872222446f888d100a220c42c80e30d760d1409088c905d65f3c37282350b4e206a1d6c88f0f8e184c024968902a2053409280870c22183c16f929d1daa0e1c277835b2b9e058cc438e7086b70534308860f09de535421184ed13750016250800508a1058e0b18e8284370494043860f0c260e1c7724207829a023c25f8125010e183c30983871cb10546047803b029a012407186110c1e184c236846f08f6081ca9f8ed70b8226c47518edb0c92157492689df111a2224748880511be4a7476a81230d720544371871513ad081e3098611009211b4a9f814d011e11bc09280870c1e12fc1c38ed0829b05341038eea841f2234444880511be083a103c35b040d083e047855d0076038c09280870c1e492cabe97e4840f0534adc8eea829b081c0a685651dce081c0a6808f08e2038caa895552ada3bbc74a8e410d760d142cc97ce840f012430996891da50536103814d024a021cad28edc840f184430995a3175905363088a87029a023c238858b00921e8c3d684e3040e086c3a183ad26ea083a10dc125010e183c37698610c15081e04784310b7614e4b169551040e390a107c08f1dde39bc324926124aa10ca0a6c6110c1e126c5de86110c1e167c6ee408f811e01240a68ecb2ac63b0409280870436083c3098ec704c63b0c276844b09ce1274236966b0ace170472a8ea10cd61964735827f0a2a32da259d5470091127609280870896139c024814d1d96558c7608ec704c63b0c276821b041e184c2e084951d422bdc2b38e55193a19ac13f86591cd5112e024814d1d96558c7608ec704c63b0c276844b088e387a225c61326e2012426184951b51111e092808709ce01241dac03f022e4afc068435b892a0122131c1252b4a021a10ac6350cd50536763861300925a24760814d0b760494043821509da569476142158c22184cbe98dd2829b023c30889b11d96053471d8a87040f1e8c1078125010e55fc39c841c829b023c4d88ecb2aa23b2402486110c2658b4b448ec10aca053439c8ea1030e2eca0a6c08f136227cc765408f888a0126047804906b6380a024c08f040e382c10a83910f4618443d688bd009200f4047821504c609fc6fd82071c16053407195511c1214e4a3c8883111a22b4402963329f237f46fb83470a5d098e04782071c16053402480e3024a021c1ad82631c050d6e0928087088e023c103844b1c15098ea798feb097a570c2dd4207a5ea26c4adc8715029a023c0718e0f0922380c10395552ada37dc1da97ce840f023c707814d1c1216fc35c8262829b11b4adc808f1126382a047c08f08da56e40a6408f829a081ca5e8207011e0854024828506b6127430996cb1ddd1276071821500920a14495882d11be19343078207024a021c3038761029a184c12d92f50e2a1b7cb6586b725e23b9a1adc60f040e049404386070ec20534047821500920a1401780e30c223b3c4d0864b04a620b446f954b0dbd081e10a8049050a038c25e94f3040e3b1c0248215050a038c25e94f3040e023c767864b06b60494043810309ce387a1adc0e324be5f5c02a95b6840f12740a6c21500920a140718125010e053425e8207120a53cc2708eca840f1eb410a83910f46023c4fb414d8f5a08541c887a3011e1d0c024828501c6049404386110c1e2a1c30386091df224140d9864b06b6081c7229497000e05321adc76101c6049404395552ad63bc4765825b8d72219a047c08f024a021c1ad825b088f1384aa7435b8c2211b42d7890484b70494043821500920a14071860f04b653cc25e95c084b7023c4d88eca811f023c2c5825b009208540c48391024a021caa88285005e038c30887ad0c1e2a1c3d7937d0c0e12f4a7984e101c63b241ad8e3b0fc22004a7c408f809208540c48285011d0d6e344896d2b6d023e10a8391041e162c3d78125010e) (ReplayFast.packedGroup 6 0xa8e1e682a2895312a490f47d584521f524fcd71527be2eda4fbcebd248d27ce3e1836a93db02c460449e580ca09d21e4c7a507920e3a4f1c70b02412786852908906363fba4efc7bf06d5277610e827a90c3499443049d98ab2184a4ebc6130aba4c1a3bac67b0eae191a386c7750e1a191a36fd4330dbe5ccc86b49cf8452501a492c5ef12490bee17d83df0eba14b24e6c5252529272e2848b06938f4b5477e81871e11149e4ba8526938b04c497349bba5aa3c0a4dcc9b90ab2156c8b849b9a2de15748c549b58aae40ca4d8c5530aaa153c8e1470b8e1e1c2c32349af92ea26a60d685d6934f4a244d346858d0a04824d3c5131615269690188e2934300740bc499f869a48121e5c3cb022125b63bc877f024125160c4894492933d0cbab46938d261d34323464181361904150494781a21a3a4a2c183208124fe7a497b322bd0e0e1a6838309c6191a495c213041a07ba311c03100a6188a48ec7e512f1168e2d18d6c921f1ffc7fa462380f65a143ed862329fd243639f9310920b05e408848fba2c60cbc81247a38f46467a068c9630431012e02584e501a12326bb38954917b3f047df84ed1f8522c619390ae8b8704ac013456f8232044c088456d919e232c45c88bf0ada15bc3c981fd0b8522be45788b1152a052c54748b1828e052455548af953a2b8c0a28ab085330a64a6b48ad83aa34c45b148a792661622449c77906a1219e4b18f43043120e6191832721ad201609781788fff0c8c19390cc8ffb0aec1c686550ccd1f8632580392a891ec633f971e817700d405d41658dfa05923d7d0c923b60c648a847ad8b26165c59b47a3865e40f23c8c32f23491dae1a68300835706ac28281ab0a2a35922e7c5cf13d51cae8ea91512252466c4b891ca8e3f25d42eb46e58ea206c2371c56502461ae445788aa8dbf50cc197831722b11b2618b832322711b1e7ca827f1f6906ae6ad85091aa9069e0d581a7004d0596130839b02c91b064a9811c8d7f23ccb4f46bd845201d424142b592920ad47f846ab8d56145455f98b1293d1aae6518ac90a0a62c465b42ed85da0fdc39546a58c9a5baa32dc85105b101960328061022118e6109928d23fa1a7c27f463180621334318463780b601fc02c82348c5b5b44803462b898a3c12314c04102a5184e309862920ca155c82446298a7e15048274613af7e41aa308c75307f61e22307c0a3022118363a483ed27b9172e07086992821170611781a307f207aa25ac4b7096a1a142ea45bf91f605522ddc8490d1d15a63c1868f02aa5d5c107882486670ccc2b3c567031206147f745679e46061c7864333afa23cb2002c0050665151e0028fe88a5f00144534525800a196a27ac00509e9148e002863689df0014c3644e3800a510226ac0050b9512ce002890c893b0014a65449b800a290a23cc0051aed119e0029232889f0014766444b800a1c7a223c0050d4904f6002813c88770014be34433800a597a211c005308102660028098875b0014363438b800a1afa1c3c0052e6d0dae002987686b70014b314351800a59da1a6c0050d910d0e002945a8263001409842eb800a251a131c0052689096e0029358846b0014924421d800a4bba10dc005255108660028944841f00149204207800a24fa0a9c005246105360029224824b00149134121800a1ec2088c0050439038eb05859f0b2e32ea047c9630e85021e002833308cd0126002823d0ee61dec34592ef0c8d010e32b94c6800b04840a980e30c26012400280432d12023c0a684cd006e0494043860f070e12cc0888e571cbe1dac72c84350aca024c27688830f8e223c22781638c5612820a8c71b2571038e3098049000a010cb44808f029a133401b80e3024a021c32681511c7a11bc21b888d1062543c15682b11c6611e471c41518242054c103808f029a010c26680e302a2562415682b102c6555473d8eb91d7e19fc48e825a840f023c0a68043099a038c0a89589055a0ac40b180370c9a10ec44488df024a021caaa82071d063a243c386b90dc61a3c38a8824840f049423c808682c70494043957f1cf61e04ad54151824a021caaa808f0c9a053402184cd006e038c0908153086e2234418950f05620544abf8ebb0a723ae20a9c61300925a240a6808f08de11ec76b415182420494043808f086216ecaa48eba8243012430881208087001404784310086111c70895552ab6554c71489b11c59048624a85ae82230014047876b0a72397a021c043136a04440908049007e049404381170a4a496a090c08f0c9a00140a680490c2638fcb4484bf1c7a5bac23784ed11061f1c44795cf29aa38c4c438e328223001404781110c922774092808703ca49b409280870c1a398a088c14d011e01243099689022211bc0a941118c260124b4489b5029a023c090805d24da081c72b8e59086613b4441888f29aa044472641218c260124b4481510242054e9368e5682a349b47254121936a49b40a6808f040e396421992552b9d010e002814d011e012407182190f5a184c70895551c4e010c70992a3252e5a2470d92a106863884716838b1c3211bc32493751c2a0dac45880030aca1c543554043829a023c0248125010e183c309864d070e388cb4484bf1c425bac23784ed11061f1c44795cf29aa3854c438e16800b049404395a50086023c2a381630c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc979886e9c2b19944a34e139eee130c81d4e11829605245904e0f8dda282a15ac9170569382e9488de288d713f42354e0984261e8416c4e078ef61dcc4f14e0589a23e7a6eec457094e191a43ccde30bc237720f0c21110f1075e0f081d7022114162828d16975f06b42ec4aa19542146c5d7484b904a288c3bf868e83bf08a442541d383be074c08842ef85de5ae2701cdf328690e6e0ea839b03aa31c41ce8b3096072c0c2d84e0186065d9c2194c6b8a06345a4ebc58b1035184e63586948ab7359c34a454393ae184c2ad85429bff33ac2cf8b4a9bfb02f42cb8d409b3f45ec8048d9f098a3eca1cdc3a5073537ee27187730d1d35ce5bf85971ae523b6b3d863b11d9173e2e78afc9bf34ea49354df7af1a37ce099812f022112e634084b89be329e41ca8c909bdf3184b4a8b2e9aa7284c6a94b6b8f822daa342d76707151a0634086849bb71f043b983509b8732fc28d8ac4994f255cc584b059f9a13248d5450ba5122c142858dc29583144c2888ac88a1b329c657850d15812b86b62851b0a122b826eac315065642326e9cc770a1231fa6e8cdaf2c51373e6b185091ad9371e1b589dc9b8308644b680189b7713f464b4aa19542142454d4db39fea4334be790b49b5f0e7c05e439b87362dba6d4c7c30ed9369654c851b174d368e38384e29b3f45ec7d84d9392c64df26c8cd550d2136363df87889aef46747ef81b920b935d6b7e8a869adf3f940dc90669acf3d0c24e4d65870e1a424a7c707129d2ed62d89251176a51ba6aac6330cd52eb62d28bac9aa7123cc5844f189e2344a6a1c8db19e934de37e8169247534c692a959e9a5714fc8ef4d1d9602146c6e44d07a3225fbc8554b239872165c5914ccf8d365bfa662d1bf2fde435265acbcf18c6206c6284cab986a142c5594ca1a3665fbc8644c97ad864e0c28d96c2991b32bc28d8ac0984730ac2848c2298f708840a385f92f4d31ae3bd84e30d21311600792f898874eb4bf789b0987f49ec6964c3b987630fc85d84c91f0530fe26284c71f1930ee7c290b309a24312619c32b2fdd21e610581ea8c6311f43184637802a18da2b5c5970ad515262a488788abf17e42af4931845224c241ac2ad10691f2e23787ca8d7b169435e497d81d225f2617c225250918463e08610933b1eec4ce4105875e0412614c03d28f1186626e8618983f123ca6244438062110a46ec41111b930663dc94768a6315242984c118f724d9a605d439281130261f2931e870f19e41c348a38032228a4a7d753129d2fae27e96b8978f44bc8e4910923b219dc8e84bc1a4a209c4b9e4a1d86520cac81a454b8a9628724d8cbc11362490a21ac03b2a2210d25e0d1bf2382156c8254a1d8aa228723ffc7ff29392ef68b4902d0aba460a1e3c363078e0d9a507c1992875276626091cd1fbe131c8da44c18982283a2a1c54313b246f2367c6cf2db649aa5ddd2ed0bb1257eba9895e9767004c3a14bb192662bf42c44bad8b362e8a23ac47522d211c48b94bab8032254a4ebd30713ae4cac30940ada8c202b257ec131096502b605685eb0bda30ba507cafd235e283a386c70d0241206e1f6881a974b0134c4e43ff86c60ffc1824b9d80ca49f25c4c0bf018a009a502c1a514092e060ba896a93cf279cc144b6d8f761b64ba8899c96d71d440904b6599e6063a5a8c15702b2009a502c9eb034628122c9c22d0192047223dc47b0b2616945ac4b179e2a40041408ff088f72d442cb8d0688eb11ec23a916496170a1413f8f3695ff119457f4b079afa5ae4a374affad72522c2314afda36a46bc7e84ac7855a3cf255ecf8d055e4212555c2b105563e8a546d47b17b52a268af90a105623eda542c0bf018a29da541d00708592a067d79095055a444a53fd1231f8e0ab48564a7b8eba501253bc939004e0444099838e94eb448453a8fa105563e2a53ac2af0562420a1e6c6b5253e0f32260c4cf0982132c7e5490584b62412539c5ed0bd62f8a29ad4810a6929c689582ad219529be5378bd70bd22f6a537c5ed2efd29b67d382ad221514ae88c8a7b2141057e295815e94d71aec35c913694bf44547d882ad212d29767f082ad22590f7e1ef840a94b317746224a57aa3e372a52ac14d2e81294e31a86ee90f300b443c4a5188fa2932527c3251fd5293632682812d6d28ce4998939146529262d3959a8f9712fc33bc677012a13b43e595ce948f015402990f09487099c5434a41a8122a1a44dc4ed0126226a51fcb370b2e328251ec1770e220f561ea81109477320c5a383a319a928e649c8342946b002c9db43d587aa27aa519c6550e2528be1c5834d06c9243e366835e8fff243c3ff832520bd28b6aed9604938f19f490f49bb938e26ea515c67b0ebd28a6051969c941350249ba47ad8f5a2cfa19ac55d066922b64568a09074634da504ca0916d9289e1a8866a944b028c1534a2391260a223adc75b0eae0cc2449c8930cd128861a892788e4b1ee439247758eea0f7a50fc42d017928764d8906a943719fcad5962512c61dfc3a14a178cce60cc3bf87790845284e3d587a10e8528463269684826f04dc92843cb8796113a507c4bf1fb128363c18a0b89c61a3a4b5c0bf12d528261cb8b6485471a1c1514a078eba5aea502c4e30ebd280e0bb811093fb1a2c38549fb957a0e5454849a1802a26821e6c00508d5) (ReplayFast.packedGroup 6 0xc8c506904085cf05b40e983770f36072e3e18257271e284c719874306d61c040e593c507f613bc04686de839738cc34788090cfa129c5a18b4705ce5eec2ed85e103962d02253c395191e0be464486f909fa27ec7068c6686ef074c713866504ae05b47a690a1005e129c5988257094e26cc85087c313861ca41bb8a0b0dd225524e1c7c318fe1ef44d98715271e284c8c4874306d6192c4b18c7104a605a4413882d111e237c4e18761278a1b9c9a88bd0938731fc17c95ab0d2a19f488c84bd29aa45e2253c7c32142129c3948a0b09c61e0c00c80128a030b3cbc144a7a71e284c72841d383a61ca4713866502da14044a88b43094e1ba49e2801304322cf458c82e70d2e17b4aaf450183a61ccc3948e270cca05b42cf84a71386140249bc733141514062718012894f1e6c0e9c16d0f86074a173c51b0a2214245488b391676129c37c4207a3060c6484e41d39c9a1d0a0e4cc59179e61ec62b416d82da389c12b81c903a621b4173889d05a61f0c10387291c95081e0b682571c4e07240e9886d05ce48f400b889d05a61f0c3b582db00c2482c11e938f0e86258c10393c524c61b7c33e850115c243241428f68840f24dc1038a9510d22dfa49bc39f07322b746a788698a3614ee9ff985285cf05b412b81c91c4e074c436866505cd074e33282572fc64284173923d113a5b0403082cb22320aac156915f1f6e074c1f3c2db2af50b9e11e82e686ef1ccc10c8a0a8393072443481c91c4e199412b816d1e9a5f8c11e923d113a0b4c00b853b21421f0c16d876b11aa2d2c0378acc8393389c332825702da1c1cba983770f861d0c43681c907ce1ba449b821890db2c2c43643e78da62a5c5a58b6115262d741158e0d0a362d241f3820f120e1b144a64a97873e33b4566806f0a363da21bbc7072ea6199412b97e305cf394c0e482dd05a614ea0e4c707046238a416d837682db05b40e482e710d338f46718b4a839321a43948e270cca05b417383711cb212bc54b86e9278a08646ff808d129a0b74714878516122d5ca2f81c916352c262cf968f304a3ffa54bc79b10d10b9e4348e2702da0b9a49bc94d05b90f9e5ae86650e8a1d6c4ba8b4f16b60f9c2f092cf291121a63e1816d0f531d0c382837085cf0b9c1b846f992ae0dba0b6c16d1c4e19943d48729152e21a449b8b0916fe1be49e2821916f22d8c58e46f98f861be43d44b098732167c6a54a978f521ca4713866502da0e4c1cf8869126e2e3c51b86e9278a08644ab8daf163e61ec5c348698f521ca47138665123e1e6c37489650026277c4a6890705ba38a41fd970b10d205bc15d4a378f86282a4aec065276d21a69db801716111ea63e1816d271e284c3a1836b0e0a21a43d483990b2e3532434c7c306d61c141c9839f171616346d7420787261f0c1b5839f171e095c5c983f1040e2a5c115851b27961d8ca368b1f0bb617bc5c68e2d170a12ac0e54207971e0b6c44e867d1e6a0dbc2848b8682db05b41038e27146e25745bf8869278a2de458e858d16f61c14332821916c761ec4ad8b76946f1f0c0b682071c4e165c2cf88690dd228dc6b4870509c60cc2434c7c30df205b23cdc7c30df31ca45054377a76e5d9403286c51b6d0b9e17396d104ce494409b924717825604350875b041d05b6103938f1426095c3e1874306d61be43828d731cb625745b78b7b12c605b43cd8b63152a146c434837704be5f72434c51b27fa21a25b1ce2905b60fec5b18e1716e11e6e3de8b830f362d8c16d8a9527961d8c58e85e10bde2df4a2b8b749cb71f0c3a187050b3e57fa70bc2911c2d1e6e34d82610d5a1e6c1bb4e59a4165b04c2642079c4e081c72c82dd02b6199429d86a100261a3a72cc2070e521ccc724ca0d1c5114ee39987291c91081e1038245271e284c12b90a50f8604843808705017a14ec2aa909f25da3fba103c245040e4e3c50982571e4601bc72c87c302421c142cb859f16193966122820704ae284c9c787c305b60dac090889d0e0a41bc2cb859f1bfa09846c54207848a095c0ad85671c4e1ca43998665040e0b745058e578dd2253410c42078cca395c399872901da03bc27182069caf0234116814d02c2031408e4e559c5a0232729c7c3143139468c488d506d60cbc1a68301025640c2723d247241616042c186612d81389e7238e2729f61bca727cf4f050243b2726c70501c5392e6fd820e9c9308641c586f49c8f389c39487332ed237ec0904e458a2a390e34d96e49c8302c4b214def9bde29e45af83a1169538fe59b859f193d166e2cd8b3c9c7b38f41cf8393169938f65978395189d21b64368f2c9c773554347866b0caa25b271cc0ed2e5d38de09983dc99c70e646714e359aaa1a3a719d42321560c8486b48fb91f64252718d0a122be0cac8c44e2f9be60c0a716c7c32c8d38a611887c30839389e33787c3271e289a712d0c91fba0ac48cd44f79e463d241588f02896f1a0425b85cd09ee0442711c95709f1296628d8aca936317b42f58a5891bb088446e454b8a9626c2710d455113d387e99d87889c3b44fc18b903c9c0b0cacbcd47a38f46429a582c03f2bca196a4eccff71fe5130626089d91c0a2c12443cfcd236e221c85a468d89c61a3270dc1691b15151e97d804103ba07442a3498d8b5a5022496d6ed131a24b270cc5ad3099385e34d98048c67)) (q (ReplayFast.packedGroup 6 0xd320a5c2e70296022417b823b90960d5c5098e3b0476385431d8259001e4b143e18a1f0e861c1497342f782da212c25382e7011211ac17b44a7847e286a235c46b0f0a5a84b87446b8cb219ac2df884b297e15a4509862686ef1f0c6e342f7829615a450082f714be154405e42f782da056c4258569142638ec70a867d01121994173814b090e13e41bb97dd0f0a138417b437794264e3c1b18377200e11ac005843d1b8e1efc34a446b91225ffc05e4377931a3962173d4b7094e52dc1734359ae82576c09481270ade3572173c2e70032052c0b6808906b258843478695306656ac0aa97571aaa19f4107871d06ee011c2738785092e0bbe03482ef135e217a1bbc715060e13dc5008a5f15026184b3e85511112237c1bb876507ea2ca43b18e29151d0d6600c937d0f7e1bb46c987a50e021c14383878906be19fc33e868b25da04ac18293c90c110b9e38a816d01120c1caa18359067e4e3c5098e3b08da199420288092c421a3c34a95ab0cfa12f438e82e709ce1e141d0c497120e482a173ca0107420b9a0a5c87708d649b44dd92c50476022444a814b2b5619fc6c988d5900619ba44ac46b24da21dc962823b0b3e165c044884b0ad2286c50992d11c76385444a98610f860fdc3a187051c165bb45918d9d27960a4458682db1bf9225633e937d0f0e1a2c3828d9f134521dea5b846a90731f0c20a836b1be60c123cdc1e3008e28b40ae811302320532370d8612f7114ce165889c88d705b404484a708d6159c299868f0d2a0554ad597570dc2355496882ad1376139c3c28627892e27cc90545338dda189a253c16d051219a4ba793110caa12743c2446b8b3e05b40448307094e1a3c404962130660554ad597571aaa19f4107871d08d604ac19f853313e60c12299c8f307ba612c29982112e8245dc5408e0b07ea2c8a235c695097a60cc2cf85a70b4a0b9c27384970f0a482cb5c806924a211aa3c2d7dd0c2a393c85142e794020b9c52f86491112237ca508a6d21111c760b68089090e013c711986107fe54140ae97dd0dcf2304093892c894f02249be97d50dda1e9438087030e0e129c00c8d8d06be0344095868b0cfe0c144798609b0961822370c69509ca56ac4dd82ad25a11b2696288028c4f10141b344a7880a0222217c7730ef61c34543440986ce52fc0278a872f7247fc883414b82964b421ffd5db02ba005c4a7827a8743154452f4397a58a21cc1b3800f07fd0e4e376804f11224d546c6868b0812628c19843778dce189c37042e794be606450041cb97d64c0a0b6c87b0112038c382937d146d052e157893e826f0cac8ae408982da04dc6f7808904865b8c0e5408982da04dc6f7808902962cba044c16d026e37bc0448c3f0726317a044c16d026e37bc713846d0112052e1c9816d026e5b8a044cc61189a08a42d386692e9e4c4432b90eb22ea052c04495991129052e83e851b31622ae209bc25702da052c09b837705ce20941cd842f04ce5b445e0924686ef04dc0b6839302da052c1bb81d50b3a2de21bbc257026e05b453c837707274c44bf1437782da052c10cc5a703a9052e09b816d0432052c53c83a11791086612b8137029605b410c82e7a62221b210cc16d026e052c1d08a7907262e4410c93c505ce0e8459583ef15464e142f68dae843305b409b814b14f20e841c98b9104320b9e16d8a42843329e41d08bcd07e22a8c9fb8dae8297095c09b82450396052c10c81cb0b3a02f210cc137048a072c0a5816d05ce08649e28b2b048a5e1c7f7421984320b9e1228bcd2692429436d8bb88397095c8504125822604920a5c137048a052c0e58219a78a02320e5c16d0511052e12b8566826f05b4173837725be04dc0ea82890f82072c369814b07c21074118871d1575072e9e28bd10f824b7c0a583e107d2107463982310c222aec2ed876282974f140ea8bd1166231e40469325028e066482083fb18e504de0b6837704320b9c0e58b45072e4f1458c83ef0296095c09b8b3f0d920c8c18690ab211e0fec3c284a7166904de3e082670e225b4492881372b021d4c16981208d932c645a28b3f011a41047fc83fb0f0a0c2c59a9021094f25ccaba8b4082974f1458c84a702962cf2253c6c9094e41a49ae90d68d930c94364439794760fc436b9349234a58841cb906904ae20e21cbd54321ae0c2c8ac95b113d20f147f382ad2261072e0b6837705ce0e8c1cb93c517c20fbc0a2879b17c2330404681cb2cb11e6e1d193c517c2051425383a317c20514364c08d20d1129e12b8325011a3fe21cbc3a314760fc44e78cc086ef0b9c0b683971662129c9e28bd118f2051c1bb44a783aa320c9a4887723110e5e1cb82570512129c41284892e9e381a253d3c5214246241978376872f095c8508289278a0e5c25386c524020bfc81883fb0652457a253c6c906ed0e5e85091891c62235419783fb281a40c21bbc08d20610b9e0b6887a843308645a28397166508661d18df083a7288c334841d0416441a0e5c785208105b60b68e270cca074c0e589b3166231fc11482e70e520ddc10c869712b6374cb7243778f360b9e4d987c30e86258c3808c7f16620be463b8c7f136619f437c84fd1576383463241cb86ee074c713866504ae05b43e181cb0e520b9c9e2808d094e25445a18b19167a0864c3d895b1675129e3948333063a) (q (ReplayFast.packedGroup 6 0x411c2aa88868dcb46548c790a70f46509a1e8c277043a1d4c13b827513ca087400a80170dc90c2634383d10612112a2ecc9750bb10bce0d798cf05e629ea33bc22b10a5198ea2b966f0c8d197e32f8327061e406232fd045061a4512307c24507cd182604f860e8c0f003cb49457f825610ca19fc3d1067d15a6c6786068a571cdc03044d3845619d2257c90f072d129e4dc9027136a40d2250c70b2f310ffe62683ff1905127e18a832d202d11961158225151d103e1fa83eb17a90ffe1fa8bd087cf426483c909d20de19dc84d43a194ae167c2ce8ba887170e2c377439786be539c1b3439389a6127a1bbc59d03a90d5e5698d0f17de34446868ce719f2088c60443418752103c129433f8d0e1d7a199c21d17390bde2bf89c4853f198c232423b9be60c02103c4e701a5074e10391348393178c65641b188ba01aa066c29f05b1022609083510d510196353922301f260ea030c0610ad2000e0448003095e0d5c33281c92ff20194714823130c21f0c50583f70e0a32d406692c524da0f9a030c089000612bc1ab856909ee284c70a867d271e018416e87c302421c140d892c503a506c62b4808909ee284c9c787c302421c1416e8003095e0d5c70a867d00c2074c2b4808909ee4e3c50987c306d6000c25783571c2a18ec0d8868b07260e5a0d8c089000612bc1ab81c90ad213dc9c78a130f860484382836b30c2385433e863b0d2a138421e85d12f720fdc65a80cd247a005c0d841c98112000c2578357039213dc3e187a883a713f424b9303139a21ba0e4c2891a4e1f040e940798392317a032c7c305b638a444e87072eca0d043a1406189ee284c11f865e80070bdc04480030ad20184a5f84f7142608ec03c86090d6a4e3c1bb823100c90bde03080030ad2022427b8a13297e08ec71d848700f21824bd5984d305e13e42368403094e4e3c15d8405082a588434a811d097a138406c8bc70ba22c9c5ee96290dce2f6c6618cbd1dd205a4411407989ee284ca5f823b1c76121c332846d258a129c2958403305e03340ad8e150ce20bdc7c58f2d2106430c86090c9020600ac04884c300aa13b425088a10fca01e4199804f07fd0bde1428f09055a3d02162d455192d033643697e280c315a404484f714260b1411e83571c2a01842b3932e80c30224162823d06ae15a400184f70a6603349c78a7500c20cfc1d0406189ee284c9c7836306ee01841fb82f6858b02242b480cd09ee284c9c782c51c76129c33287c3082a1d0c38283e705ba0b644e684968dcf363c17c8d8687cf0f3424b40cd89ee284c9c783e724da13dc509938f058a100c3e1840507ee0dacb10835901990b1627b8a1300320b1432fc3570cfe3852304d2c5080a2154ad586091b760b72232d6d108c6119432f838c8dc3512c53a46c9aa4e5d3416c4627845256b22b4c66f0d920224988974f0cd21954144849d10962b546ed85688b571a9c2d5461782062afa304d0c91fba0ab489445ab81f20b62299c2cb2a3614cc00a82ed0541163651f85a50f5906c620b84150b1a00540d880648b1b09ec96189dc878f002cc4d40cd86c60f1c182800f003a04bc2b780cc886b1c2c1c443e78f8661841b5923d07ce227217bc2f710710bbe44285aa858b1f0c714841d1eba0b72003c007086905b64b198bc8297515416e4003829605b4001926d05de14dc98884e705890bbe936808909ee4e3c509858d00320d9c1af83571c2a011c09586650c7619fc33e86090c2e139c24b82ef0589185e34a968113be0c12304c4e52b1a363434a458d811213dc509926d1c7652fc30484e7092e101434782c52416159e3e18da2858b3cd430a82c51e5e09fc79c42c5850a0a0c83b40038112000c00c8357058a159c401456986ce0d7c095861125d25e6418245678112000c00c835709ee19949c78a13128e159c12c94b7001e10bc1b045678032284c4a3938f01120d9c1af812b085f19fc3e1841d1b46299c2254409806201e2162c089000600641ab92c50476209414485370cd25d3c21784e1081108ee96284f706ce013c3704003829605b404482c50006159c11d8003109613dc1b180bd1b522a0a2b3c08902da052c1628003109613dc5098e3b271e18242b481e70f0e623430596210f8602f43a1858d0e0a159c35a8bba8ad313a433e815b1c29159e5928a9f177e4f2c5e14003909613dc5098e3b08da129c38a83070b3e06240c383990ace26ec78b8f0f1e3a0ab4324833300060cf47884567909613dc9c78a131c76165c1cc84050d2a1a3c33e8187045252dc19f8403120e125c274920b0bb63cd43e183f70c2e1d0c3828d9518265e9c6c042c582da212c04484f7142638ec33284a702964b1424385670c4e182427085690dce0b1405e46e79fea18547fd4569850a15a430a8f0a8c4f02240b6814b109613dc5098e3b0cca121cc1784f9258a013cc3083ff2a0a05743738f348c13101434a4569850a3c1c1568f3e8acf4b142cb859f0312061c1cc856913765fdc2b34569867e013cc3083ff2a0a216c4608d8a85cf38a416e414b85ce052c00c808909ee2094ba7842f051113de39487331c1d0a7614e82dc85cf052c044801905ce0d5e3378d551b261a3a173c14b05ce02241b392c5100600649c78a130cca251c33f83570f8638a420e82dd08d70834437435784b2002c1bb42f78f86) (ReplayFast.packedGroup 6 0x148453a8acc967f4fb430895aa959b2f9c56680ce96771a9c594c27b09512c9e0f993fb137a571255ed3a90ea24e1cae2494da24a0ab4857445985e21c2c1c6894d257509ee22c8a94812f09ec29c8b25012e14dc59389b50c222dac93682dd258a2af2593c53904f614dc347867d24da4b142744ab3ae224e4229ccab30511025e29b853904f62c9c27384df31422c9404b4b278a6e24845938b25165219f434787c10f12035c22b814a965313a424284f8964f14dc26d939a91f7390cad68cda84f7124429b827b05ba23ec29c82890f822acc308827d136a1e245b58abd0c0e593c98882d90cb6083402392e906ca0eac99d4abd89d2227c96c800d003a4c4432d4ab38f822aca55ac41b05122ace3bb8884947f28fc23287bb0c42233c60c880b15662ca4102c3a50409189e62f8b2f0c4e315a53fd1b529e6432a1bbc377157a29fa51fca3f15692256108821711292c9613e9756936732ac28d89b2946f2c240df81bd1ee926ce4d98caa8a7314e49368a368a7308bc2d8827b0a6e248451b84e70196030ca9a8933004e11745928387051225bc3e085390b112c961b38b3f05b928de248827b0b6208bc29b89211676611c49181f323f647fc2749535164e07c451b867d08ba2c94a3f4b5b9e3e3c925a7c0bd1a42347c678971315ad2cfe490896104692c761f783f31a4509ee13d83b3124216c43888b1d051209f43e08b6b0f12035c22d8b03262235f258ec27b076616c438882892e9e1272585c2cf05b928de97f962107371f044cc427b84ae14dc13d84e709ca137c58e860723ce0cb40ea85b1161620245708543177a15d451b839a963b4f14144427b84ae162c4908b3f0b6209ec046832d051209f44da86110f824ba45b5812105ba082c06b947508b616244cc801d2b8a2c7213dc1f323f64fec11793c52c8e26f4ae2814d3066588416e87a105b20584181800b24a209ea5a0c27d0c221f042194b3f84ae162c29b84db09c216c45858b3b011a0cb40ea8ae1163a20245de82dd07360b2cb684b3b8a6e2cae3028288964f259c0f84b25b14a13fa51bc5b1146e494258fc3011c6e0bfa58ecae105262872067c0cf1aed2c2e9d38455041a13e43d0841c959b33b428d8acc961340948b081bb1f5d28de51b85b08d9b04ac3664affa3ea45c257ad09d2fde45a2366d6970d9a0bf256ec6112b891caeb71872a95830ac47cc82ab098a3e6a555c67f2ec64fb2540c309024113c627885130a222b62501cf89150124f65e88c4d07d231ca404cc0718f22b8c5bc8d6d1ac6088c49e446584521192099c30105fe04cc96e429395822b7414946cf9012401c36782cd14050b5e16b972e86ef2aac53f421986ee08645bc4add85620aac7ce4ac19f0e41fc15790a6943b2d2c676862719d123eea3a85b0865b0cb4458cac111f622c47f848fb86420c7c7fe432d91f62874852832d1fdd04de09b94db06420c948534ad3871a0e5a09bd4db026e4272560c323063a0c94822465f8cbe5e22557cdf305f91e4603793e08a431e4429097351ff12a4e22d85808d47115c35184f88f2341043c890aa935f2a4c4d78d5a941b13f4b5c8a0c9547255c90f4a6d94da00cc01c8f8694db3fd401a8f789387599c4e140cf94da033a54fd54d034a1c7a54bc1db039e096a54ac8a909fd2a4e28a851715c917660d685d88953009c45484a8952306dc8c7424fa982093a547c603299d01de0178076951b35f457f4a7b8916388253cc103105529ce37d88a094db06f40df8f7894cf1dcc3bd8a2094af1dcc3bd8422948738741948311203924f6037893c947f08ac61b95ad188d28ee5398a8c946f51bc6fc8b02946333542f98be0857f08a415f4a2da326131c8cc49c3938614448f54a238672633a420c1dd078d0f5e02391e7108204a41eb4a1b856a06aa506c4fb09f203dcbf5471fa5da553431a871e934f15d4803450b934e142a4fdc213041a07aa4f5c9bd02c224e4095838e87a70dec1be83d313d604424f4c3131fe9277655f851b1945273e28b8515159127365608c8c921f243c09048a981e622a24e1d66715ea36b24ddc6e72b621e1213ec7a104f926e66f9844a936b1e7c51849b38a122aba4d7c51b15bd25ce8a784c71f59253e215864926811e163c2978e83bb07740e88110927f35f44049246925b35f4404946e921f087435448f38d361bf4450c7b92d061c9244ac0a9126522461b286bf0859221e905827913c522161a8866890ef47648ed8557236521be06b87888d9b1b34a2c43d382220f4c717486d92720e3a29fc86d0a7e21ba20fc3ad25d907e60fc841e90df42dc85e486da1b2434485d471d9ae217846b544c9899213448c641f983f221b42ab871c90db07e469591c090bf17742f58d7890ab2e6c64f806f15f1214e9238a868a7343ec4cc441f9e36107c8e1853923c1212e0d285d28cc33d7c87e82812171173eb5c827713ca197433082110426173c2c4480990125a7a41cc1f325b656c2411d2b730a52026479926a8f5b04d47c7453f8aae14fc86947a985fe5d9c2774037806e3e1a3d1d0d72fde47023c2cdd52f211d7e3af8785062a56ba3c2d1590622435a3afd1a522820c64855471d8a8246e235fc6bf29751c0629286468ddf42b47f881bb1f011b9e37787a28dcb1b9437386ef9c0a43341968ff48dcf32846d997ef236e)))) (q (q (ReplayFast.packedGroup 6 0x8a40c6880b119e187433a87bd19a52dc61cf946a96df1efc4c7868b1765093e325824e914f1c144534b6d9be61b7c216836319d5207620680df10392d8e90a810a96c3022c0304b5b81a2199a35fc6d52ea25c1a316c62d0d7d2d3e299825680cf15e4033492f84b20034ae292c52b561d4c16d86e52ed224ba5a0c60503e52cae2708b2494470d2c5114b299a12146c5684b2787562bf670f836487030e0413b4ac79dfe2d6c1588ac695bb088c05981c2857f313c63082bf165d23765978c6118a2313c6318bcf1896317c62b87b90dfa1d240cc816911b92a36b5c8a8c959b1eec5664a8381920d62343c6870549143e2878a831a012b4e5698f7b1add2b4e8208fc50376468a566c7bd1a592ad63cb96bc8eaf1d5c5f6426980f609a43ed4a938a2a30aa3abc51517f11906557823b03461d5c32083dc88bb16c422e85b69523026c69a4a838a223422521c45d1485006e116801a8a1f143c5414a858efe1de4345870c95071454689406780ce05e2051c37b01460442521c93301d50e3e717838e867f0d3419f81208de72b543794733a6921bd4399868489674bfcbb384b28ad3511c2b441dd83ce2eac0ee4a3f8a06375a51eca8306c5289651282d894735cbc903844e88d314942344a2f8bda17ac5fe4641abe6190431d823a943b2a448534a058922577a4f4c4df23ee487a38ec4d90e3927063548dc09363089453049ab89c6243e3bf877912da0b4c48743cf8032035c6c640cf8526033c3738be68147028c1e7952d1c5d2696610851118352686a54842892e300c4a4a8408929b00c4a77493f8f0e13021e6c65707991f4632487d0826b04d42e6493d8f4a1e746fd45cd814a17344d5492f843619ba48acd0b0a2231aa44aca43211a27a48534861a4ce0df4c6746218f6e1882083c201020d20e6a0488608a431d7c90285208ba73e1c7f0832f1ef112d625a85d28dcb20e449087410e721cc439f8a0b12ca199423683b1070e048412b86910c8e1adc372808d080e18146c646e5897a0ec438a841305ba0b3c6c691f70d4e181437289cb15c22acc4d983ef23291b9614986e490bf138c380483990be20e4448c77b0ee6221242fd5031073104c04b48098a6a0dda3eac26127f11bbe1f786ee8e1f1c3c223427b8016005c13d47b389c6243a3d7c73926911e8e44a984c8e57004c4b184468e3b121427d47138f661d9a339c6731f891b3e3de856a8ce73eac7d08fe312e23f5a330c85f0e3918de19695b123d9189e24298d48c2b0e8c3ea454b8b16152a17bc129318506a680382f681ef03dc9d1415f8352057a078c3f927f5033607880cc85af1a0c16b45c38482170a2a3c39d0ce50ffe1168a848707088c9b5437f8b4a2692184c24107050bee2ce8b6c85ef04d417d429b87fe184449e4235936254f210cc94d1f91025e04b85370a8e0b7410c841b083208d427284d7258a2c9427e829b0cfe4cf4ad586cf136a18445b587890e9a571448a8afd2bb6028c5498111150e268429083ab14390a6e16e8537046a135c27e8547164a4b1421e84e50432025c15e829b05ee29d45b08ab3011a0ce4a8287af0e550bdeb7183770c2a0a4a14dd1fb26220b6211ac54706fe1e8c2a3837f0536086420c86cf046a576c55a429b84b256ac0068adc846b151c10c841906fe0b74167867f267a08d41d5841b0a6e0d945178309150226e43c4829b079e60cc088871305ee51d4497437f812e0dfc31392e11005189e16e93110b560dfc11a830704320e4429b80970a8e12f4236862702724a8c97d86370cd22b54144974f0caa195c5b58d748c6f29d455986608c4f189c12c800d0a8e2c9416e93110b5614dc14489b516d6227a313c2dd262216ac10c82350756106c04b854712420d9444886bf0c4e2a1c14489b50f122a4c06b4627939629d45a7862686ff086411a8419083614dc16e8547308e54d4988865b0f4e221211ac2190832106c04b82dd07660dfc33f933d05960b3c31b8a8704691e8e4e0964e8c6f4d6c51e84331af908d616e837f059e0b2c33f933d046a023410c83b304ae10642a380970a6e248429081d5051226d43088b6b1816571421d800d003a07e4594880886ff08d404682190766106c29b809705ba151c25e846d12420dfc303863705110dfe1d98257262224fc543852114ea310c675423584320ecc20c85470a6e248411a867f267a2c9c06580c31472593a11ac2190766095c20c841b0a6e025c16e854712420dfc49f85ab150e1e8c06580c3127220e4ae5823513d6125c32a92949073248429081ef15c2067c0d291d910ee18dc38e47a383e647ec8ff814d27e618dcb10883886ff106420d82d107020dfc1698111033e18dcb108a048cc3189c3d18d07198a28fc3308c33037e3e2a367d3fb03e20684ae2463796821e2495e80d68433025c03095470a8e08641b3930f0082020c02d863725f64f14c2c93fb2c421e7c5694219812e018432795470a8e2d8c10c95cb0d9e2ad6ae289c18c220a22367c06105ba1b3c9708acc8d9f07ccb23822f03de57947044547812e14dc27085472a8e200a2a3c6cf012e2ad4030854706cd1b3e29b84db05ba13f404b84e709c228745b1841907661b3c595808c8d9f1b9c29082b513961b3c4e04b6380c2572c1964a1d84322b847128a1c96c329d455992b09397586c28d89ca959b) (ReplayFast.packedGroup 6 0x534077807905b61d843058a23081e23720c5c0bd196632fcb6e8c8a81b3334465c8b45192205a4284818a80f301340eb8125060e0d2c1d583b106a60b6c1a7827500320ce411880fb05ee54144f295db02ba24cc08f814d0226045403c8a391e4a42a47c0907120f6109c015805304d101e6118965d0226045451c838b01b2192c10c807881b303ec92f97d7148e264c06c438b9ea62b1c83e4275b01e16c411880fb234a42ac325815d078e053413a90f52fae04547aa4125882600641c5839b009a08c416d812529ba05844de808d01c6259c093965d042904960f2812487370134a52924707664c640b0421582720e4495186e104290e2e02694a52bf60b6c3a083b3160e16c20ebc04d046211b40eb839b02c2053416d80ef0e820e2a1cdc3b102350e2ea5283b32bf616cc546946e849701341188478842b085459741d788da075c125839b009a5374011808d02c2259c20381270ade0e2a125c46d009a04e41c88b2f18be279c28a87bd0ad6092c62d816907990e6e236804d02720e441cd8b2f18be31644f38c630f6a17ac28a856b2e56316c1e6cc4f07565294923439b88261a54541838b85b64a8c236804d02360ec44de8161294a1b8498c858c823711b433740a587620582026c00d008e013416d841307160e6c37080a5023638fc08d800d008e013416d841307160e6c370859b001a011c02685a50dc10e6e052811b05b604e41c88b2f18be312c629869b0b4a08a4125814f02d231841d78c4e87170294790424b8a2a250a107cb371946321c64e81690a12250a0ebc3b10cdd02960eb8041008e013c00797ab0149036662f82db18961a6c5978231023a4a7c06c820e842b316c62f907d0d9d083e62b8c5f089241f462c87bd09e620a20ebc041008e013c00881d683c31a1c09041d78cae122c16d8231079a115440188c902630e1c4a3411b8236075c245813083af046c020804704620f3420d81d70f4a1c1444241d78082011c16d811b0836104c007813108aa116c93c97ab0b0a075c04684b321f60be20ebc3b10cd104c602080470236002c118929f2a5d046e02080472f56104c020804705b60134027800d0016046c3378f21276e355410a83b1075e1ce4c2682a5026211ec2908b7a826329d4563899305023c9c1c9411b8082013c00780a5892e1d04412841b08261a3c44287a50eee1d442d889990b11020617e82ff003a54b200fd82d003d01fe5d68daa803f007c29b801f2a8e01fc0528445022e046c040926f1b221a446b2917908da19c48bf8fb722da45d444d90a0823749bc6b288ee810302043df801f0d22138c38289a28103007c34a407f803e1a540528117088a007c08d85372a4e0e4434882db1c524f149378d910c7e19ec9de8787130a11b4040807f135214d45e3411b803e549c1c880a5088a045c93786951b221a4429b80810c7e1e8c71487870982268a044c6810111029624a8d550d22007e22281170262007c24a866f2d4e1cbc052976908ce12743a8889e814b007c24a8e34803f007c29c801f014a18fc4ed8018814b046c00f80a503ae3554bb48963093a182a0ebc11b003e029409886650c161a2c06882db1191046e00f811b03ae12b42e388c10b06092c2c041d78236007c2ff81170d1e56ac31f88251aaa02043d1411b83ae007c2ff811b022a0784347863b0c7e35544e2808100fe2eba0f0c1e12a8e075c00f85ff014a1a7c098811b022a12b425585c904b6044416d84170826029cc0e8121041e092c1b5880506c60f7a125c66f15aa1224125420f841e0e2a17cc3870d1d078600f85ff03c1092e0408a3283c31a3c14483871c51075e00f85ff02a9007e2228131022e13a400f867d05b61a3c3a887c106a2221435489c101a21c140ad89d112a226fc07182f8803f045c22284e90cfa029434f8131113e007400f81d712de160416d868f11922a141cd41d7822a046c222843b022e227c00f84e90cfa51fc00e89050e160444b53954705b61a3c4648e0712da385421692e9150e0eac1bd875f15a6301a052c69f0262111408d81170496075c27481ed014a227a0ebc1152a8e1a7c08b85c105b6092c0988445023618140f0811103ae067c1448e290f866184c2687391c0210ec15a842d1aa235b46e78d331ae24de467541e18c0a1a7c08b81e1082e0f9c144870514150f9e09882db0c0a045c34f81e108061ccc22281150b8256ac209841704224ef4aa3824b023610ec2168a1f14be24145578de108da136c1f38b6d0dbe35446b68dcf1a664de46b843e781c60dc41f389c90732352a1f3c4bd0c1e0f9a52fc69f022a046c16d93bd022e17040988e031c020e2442d86550cd127266e887fe8d3f1a7c020811b022a053453b840302b90f9e25e847527da0a2426d8a0114be1c541f38a6b139129de020811b022a053434f81170da20ec433789490cd20a2432a849d114605720c5c22903164d3c47f46d19c525fe4144469f888a046c08a81170d3e18a40f384e90cfa1a3c20993c48d3f04c4222811b022a045c00c89bd029a18a417581a503a2227a098c11528aa13fcb3c93bd0d3e2df409886d12e9e1eac3d08e488da3045427f84950ca6354c3344131822a046c03f808112b21e9c3d584131cea006412c8a77004e053409883650da20cc41d94b7d822a629a5bdcb4b19ca335c46d8cec96ef)) (q (ReplayFast.packedGroup 6 0x49b47d683db22a64b141b68f4722961b9423e8ad087b70db47a3810322a50f4e497944a879b124402843c78cae122ca98439b80be45321c7c44522950db61b6838b803e022a1b6c01f09261b921a5c70d08d107d60908523273a07d217bc49f2f1640d215fd6a50b4e5d4215bcf6313b20a04801426980322e048ff42678c960c94a60825284c7180c3a887c1080e1e220d6ca750359096e11180b126d906fe0df80d882a701340a942158426068c512420387a608ea0d6c1f315a603620c8c343071d0536108822f082605340f5815d822e14ba0a6c05b042e0844117849b014a098a094c19b26390496aa3806081b32c6c5e78bf901b22ff43db8229029a04a40ae8aa9024a146c0378bef03222fc407c921f241212645fb94710e8e0adc0ff8988832303645fe87b703224f5a0aec2db02532fe45f2869b179e08a40948aa90a3601bc3a587fb02b904a65fc80d917fa08a45f2869b12f62fbc10a8bfb179e080c5f6814d02525b943a5858b0b2e23845fa9287035a2e5c5f4981717e104a61018bed17f203640a6850917e204a4077920928e1085606c8bfd179e08a42d383a50d7e2fca101c0d917fa1edc5fc851527fe238a0b2c7b713220594a4841dd8b4e01bc1d2972683af2344100939481b303645e7412782d20e5449840d981b2049c5f981d717da2aa4037859f04522fe43de985309064adc2e5844917ca51545f841d781b2049c0eb8bfb155201bc3e08bf30b3e05344c18bf90f7a614c46887f7285608049f0839917d225941b541d7874a0364554806f0f762fcc2cf945d2816059610081fd040605fa06ccbf30b3e2fe43de80d917da1d5c47188cf11f2075c5fd85b702ca5b9c5fa8be928122f3c22486bc83af2fcc06c8bed0eae08c45fc87bd0b3e21fc5e78be72d1e01d41cf940a81b32fcc06c8bf90f7a167c11881d717f621fc5e78be72d1e0e7c16d8fbb0ad605a45fa8be90b5a06b206ccbf9029a03642848bef17e204a407785dd24122fda0ebc14d02ca2fd45cb8bf117f21ef42cf822903b905965fc87bd0b3e08a4bb78be705b65fe41d58be5179e05945f441ad875e099a0c5c46d316505769068be4829b2c6c0a6818b17f505365fc82290d2e053c5f6814d1552146c0ae81ac829b08a434b818b17f22fec5e785a7074a075c1078bf101de1154b7280d917de5ebc5fb8bf30bba0532107c7bd03bb14249c08c1083af2fd40eb97fd2b31075e5fa86970d4e2fe45f284110f7a075c06c851b17de2aa40778b1b03162fec5e786fb074a616c524863d11fa23dc22488bb11b25ebc6d885bd17ed075e5fc81d70df6165458d96a5119e2f3c47c83a50e49075e5fd8b1b0317062c5f941ad96362fc43538be517f21ee495b96a482bb08ac0d692a502ba2c6a0d6c7f711a25a9458d418b83ae167c5fc818b155206b47a181dc835b167c5fc818b155214245f880ef01b22fbc3ab87a713062f9c04681dd12b605342ed85dd17ee095c2528ae72a56175c07b93a7200e06b436f80c7091a1ad20eeca2f0299075e5fc86970f7a08a42cf93928323167c5f9418b8f7a1a5c715415d80de2f3a0a6cbf90f7a2c6c114859f0c3a234447386970d5904a606c8bef025212945fb8bf90f7a146c55498b1172e2c6c2248bf50452165c30e856d0a3e2fca094c36f024f2aa428d8bf8824b2aa42f787b7275e03662888bf88153013411880d908f1029600f8079809a104c00c80790462029405f86c0814b0134209801900f2254c20d82db0462250405281610756173c521866e814b0134052807985b6055c096812b160e0ecc3a0839a80cf01e403384130152044c06cd1fb011902a6125807980f20d640548079069600641a782db06a60ce41d883ab00ce013411880d90b62576c0ae8933029a04a40778a39057e0ddc51d8b25136a2dac489889e81b30ec4054807906960d3c19c83ab00ce01342d8950500320b6c11895db02ba24cc0a6812901de28e425a8809057d02a60338079069e0d4c19c83b107560d2c0268231072254140ae814d024e04a407780d90b0a02a206cc87b04ea1e944da83db04d228ec15f840f234502a61d8887b0462013403c815d029a03bcaed82db0696044c10a4079869600641a783b10756019c0eb804d027208c41c8815700f22e2405f81cd0192096c002835b1266603c2d894bf0d2a125c7a18a95041d01e61d88079114616da03cc23103e2068416d887b0dc2228c6294067809a04e411883910bb604941a583ab07620ce416d834f003201e40ab81e512a607740b3827510f6019c05486e114ea00549f68aab06da15a43a287a72f6a12a403682f701b2062c36a819112161d9a054cc6104322cba033c079009a04940ab81dd07620d2c0f2801912a616c42bd89330756019c0b381d10272359c1d8887b05b60eac2ed82310722156c2c984db2cf201b405480d903164fb417b86d503220db448587450e25064640588f903225d2c37e8b3285ef2ddc5a342bf84ea41f415f42758f7a5c3210cc5a704523c640c7407980f2049419c83b10756176c026813904620e440ae814d025203bc10c8275168633445ef8cbf2e76323a13ac87b0f7a09a4596827507160bdcb14972a87172c6459a83e9165d0bde0b4935117b21424b954275989e2f4c1f48c8484d32d1c6618be32ebe324a10cc12507560ec4118804d02ba) (q (ReplayFast.packedGroup 6 0x54cc12882bd014e405225ac01f0dca022a0a0c65902824c42259c4bd2a4112b601f989089570c2c00044a9897a12fc24fd26f20ad126e236982f090e415cae790528927297486644898e12149a228c7470bc24d5a0ddcfb5037640b20b1c88f0f8e0154276816308a1120e970806088ff11fc57f918a88ff11fc8c2854522dd11fe8fa854122d511eea5f86e488d360cc21c866688b71b7435b895485af0b84628409f813e0b5c343821a887713e416b84fa88731cf43978a0a83530074a2581a8884b0b3cc0e43cb84220f2a204c41300c10f9e3e083df846210720d3c019067637ccac081a70f5d0d361d78a4084070d34101439b806a0ab4a6b42998c4a0a620d3c1a725b90e3ea7484e1150e06b21c0c3812e5a2f421c0c1452ed90de62cf933712010d3e9a488b086931a6c4a54335850a2842194c7a50f3e08741c042c58f3e0df43b5424d8f860ebc50c41cb80da5eaa03dc96f0b0101de33d869280bf0ca48cd4059858a0b72027c37905b6227201cc32706690046325802f064a0a141294001802200e407d824d2296000402f914c8003000484980591e8e00bc0e590e1050200e407d805322a60044126914b12264564240807b0fb61f1c02795cf24c222ac8a7856322aa04b497691e52a0a190c11686c0807300e403b914c849b000484981cb21c2454c02c8f4704663eb423e864d00a60a0400886452d0a0c1c25e84cb26d2456a027c0591e8e00448a981cb21c200048498047009e3eb48a58233899a040c52840398396438402c8f4700a600048498281005e00448a984770072452c119807b0fb61f1cae7987f229d08ce00880392296244c8ac80591e8e454c23b8001212600bc0e590e102063eb4119913d0d121f6c3e395cf23ca453a119c0591e8e454c0818fad027f13946b2403980b23d1c8a98477039643840009093002200e4526938d0206220c7d687c72b3e573c2759167229d01de0e590e100b23d1c029800121260a04008915300ee452c326847d00725a14a798103060e3eb4b0191ed0dca621203bc01100bf121cc564059871e0044020801f22a6072c8708001212600e403b938d11061f1c09f827f000e017c89e9159229a4c34ae7959f24c222ac622805900b6453c275856322aa10642e68110827f004400f80390002424c03b938d110620cc02081cb21c2017c8a698892a65017e00f848f00bd01de020915308da11bc1cd4039a2a6132c25f84cd22b6453c30c8fac8023408c00880391e8e007c222914b0aa648dc8ac40398022408c8a981cb21c20004849828100a6093425e8039229611f41a44039849a00e4270915a8073408c12684d7229e109425e81cb21c2014c00090930502004401c91530466153c8ac8a051f5a040c04981bb01721f9c3f487c50fba04fc03b424d8022408c126914f069e452c21f88730922003400791590a9e14f48ad88ed22a90d3e0e590e100a6000484982812046454c23e901f0ab20d248ad84cd0b8e533c7d6424d83964384029800121260a04008902322a609348a5847d097e0d263269087029253ca126c1cb21c2014c00090930502408c8a9843f318211b4248914d2b9e456448e88968023408c8a981cb21c2000484983490022453c1ef8f470502014c1a7914b090e0f9c91f8fad0206130c12682ad2a4e44421f3c487229e195c1f395df1f590f9e25e81cb21c2014c00090930502454c081824d055a444411f867f2b562d6c927850087bf60b41a4401186920044c168f4686db123c045401180220d3c26b914a80230d241b68f47069e452c2438441002213d21a7c1cb21c2014c00090930502408c8a9864d08fa49741a78fea86db0d248119153039643840009093003e0114247805f229600fc3268fad099a1a94446883107be0db489e424d884a00e4119809301761f9c3f487ed0f8a1f74417824c869345341f3914b081245348118001212611147a38439069244f221cd15308ee072c8708057204610848ac89790fb61f1cae7959f229e13ac26b96ca88431d04a614409839643840009093050211147a343e78002424c811803922a6072c870864d08de10e4446883107be44f41f3828106da3d1a1f3cfeb08260ad21efc27f2c450d3e15a8413227908de23f86888397196411b82d3047a072c098c1310cd1072e1a78f4726ea19640e5434f8cb208dc169806d00c219a42df846686930d8c0c18323166108de32c8277039719a42df8906828308f416e82d3128d00ce26b843e8003000412b402989160182003c01f246d0006000926d1f590006183834f222200a41579145118a551c7a38349227a060c0199543012208dc05592c522961084000915b0f0e62348a98973020611f4003901f0aa645640e584090fb61f7c3e287eb028202e20e5c05500a6453487085750395001e00389708003551c7a38349227a060c0dd84d10ab200044008889125211b4239988522990f6e3c384e10d2900a61a79111069244f4aa394b704b23d1c030902306c200a40c183db12922cbc14190e10cb219a42df932f0e7a0daa1edc091080a1a3c34a8671097a0b7415e829722a6211408194f6869f19fc1a791451452096400695c5165a56aa1a7c34907c252dc1b0434984ae0d248a2926d1f5a0d3c1578259222200341e9434f84ae0d248a2834f204649b47d681b906da0f6c00d80d887b7) (ReplayFast.packedGroup 6 0x8c408a80c900d60ca43d98443127a013208ac6952e9a080c44a931b18ee2cc46328c7305223cfc88f9403221e40440c0817b07722262035c05f082608fc149811700f2006420d82db046203240638443009a225415f8685127a069c1be837b10be01aa03cc05f0826106c16d823100f208fc149811706b604541eb80c908850f5e00c834886b754345064115afbe1d0429b82f914ce27a203cc0190dce225436289570405017e08a805f05b615a41ad87bd00f22d245af8e43075e07eca0f8b4c857f37dc557864107ae1b9a03cc2db022a0afc077856d083608c411480792dca1a5c101456d9696333c66b4569822a0afc077841307221abc60c88e511f21c8c369856904961b9a2b4d6a5169504561c882db07620eac08a428b80ea0a2a08ac569022a2d722b4c56916922d7c4798b4c8ad315a46678ce08ad33064b52404d88261e1402686e6857f104c1c882db06b60afc3de88fb03f608a41128b551692036434c941f0d622d3447283ab075e23e45a58b5f11421c8c37d86d316b2029437342bf85b62d7402f83b1075604562b48d2c80bf2d74209839119da01e4026805f0dce1cec36982bf1a5901362098019025601344a9824a80f3104c44a80790226092a03cc1390826106c1c885450496176c08a808d3006074403c8ef319e50a1eb5288cf11f2169c3dd93f90dfa0a1ca32456998be337c3ea8cf48ab74a1c431922c8a9f330c64a8c6926f232fa2a2c0a907bd15066a18cd886b72cbc6258ccf18bd074618383b30826006416d8231009a150405481d1137a24e41ad85c303a2006418383b31272597400c8939104a2574c0e948b0261150605f81cd127215ba097c2fd2f0a1ea4097965c8967015425942118422082c10b8df306f64b7417e43cb84260f2a212c683084908de01882368253179409444898c861222275c5eb09d50b163d582c48a7b007c2c94539803e25f229ac67f267914be24794cc819b1a8406644b78e0a2ec222cc7ab096d10be33d842e8483090422c452784862b02290c49114f5141611e88868047008c4f54503860e26ea27ac22d12d513ce2ff8abc891318d424444118cae60c2179d39f05e50b26465928711ae104440f82c902ce504a275c2290b3e19d2263c06f27325172256c511147d12a62888503186903ae3a8952b0bae1e244d486c304221c04075423f803e0b6c33f8e392a4e08fc11897b5167d127e23393108937593c7d2444398ca2f445988c7f0d360884b72443f946e2c247dc81b9206508fe33f823f0d1e0f4e3b9877b00270d44009866886af359413294e924de1a4429b95272e9a18fc33d87bf13be0484233870500c2307c00f954725e6388c16e93c505b2142c069820d25d221fc3c383fb0ba214d40538356876f1994433434984ca49bc37c430bb05e1be214cc7b5069109e606b870c84ef1454282414181b228bc2f98d22814f29c47ef405fa0b6017c8644051939e277201fc03f022e624a019c051028209e402880a71e3a00cc827827720be040c12c800d04ae0a6481a806106da41141859015169e512c80582bd0506188a1b6c405066f10e4144430b87c20abc7ab82bd0da20b7214cc05104ae096400680a71e3a417c081827704f200cc827803107220cdc91783d3000240541db8091055e0a642214279814e3c74019904f08da11cc21f42778066413c25e84c7093d01460538033209e417c2568ffd0c9a3c740289035050a09dc13c938d29e6220c183832d0616223c000836d1efa040c119882b2016405416587b086db00cc82789ef20d60cd426f905706da4ea41e290150c565a7c832436d8066413cb27926b202a18ac83243358d2a0994a7e951701a509e6019904f097a133425f84cb0d2a3df482b906b151e034a13bcffd20be3c740289035050a00cc82784ad0c9a03ec13b8a4d2d0a402c02a827920a509de82f8f1d066a03ec019904f099a09dc7be433581f63ff402890351e3a00cc827905f095a0184245905300aa12a419a405180a23c7213bc36d1b210146019904f20be12b43268277201635940298281097a5a1407d86e513b900ce0538f1d006611b4243905f20a6015402884eb04ee04fc8058f7d020661f43ed87c7093513b6248806089d700cc24880a700c101460538033092201840538f1d258a3ff41408277201500ce0538f1d20be00cc834848100a23ff4275866b2ed2195c2688abf020613b2268c0fb0d5500ce82f8033087f621482940339e4240d4268843f097a029c78e805508ee00cc82b84b309db577c7be44d1814e3c7414184d089d7029c78e828109a326dc80544b3812600ac08181632d5109de25993110cb209da259c2d30cb20af4004813084ef0ebc13b44ad88fa029c78e436dabbe413c23e84df20ae12f49368ffd271a2934441900b2be2262c80a9053012a058a13cc0a70b7e4c4413c825188ce086c03040a7814e551c7fe4141a4da3df2053c445209e417c00f80a7097a133425f8f7d095a415a053c01f06da029c2758445209e193401e905f20a6515423793bd086e34c480540a7888a413c326803d20be5a24829846f014e415c25f84ed086e220c3e3888f2b9e535480598872029029e222904f20be029c26684b3013a3df2053c445209e417cb44905308de00f43268437111a20c44418833003e459c33e8f7d0282402c25a903504fe))))) (q (q (q (ReplayFast.packedGroup 6 0x74602782dc832309bc0d8404f83d6095c0f582db1a6631a466e8245084e351c05e83a3009e1bcc85286d71a924f14600808d028a3fba027c01f019e0b6c0f58d33084e351c6348cdd048a007c0e884130de642bc36b8d49104a2b541d98231017a044caf9824b00d20ad40a2837d009e08440c88c0083a3109c0f583b308260b6c66e8d3307de0f8c1f88c011a7235240e881a3288e006c1bd856e884f007c213842b1c52002402f964b069110ae2138409080e0cda213c1eb05b6300404681eb05b634cc05e814518d20e7c66e824507de01a420982571fdd10861f28a0e83d707ac21082db130e61841d88d49180238a41fb8d39003e275c00141eb817a169c16d8c69074a35141188715001208a4107814f1a7e34ec213869714e65f146a081eb1a79109e0778d450f7213fc5cb84490c7a3502210c2db1a8d0f5e38286a7254e1154911817109aa23021e5c9e30ed50c5e4f083cb00660c5c00043cb86321f221e4c19907810cbe500832f201a0ab47ba43b9828a01a21d6d65b0a0900160e68b5103b2001211ac2350bc617b42f98de6871f0b7c369835582720b2a19fd35d06aa013420e41178ab2045a19cd2e72ece0eb218ac67930390c4e11393e8858b5ae4bf598b082630c4c18a803281470884b78409f82560ce416280a30e7e027c0988a81043615fc19f837b0791027e05182cf013d0cfe39f8339043615fc3a9833902560b144cf857f10c20cfa051c33908320e3c05188252679027e19c809f04960b721c7cad52409053e0a7851515690d96209806886c320345b2435b83660d6c5d18e1116e90d6e0a281471abd0d3e9b28768869b2c4c28d8de88677377455143298aa2154c01942cb86ca01341b041e188da0e2a0b1c06d00c104c6a8d82cb002a0ca40f041178aae00ca060cb290a2a2b6204ac30704ba0cb2034d03d022e04c47bb926d1fe201a400f803f096a60b416e9223204a325c13f95e5200101a608b903702623ddc060926d1fe23c54034847d204a0a1404a94f3200222c42959310818312f40604131822e40dc26681311e2a11f4081811700d2409478a903700c20cdc0b182a3057a188c80085bf05a6127a151c3e705b9058e14282831fe2400412c932f0b7e4c4400597e913bd04c608b9547003e3fc425a982d05ba4094a2a8c97156609fc15682452002403c2998ae0822f111478a8163090e40e402a8117258a3fc42489041297e3ddc151803329ea409481e8019305e359417c903b1c26138413e84b30262196458b42a382c640f424390390922045c2228f15258a02acc17893d2076384c2598b1700c224345104163888a3c544db92c5162e577c7bb8117310a5da481e84d10c2d045e222846d1e2a621481c8477207902567f8864d08623c54029938d29e6421c4418307106601a4812832d128a0e5439b826b069e40e42458a5680d33c540349037136e621417c8f212072299c8ca8473193e01e458b4069a06e11b4372823f003e403c78a806920720a8c03c81171fe240ec9c680951106058c81e411785461b9400f8f1501f611b481b80791fe22934800890d0b7e0be46b28a6709b61e22060c4bf24de40ea034c2a31aca01a403c8ff080d340dc23686e5003e01a478a823f201e03ec526938d2002220c446888f0fde0e6c7bb84e709be410c81d862b207e1b0c02482f880d33c5411f900f01f60064019864900f223d47f88883111a293442c87ef20020e6c034920b25263ddc1b49019056a030406386bb022e0ba2151d037054640ec25f903c854712f4937422385960a8c20a841707960cca083c223032a204c40a880b0fee041c0c642bf88263f0a075cc3b06ee149c0758fbc85372f7c0588c5e83d7007c94f80c70a7203bc22a8b9712665ebc3d5858915aa5f020dfc3a32d6506b625697f483570c3ca50405d80ba007c98641a7915213ea0c0c04d252d05ee21381232a01054e2ca982a827f05ac70d4133845e07aa08bc11f004d04562cc83448107007c0414079a58a49b4aa380cf0dca01e2075c4c9145903a63e8842a819f106494f805e809b01341d89547258a2352026c3c70e8219bcba7882529861b94c58804d0d2101e62fe866e80d70fa445e405f9aca013625e804d047e104c00c82db0462007c1c3868f119204c408e86b52f56195432b865901d212745b591fb0976227c96284210b0e017c18383b10cde0e3c543846d00ce0ce438f8bc70dc260540df867280bf104c00c82db119204c432b804d003e5eac32a84210b0e4b14118811d070e1a3c24e91fb0c6a299c11f80a9035a0e3c067834d0cca04cc50d404d8826006420d82db0462044c9368d6509ce030406480c700be054c1c3868f119204c453389b50406196443682b5009a0ecc33281aa80bf0eac20d8d6509ce49b408984130462017c19c833b00d5017e20d926d0826017c075836480bf2a0c6b2404d80be019c20984bd09ce03242728079009a0454373854b0536287208aca670f5d01e620d84e700be019c2098231075601e4075c93d144101e61b2806b9be62bf417c405fa2ce045c209801908360b6c118805f070e1a3c6b288c9026204fc53384e701820324063861101d601ac1d589b914aa0d92035c6570caa080c43683b30e82199425b97df08520e4a02fc2db08360ca42df87b2809b017c209823f0526045c03c841b05b6) (ReplayFast.packedGroup 6 0xdac33f806125e6007c16e846b25d1081e1978715055e1e1c3bb87810ec2119cc3585ad09160cc419a82072e9a12f42ff8385058a0234aed94b7060e14041498af4870b5d3426d8385087610921c2c20705ba1a9c55989b313962a840a3802b296e553450143358f0e0f9a198c6052e990cbe3be8777144d0b16015918322d25e5cbed42af8efa1ddc236842308da5da423694af0efa1ddc1a887870032127423380d10e0a016433e841108e90ab6393808d00550a8e1c880952121058e190831f006501660b18f4d00b211148b64059a2fe058c7a6982d22ea11bcaa390a10c9a00f400f805904760b7487594551566142c12284bd15c210dc44187c72b9e45e426f867d12762a22140c7590eaa0cc2119cd690b462de46b68c7915c61ef42cb87908407122cb5641f7888a13b20edc47f012a14fa0e7c1cf03b604420dad715011a01a2084c1f703fa07fc0388109036a06320e2c22b2dc904662338422820761bcc3940bb8aaa1b8a05cd82f2e9a13e204dc30704060cb204ac3250955024e00f80ce81230f74c094053aed213e201fc79d2ce500ae816803f204e00ac7ba8445140a0182015c02b1e2600fc222902680570244081806d007e409cc17902b098613b4c17902b01264b147f7802b136e3ffc029828130fa1f7c3f580bb073602e4158900d204a08fca9395ab09e60f6c57d85e32065024601f9027258a3fbc236848108ee26dc81890291ffe61ac32b828120660b1426786270066192c53c900d305e13f459f403f807e3c4c0e28fef012a3dd40488233201a240c7ff4095838a3fbc01f8f130862025408c90250556403404d8501047e549c29a952509be487c7ff8281192d0716936803f1eea0ab412c800d00c2095c0e2833706da0a8c8129455055e403421295c50f821d4c1288884855b00fc7898f750206133423e806104ae071419b836d05460af4a2a8f57201a08fc55940959fde10c401f8f1308fa0ab4bde97ef050201847ff86590cd2046439b8094855b00fc789847d1fde10c425e84bf099640ac819867d13de53247718d03065a509a048c0910c9a0ab4318403f807e08ec7ff8045305a409ca93926f2052403481587cb205900fe11d8fff2a8e3fbc25e801f088a60b481382dd2052193401e82bd205a5154237843711061f1c41995cf2a6640ac01f867d09b61a3c9e28ab31366091421f840515c108ee9ba93bd262216fc16989f284471dec090411988b2409c08c84bd0d2a49bc3c3902b098a40ca08cc3d90066409c326803100da10dc44488df0232056c1408061066e3ffc3b087870ef24c44253849f0e2a116a08cd0270062193421b8883044640341ec82432f7a53cc1838317065e27bc25186952e9a099419a896d1b6e044c08c856f070a08ea251d033111e409c26f902b094618ac2dc969f205d088e1ec8243204e088c7ff828108b256aca938787097a126ca7983c5062d1166813847d20590f6603680610e6e2094b04434f8b3a1afa163c6bb007a4f520e2c657038909de13b962e858b122ca7842b78c421edc1a7426182d65c1211cc4b3136904f60cc8291058d000e09e8c27000609840018bd7185604f46138239155a58c459042399856000c11c813d184e1bec16d8bff0d362282130c58f184908e62998002827b04f460d8003185614cc0a78b20827b2c84615813d155a000c0bf8bd6827b156409e87a1172e12a209ecbd70ab212a4a3a8bff01de4e9c22a80031642169c114801f027a60ac2ed80ef274e11545cb801f04624a7c26c83d9013a125c463857708b104f60778c2b0006232c2ad8c0f02ee51bc118929f02220f640d787ac80075f24590813d155a000c1c88c2b185a265c1d883af046230146078bd702d25b7c60d801f047212a416d929f17fe092c12e826101b209143a09074847330ac0018c2d075e303c0b4839107621ef42b48fba827b000c61587bd185a146c2a54003964204f46078169045230ac3de8c2d01b208e471482db17ae2ffc1cc869b11b6098460d801f0006162c2d68c270dfe520cbdb886b0522234c60b861d07f602b211ccb21155a15b4615851b164204f460781690f7a2f5c1cc8790827b30b4383813d0c26093209ecbd7185a30ac2ac851b09522a4c4d28aad01de16b400f82311c520b6c09e8c25023a1c7406a9741058a216c39b900704720ada2acd7c918562c8411496f311a2239c3de8559155a0b6c93a8bfe8ab35f242ac456d8b3e30922b4c721184915664348c2a8a970e441d78b21181e2f5c03796fa829f08a40a7453396420e945eb452b97be2f64553852784562982136c65104d9141638a80fb0cd20a2433786550ca62244272c96d012d1356a3a82dc88672aec63b942518fd0b362568433003a0b346f9417f8a3608ac3dd806f0b4e0e94b72945d28161e6410081fd02fd019603282dc895312a461144d180c2132600f82dc837706ec8c044bb843a49f2166c2cd054112de2c58852896b4854c2944b38ee61dec2438884895b0b3cbb844878e724f12221c7532c1d03060608517165110ae3a9857e884f025c2db4319a316428c18c913a8407080c15a43e38ef61a2c380437d81de13d4c5d427b803e09ea1bdc33700c109ee1c88061278a0cda137c7370cd1092e162865d04f50846ae2829283d70b7c082419380e2089c46788d110161fdc0c982010625)) (q (ReplayFast.packedGroup 6 0x4c82011c9d5045e008c6588cd10a22019c66a93c5029e0b6c02f80cf01de2d14637801f0452390c08e858b301e031405f89330f1d053e0118cb119a22b2c10f876280cf008c65885ef19a2019c16d8b4503be31ba033ccd10ec62b2a011c023029e2964668402399a209dc66a93c5080e008c06480671681008e13b8cd5080e181411c93c50f821ef41178c6105ba3bec66680230342068c1398b41067e0a4c12e837685270b3c153874f024109ce16e86050472275406581cd12ce025416982730517035c090402393aa07c40f780cb01860a2c168896100460eca145c139072227540888933168a15ac6644277851631bc16d8acb04ee1d8a145cc6126f2246464d88eb03460fe4469828b159652645a285db045223fa145c69b0582557405585db01e109de2f58cc0829f334428485111972053c658425d8bba330210fc5e91981070e46788cd101620440c781fd038508462f68cc08207040cc388c7483f703bc00f8455274e1e3c24b84d92f5502a6054869481a70fd411285f31bda1e549dc40a99672034c20c81fb175221fc05441fb81522e9c3dc80d307562e140fd82db16ce1a6c2ad8ed883f7141454c40d381a607261f3801281a7101405440cd803e1022054cb7516a62ce412280cd0f82034c0fd8257039202a400183ef1f0202c42a28a98815308bc9e287c116a607cc96d81f101520cfc0d08da5042107ee5a98b75019a176c6b287c1174e591c1f3800315320fbc9c240d3819a359406941c983e61bbc00140d38f82591c1f380d2819b2d4c4b48407000603340588a990692035200ac2a1089e003400a80832f550336203800307f6104c5a980cd05b6034c12b800316ea2ce4122835b011a3dca066cb9503320f845ba8b53167209145b38291056621344238817250e21d409e97c3077e07ec5d081c105520c3483c825d1f2d012e02586e4814f0154a4b404b80961a5434e826506160352025c69d29d201dcc1786910d2a4b14a9382dd09fa034406686c90096084c10f8c550a1a0a4c3c384070bae029c0e48002843f1a54c1782dd09fa0344962821f0826142c22297dc843f0b7434a982f09fa0344364820d0d220e1c97440958f82101c25989b504fa3d84495821f05b100f604a81d2806f00dc01e80351f9905ce332892109d219f43728b6f2eae385201bc037216905be3df898f024104f69438875027904be151831881cb1edc15785a506ba036409780e5067a08a40b783af15b60d3c56b416f88da3a6c3db833d1572169402c816f2da2097c06088e3148a233a0b7c46d0b5d039623680e504ee143c0a7c01f2c95039623680cf045e0c1c47188cf1076053c3e18707123e0b6c042828b05760e240b3821702de05cc79483ff01ca3802145c5a508da097c14582f2829f238c467883b0b4a11b406780590b6a5b4412f828b029d04be2d282af06ba03643db846d070a0f4447188cf101623e4097833519ee59c40a7412f88da033c11783070f8638a416d8085025e44d42a0967105ad0f46157851519ea05a41cdd75b1a3d0e1615787b7067a2b3c0b4975b15ad0dbe9a78674855f0e7c1b783850b4a0aba1c2c2db15710dbe1cf87b70b4a01c428b948505ca100446588d10156036443a87f7062607fc100837f02720c3418f85c1291a314219ec5a50a2e064ca42433b818251d4559412f825e03b455743358dae1c8a0a7cc53165e31840a78c5e86631ce437342f398a60abe5978c4b18be08a472240cf8716033cbb4805f2a1a0dba11ecc7503aa356c5b9817f15bd056e0ad967c840752b431a82032956018c42042378aea122ca55801725ce1b2ca7d976908cd08762ba9265253a5cf4a5d8463067a12c4179415b911a1f9411b41378cae080a047c01f2601004e974820d0f822484009808f01a20b74364868b00d604dc33289650e560f3a09bc891012d023e00992e9041a248416e86a7243e49bc33e94551c2a2b5419d4013a5d20834c578af7136e4ba410587fd07164f143e0808f002619ac337976906a21cdc3a982af2fba12bc09b852b157631340588432811f162c0478013a5d208349e280d5124203443e082dd00c2120c364864f088a1a2c035889f0ea2004c3c4408f8b164f1406a89210f821e0c3c3877900c20d444428445011e2dbc33e80d309820d5a06ac01f00be0cbc3bc93c505b61f04030858b01aa2214464825081ab056c4e8897f136226fa068c7c1047a034416d805f04620cbc9e2877913560f4410e84bb066627f49dd80d50d69034611d865901a21a2c6b2865901a219ec16e82d3093e0182068c2dd05a608f40688668865f017c1f342af855e095a111c7730445087e271933d0c12571416783d4840f02cc05a80d880d71a2c3bb878700321df403589e3066a006416e92e905a61282035c3350f0e1df43bb878100d62d8416e84270e5e111c335406b8f0e4ba41068209043e181427384db0bfe1a2c19a820700321df43c085db012e263c047849d0916162c2d684fb084a4b741978331070a0e6c0358aec87370e6462f8bdf198e326466583e924a50e165df8bc517322a84b20406b99ea30546c4806b1b050cc605e8cbf0732363a035c0b100d50cbe3b1861f15362b0c1cc8ae8858b1ef430e937b0d590abea5b82590596003c22542078efa1ddc1a886690efa1ddc1a8878700321e041038a1301a2) (q (ReplayFast.packedGroup 6 0x34b406080d91026240468f405b9a5a030406c8b5d00b633b41bc8d1e81db08a430e92830841016e69680c101b2066420680c71a5e1f0c00d8d2516ba165c114816b130e21fc20286ed15b20824072861d248a233c46580e1117222fc68b8c8100b634a2072c5db0bc61e243a88d28818f34b406080d9003634945ae85971036006c6928b5d0b2e30bc467880b0f8605ac67f80c719da0ec41fb82ed07be33d456c8c5f073201bca3540c7803634945ae859702520d72060d86119da2d740638d2f02520302063c0c730c233b43e1801b1a4a44743028487278a230c22183af1a5233fc5b48cf4818f618467687c3003634945ae859704520f847168ef3072233d40638d2f0c0a121c12b844304fa33fc2779781122e21ac09c8360818f0e44060c01b1a4a2d740b5839a80b7027468f401b96ba006c02d833b05b9006e02d8ad9003634b411496a511a21fdc62f83a5098d02961d28c5e80b7006c696822901e2016c06793c51a5e317c1d2834f1a3d016e00d80f113fe007c05282db0182016c077837d049605d2060ccf51a5a0a1c62f405b814a33d400d8d2d01e2245429e80c91a3e016c50a93c51a5d029600f801b1a5a03c44ff8177014a5a944659287114a031c0238d170182337c076819109e9031e00f82db19be0304c5d8d1681834f349bb94030892097c147946f1d0e35f449683f924d502960788177008e2454064853d04260b6c388822d00b625741c6405b814a104c4fd4047803e592c42784550c725c0a00dc0f10036011c6849861019e33b49e280e51a5d011e00d8d090b4a08a40788ad90182317cc308ced01ca031c6978193090e098c30d8d290bba347a00dc0f113fe16b462f812530c233b4063801b008e123c327898d1c32230441c82dd00b605341b9833b0e59011e00d80f10b5a6184676812500c2104c16e833b0e7261843c280470661006e07885ad30c233b41178125003e018439c83af014a104c16d82b50036044c32040f19a3e03640788d2f0be60884275859f028e233c466880b116620445258cff01ee33b4a1f80e5024e157c6968d0919ea14742d6924681ef03640a382ed19ea028c1cc8c5e81e3036411080f719da053c07887bf0dda0ec44c3874315b2162c2d68d1f01823a6c2f6876f03ae186a078cd2d01ee33b406c85a71a3e051c4ce88cf1016057467a83ab2ff203c456c415d873a028a0a7c71119ea1c1406c81319a5a0e740b48acd26a2347a07bc0f702530e7c62f40f781b2347c2cf8307011a051415680f7075e33d40b480a308264d4440381b50f1a218c1ba813106221cecad08ff881ef036468f82fb1a5903ce9c5947302a503c61028c5e81d70fe477940c7873e2d72062c2070162344a05cd11715e900f60e9803d2d45000618b8001064a0312013c921305e13f427d84f90172388c07987ab0f42031cbab843d0826248407b80270a520b0c07584910e8503ae54385b100b2101457788ad1c1a365a063c0c716565d32063c9210dca2554b10826500d62c9205fc1630cbd027e51a82588137176c25e809f28a2101c9e287c1045e08e405f80c70136001419f80f103e2068425c93552b8a03aa04dc09f28a2101c11785db03de067c0f9892b278a02fc3e084b324da09f404d8b2718f9031e2ed809f28a2101c9e280bf0bbe3172061c1ff291902fe11781a5124600140f7409f897a29ba04ec1290f2606c204cc95508cd011e779809f0d990016002873903b2011c002986108f2078c0898171294a058498c926d039a0574a6e95fb020a0794a5f8391029e07e405e813f04661d7c23d8392800b011c0b881e3003207940e681d9018e04b4a528353000a02fc061809d01322a7c2be81a70a1605740d18b9f088261247b4887710a9001602380c7294a04b40b881e3003207340ec800505d6068c33740c78cde031c23d81d9039a05740b881e3003202fc06780050345031e0ec804708f209cc0898171076612dc0f181d9008e11e493689bd2bf600640f282690472031c4364273876607640e681e3008e11e44de95fb00320794a1b886d05a22572134c6f70ebe19848ec847b135d068ea5f849682e31d042d881e503c609a40d181712bea11ecc3085b684d307342b781d90222011c134812d10a20b72134c047039a15bc0ec809903c600641e388a708f616da130c48b0b6d09762ca9469262a054a123ca9f1095087e8e396d284230e7469b41fb87e6179a0d8c59104c105d60ba81b082c7058c17b41a38416068a092c0790249077e345827882cb145c0b241518aa205420e3c679085d068e10b8268829f11b44d0410d852a2cea063c2d105b9031618783271fd900ce50b976908d21cbc4b6400180660004186831680cf033c04540238046334202fc67727e207fc0e388cc8047017c66a802317c231841fa87b71462089406985fb14b214542848cb10462329465c853905b6007c077929f152231bc05580c70532219464d8ccd048e129450380f712b1017e630802317c20844668802317c2089402f8acb14b202c495988cd11a220443fb810d168a07fc062405f80ce09d4668802317c2089402f88d705c61874284858b2fb2603c0fd8cb880bf2d1440c87c104620fec1ef805f05b6007c077929f152202ac96e8197018b50bc660406784ea008c5f082251936066466085ed18c20fa45a2887b028e) (ReplayFast.packedGroup 6 0x1345a18cbf019a2b2427588cd102261841768bdf081e0142076c01b009a2d0c65f80cd159203b4011986117be13ac1fa928300a103b6647804d019a2b245a18227197e0e74b5840518bf202c4b92404d968632fc669804d17be051c0668ac9044e5afc2f680ed00a2082407881070046246c46788cd101620440ae8c8f2df232640cc829b285d041e07680cd02030ec400940f199a603b40268bdf01e22d0a076c04d17be32fc2f696bf1686051c0668ac9044e0f841fd840519320a6c63f819901da2404bca810707fa1e2c13a880f0202323c1d7870719dd0146669804d17be1f045a1841d00a2008c43f80f198fe06d41f78c5e80a30e44669804d17be32fc2f696bf1686051c0668ac9044e246c14d81c2809b03345648b43044e32fc88e96bf080e08bc77d8ccb0bba014430d88cf1196234440588b3117e1fdc0898caf009a31fc0a48931024e08040fe8c8f135a3bcc01186d92a6e15843c985c4809b03345648b43044e5afc65f8407045e3bec66585dd00a2186c46792e910fe0eac026802304ea03c2089c05116865afc0668ac9223a089c65f8407045e1f0477d8ccb0bba186c0c98ca311a21fdc302823900360b740898cb7285202ac5a081f125b60cfc0d0829306ed044e6658cbf019a13544ca91d70a3e331a028c0cd080e1f044e889cd00a2325c302823905ba51543538457051503ce2f084d280bf17cc02f40f18a8e323a066c0f317be03c46698b43003603343db81131c52008c16d943f0b4e039c6368c7f119e232c47c887527de326417696e7191d044e0788cd301e62f7c00d83f516860e44b648cbe819b006c0798bdf01e2334c2f980f3022603c46698bdf07ea04a440888cd168603cc5ef822101e2334c33a858b019904a607983f72bee31fc16d8b4317be08840788cd3046250ec0fd819503fa065c66580ab0eba104c20b943f0666008cb5f8c2f06ba233c1ca880b191e063438381cb0719044e16d8c6d01e2334c0798bdf07ea2d0c64c819927de21f440b83bd197d03ce07983f9003603c464c840318fe334c5a18cbf01ef1b6c9f340f381e2334c5a180e51c520f7c011801b045203cc64c874907d65e8c65f40f38f3a08fca2c40f1968608a40788c7f003632fcb5f80f317be0fbc2f681b507f6326496080ed0332203c3c5887527d60b6c63640f381ca4f12078d7f901cb024c06740d58c5a46c2063c0930dc9020e97d8060808301040418a9724c5030602095c8813b0e5c17f40938182024c00c80c7070e02741db80d48127031c049873901ca1bda049c0c7070e1a3c06380e5070e00646b28e1523ee024a072c01901ab19a456a8657194e0cba063c09d01820f9a062c69b009d030604e801f0182543404e801f01aa102424591c481835eac35a82312cba0352052c01910dd0276bab9833003e0554128866880b71cdc529826e807f1cf498840258256513a00dc05b007e347c0d9801b1a4a2d740b5809d18be0094676839f12620ab440383af10c60b6c67a8a5b19bd009604e80251a2600fc68f85f700b62d740a3801b1a4a164411083b11c525fe41fb8d2f19fe19d49418a4a813b0094689803f1a3e17dc5ae8147003634942c8822103662b6427880c50c36233446888110fee49dc56e405b804a344c01f8d1f0bee2d740a38221003634940b58d2d159a054c9a8976f119a0e441ce8ced102233d41768cff0332292c56e8d2f2ff22b62024c365005500fe5ae801b1a4a036401f8d2d30c233b40248d2f223a121c13193c51a520ebc67a8d1f0b2e05ac49892571221012606c803f1a5a61846768b5d02522d7406c803f1a5a61846768d1f0292012400d95971a49012601280491a2500fe01f80d8809317d468f403f8036349437d8b5d02d608a43dd803f1a5e012467a87c10e6a33b4ba18d1e809300fc697911d0f762d7411480251a26006c692816b1186101c69485df0432097407981390da60b7c18d82cb19d900fe3dd8b5d0452006c6928599004a344c0b58a690bde233c47c81bf19da100c01f8cf5073a03cc10c838f04b900fe5ae80251a2629a400d8d250b321eec46788f9037e33b445c85730892232c45f85ef045205ac176873519fe1e84206803f1a522494a24819d1a2e126422687d2807f006c6928b5d0b321eec0128d1314d2233c47c81bf19da1cd43ce83ab117215cc2248db10a3a1c54b399519176a029402c402596ba006c69282290b2e009437d87bb009234bc68f84eb0daa2854bb79539119e33d4676839111720bb46d881b119fe1474694860d01b26164300803e8093347c02d80250f761c545ae8229003634940b589ff2ede16c467687c1080a0274461875101b204c43c493512cb233d4375804913fa0e441a38388813b2d74012801b1a4a1c542d8805b0b2e34a491c851f0bba33fc8ee98350c21016e00d8d25004a1bec5ae85970452176c2ff982b1a3e34a446788b90361009600d8d2516ba165c0b58d2d0f86030406c80c71a5e009467f83fb00b6176c2ff8d1f1a52066c45b9313119e232c45c88bf0139016e3a980d916ba006c69287890dda1ba468f968f011a0ae429696571a5100960638d2f1a5a030406c87c3003634945ae859702d6066402d80f119da101437680e51a3e22dc69485ff004903c669680c101b2006c6928b5d0b2e08a40b5814501e2202c094818e81e3)))) (q (q (ReplayFast.packedGroup 6 0x2c44113806f254a1fdc46896a51bd261846b687f510162dc49eb816901da0ebc6c7404f816a37ac01480151622013c6b698611bd203dca3a804d1bbe05ac0ee404f805202d46f587b7002a0b7400a8b1128ea01346ef806f1b5e1fca014c015162200a428b8db4805308bc05a8deb002a2c4407b804d0036013c5db806f139600a4a3a84fd27665bb424c8de501e602ac2f08747119604e445f80e5293604ca014c029080e37aa014c7b70ec20f8400a8b110a2e36d4289800313960fe4201801b176e104c6b680eb018a07449d9947509fa01346f296ed093201bc2f0802901f60432062cda10e9208bc00a8b11045629f440e8197033a379430080c5094a091c06781ec821b0054588822b0c3a232c45f85c128923682051cbb71bd25ad440d80e71b42233c17683f71016363ca6f839d01460b7c1aa410787f6014c97440fb8f6e005458893d71bae08ac53e8139176e032c6da80eb031a202c467861d0bb617846f280c5094a091a075cbb702ce05a40b58d8f1bbe4944c0d845531962c0c30080c4819708ac28b88e303ae0dfa055c015162208aca3a8ddf276605ac6f2818d0bc20dba014c0151bd60b7400a8b11015603ec00180ed01d636d49eb8dd7019603e4353802909fd03ee2898b632e61032e07680cb002a2c4403680f727ae375c622810c81db1edc07640f7802a0b72076d3c51bd503ae055801516220b945db40e5819603e4353810d243e067c26e81ee819f013c06785db03d218547168de8819f0af4a588da1002a2c4453e80cf1bca4f9425286a312e9033e3a48291044e17840ce9013223605f440e404f809e02d602993c4809f01340278d6d002a2c4400180b51bd60fc4c28884d0ff2000c00a8b11176e01bc289810a809f0134001869530c237a400a8b110f821cd45db8d8f0a260a1a00ac093009e005434a40c7811a27e40154015802a024c027c0cf278a5fe40268d6d011a27e46d7802a802b37ac00d804f002a35b404980c7019e0394c308e29187a0fdc61797211b41039606780c7176e37a42db805901930e9402640158126005203ac413005500565db8db5018e033c0728c3d002a37a42db80ea802b0324183801b0462013c15e8bb70f860134042827b00ea09146d08015052241e494b8f3a81cb2edc1ae8daf0099031e5db85a51b69031622a84a515cd02de063801b176e0af40278b11278a0bb4974804d187a3684104820b018a02c41f49723016e21d40728de52c3e49a40f58de881cb1f0415e804f162229f43a8870f01ca375c4e580e10706176c4bb40e58ea20af40278b110d4e32044ef80032d6a144cb1d40b787d20af40278b110fe2203c9a580b71c82272c00193b31bc9031e0e893c505da4ba4bfc8c3d1b420824588801b0522037c1f480b1027a4c2c3ec880f1bae379405b8c81000503160cb81992df23682054d64916ad0286029806080cb0ca4a434053870e014c072892100f20be453380a9018a031c39887410436385424e874d0ea21d4cc42804b00ca4b84aef850308520ec40818c031ab2178c7b54065870e039449080530152031c70a988505f2086c3a987510b7e1cc424e8d6501da0b7403284e9113e126c05082d881db0be4054821b0ea61d34398849d070e03944908e150e821c540628a6700f20e442228503075e0ec408182ff1ed23c1c7b58f2b1eda3d1407b80350a9a0922063c2f90152031453380e5012e19ba062c77f0ef2086c44240a985f2299c6b29769018e1384062405380a6031c6b282f909c2299c05480c588262c92054c0e500a60be4533838712423854334865509c9014e06280e515ee014c26b80a8818b03944e140a9818e2bdc16e988528a90256714801280ff0e4403f839106f5022e1f983b880ff19acbb4870312da004a025d3c5090e106416e866b1aca0e1c32c8605080e09f404a8215000a07c2024c08d115e00aa023c3a30091000e6e480471b5614543de8ca9009634340548daf00fe031411488e31abe5b94466986101da1e54478800300423732025c0a9008e36ac025808b160214646e4408b808e36ac0258a631b92141c1a48dbc809732a40238dab00ea012c58080cf003e3d2a025cca9008e36ac03a8d0d01f6022c02580f79e96104c03c8f5305623caa025c047195236ac03a810b0ff223ac3578dc8808f024c02580471a1a32a46d782450152024c580806f060e3474078cf4b252e4272023cd5f008e03b66e480a9195208a43de80f11602013c4c38f430d36372c1d080ed2dc903c66e48405015232a407d817f0202372a023cd0d1abe02a46548dcd1b92011c580817f2796372cc308002808f37246e6804f008e61841d880ad1c520a641fb8d9a808f3724027869b015208a46548dcb07420e944848a73041e0b146c28dc51b7a02b40bb8046818b372c05483a102fe08a4b7280c5160103b66e48d1d035a1454c588dab0152112422a83a50c7a3712039c85501da01d40398a9c81db2b140388b3c80a7621402940eb87460162066c06b0a6d01161da80cd008a007c6c88695018e49bc49f8012819b0d5c34a40518476440a026c04d168632fc0288c8f02d203b463f83952eb5014662f8b43009a03b463f8cbf09d6233440885eb019a2b241f880f70c2a014464c802301d62f7a076c04d168632fc00d80ed01e2008c36a93e705da3262078c0ed0036) (q (ReplayFast.packedGroup 6 0x16b403040498052000cc2988d10fee1f0c05e804b00420ec4023804903a2013c28d810b01622f6ca3a8c1d30c61af2027c04903a2146c29d87050b16279c9be83d70282591468a40498e0a146c34d80df1c1a162c9be955d110201bc51d40478006012c014804903a2017c023804e80bf146c3de8b231045013e28d87bd256e0dc4c294049800600a428d87bd00420c1c05e804b08ca1f0c15e804901b2316468d8371015227d44f8816b30a61fcc9eb88cf119623441cc8d15101621d43fb8cf10d4e0634087810b05da0dac0a1813b03fe036c06e81b919fa1d143e787cd07820f0c42e884305d218bc14b40498042000c014851b060e02f40258465008e266c5ed8c39164601bc0b59853119e234440588b90fee0634087810b01b60374057817b0ae21e5cb72404780420ec400180bd00524f2c0588047242e4e1403783e10026330a023c0210006012c05e802900f64f2c28d8a3b1c1612d49a54021800602f402580290042011c6038c39164605acc2988cf10162f6c0378b70808f012c05e846500060084014808d008e05146b4859730a623443fb851b07024d2c39340478052146c3de80bd008e0e441d7856b027e32ec6b48e611a35011e05e802b008e165c0718daf1ad1011e28d87bd017a614c46788cd11a2202c40887f7008e50ac4d680b118b1011e0ff8201031a01bc07e8c79038248d41f083e50bb6178c64a82b91979008600180bd00961f0c01487bd0a3600846038bdb00de36bc19e8c1d0b5a011c0e883d7116a30c2023c0df0d36146c03788808043014c01080950042012c0468003017a00a402393cb016635c458e8068808f33ac0458d228043000c014851b0f7a02f4025846512420f8401083fb0092013c0a087271a464acc41e88d103fe1fdca158046809f00a4025800307c2248405e846500420fec02487bd279602c49c282e51b72030c51d4049988235842ed80ad00be08d2010c029011a00842058c070a361ef438280bd0f8603640248c1d12ca2f6c090806f1b5e091434b828d0d6501263de80bd01560cf2010c3e10052146c38280bd0f8600841d789f710ae49442c585ad053e0b7cc2988cf1196234440588750fee01240cc83c90e8a1e5409086a703a2037c164404987c235446cc814500e2042412d8cfc804300a405e851b004235446bf816919fa398464a402187c200a428d80bd033200840a2804919e2096c0378c8a809302f40a2839500e900863de8199081a146c6a5816919d602c46fa82e5104207446ab80e128ea358a001c029009611945588049162a000c45780a3011a01a40108b0d15ae0214069817713961454c658af8804317cc05e8597185e23344788ad700421e54162400395ae0ec40258ab100922c542f980bd08ca00a41fa80d30bf6272c28a800315f2013c1fb8af110360a642cb81d128ea2c32027c7c3083a082cc658b0d0b2e206c2288af1161e1294c66404980920fec080804907f6012c558808d115e2b8c03483ef15ad01260258ab115e201241d8804e809302344578ae307ca01a404283af009236bc562408595c602f4575839508260122025c04b158a012c56b986115c61f0c6d78245010a0fe420384132c42095c05a80b78e0e282a05acaf115c62bac17f82e12111012e0428921009602dc05a40c3817a01bc014851b0f7a1f0c6b88daf0fe6378c2d688b51bb20f5c16e40b7880e0fe41f080bd00de00a428d98610f86014c05b955d0f2a030c99f8d228187146c6b08d711b5e091407840b7ac42255401487bd016e19845158daf02421fcc3828878816f1a54a2b868e816b00a428d80bd044e02141f083f9080e3164661854f1ac251b434a85db197a0a049d993b51966126417a408580a638b2025c0850052012c3de80bd30c2146c1138cc318b201cc63c8c9f07e20cf406585a5064e5b943ca82b6810b00a405e806f010a146c01498611aae36bc05a8d04810b02f4c3087bd0f860cf435e8391073236bc224808516c2352c42b85ae816b1abc122828c816731040a28d70815736bc5ed40a395620fcc571405fa7524eac24c82f51861011e0148c591b86034a00ac015008e37a2014c029187a00546b6804d176e36bc0638413036a0fbc00d4015976e00540268b1100de02cc0558deb00be37a40148c3d01461b4c10840b3815637ac02f8de9009a00a461e80151622363c5db83ab05da36841f681990e9224d46ef925105be0f0443e88d301cd02ae02f8de9009a00545888bb700de10140558d8f124e08446da86d3012d02ae20283ab016d017e00a805f1bd601ee202810080bf00a461e805f07ea006a02fc0151622017c28b8db513961edc03d8003005230f400d82dd016251d49d996ed272e379202fc015162200a461e805f1a3d01ee0148c3d0be2005458880b3009a0ec45db92190f6e37ac027c4050129011e00d8029187a35b41f78bb7011a27e40234029976e02ac6f498611ada1f0c03d8deb0f6e013c6da8029002a2c44471807102ca232c46880cb07220c3443a87f7063e021418980c31b4102ae03d8deb009e36d400a8b11176e01c4064816480f7013c6da80151622012c6f487bb278a0e4419e8bb6809f2edc0278dd7002a2c44113802914fa013403792a50fee2344b528de90f866184055858b2dda014c9e2876d10921bd403086c3305a01ea055c029002a) (ReplayFast.packedGroup 6 0x3ed4a5b8f7900d23ea4141815b009e3f747ed808f1fa6195c245821c811f15743248473129a5362034c327255d013e7da94b71ef20c9c016864900461524bf8871508da01a2014c28308e600a2011c0230062013c7ee809b1f6a1c6c0c3808f1fc1026e018804f1fba4a8c0c08f79030a3c1a027c04f296e00c2034d3731515013e7bc8031000e3c1c0c180791f6900c6011802d08623e1c01b864d00a63ed41d283a304a620bc445804f1fba001c0298fb51e0e060c7bc802d00463e1c3268431006e014c7da83a50746094c417888b009e3f74018938d01363f7c034882710660e7438a80211f22080c7e9826b26223e52018c069005a008c7c3864d086200dc0298fb5074a0e8c129882f1116013c7ee871508da00c4783818308e60084a7d8f791fa652b47c84031805a008c7c3864d086200dc0298fb5074a0e8c129882f1116013c0184069805a008c7c3864d086200dc0298fb5074a0e8c129882f1116062c614404f8b5216846144023804601a4018c0071fb9008e0348f07015a014c7da81831ef23e1c7da8285005a19347ee80211fc20c94008882d11be008c39e872f00623ea405789a71fa611cc52785571fbe626402740af9fc200b42188fdb1f22575a018c0211fc2004441688df064a0a14016864d006210c435d81ab04ce155c7c887611fbe080c7e9847329e612f434640239f6a3e1c1428022815b01e47838fb5030652dc7bc408fa5423de2034c063005a15440298fb5030e06247bc8f07011e3e1c192805d0d8e01a2047c0531f6a062478381871ef2023c7ca8fb5005a154429780c11fa63f0c238832113a62e947d4409186560afa034c1e11fd500b67e680ad1fba02447bc802d030a1114783402d81223de40568fdd00123f8403480af1f0e174c325802d00a63ed438d8340815f4b147e6409181223f32056c0211f9a02b41e68f86815b3f3424885b71f9a244c1218fe100d23de43f085d3105a111478388710e2a1d047da8183075100b609c8a6d005a02aeaa38f0681530d5c00cc68b0f0600641e940a38f06004a002c0050119025604a89c315ee135c9cd409795ca27b400d4035927a5d5c01a950280e701cc02980090001018e0048fe0805f04b419c4005805e001403180ef25c500be002806305ba03e49714005845e00bc0f18005039a38b40518110805f08bc972811d124200bc3e184170f82106c05181110686068404b845d16a1025e9ae86f70236025cb108637047900be054802f015238b409b81ce8153014cb2381cf014715e42d84091812a0242009c09300a6004a04ac05303ed0246c56800c8117284c9c78250810b0034039c053088a244c0304071801201c2034c069001a014c96297dd014212444db4071a19a3db4142918280d3111400640358a460182017c41300d10036004800d224e014c33f868f0d2201ac308849a801b00d48c7807f0cd200d48c7807f00a645a4038807300120a3c00690b5005e08ec00f982d21f2001c16e91a714260af416c80f500ae20d4af18fcc80ff1954329896d306500be0298f5b00c2014c8b4800d216a00248db8011105a237c017871500e201cc192864b08721cf4397876109c6099cbe686bb23625cf48a34071801246dc01a918f00a645a400690b500e21d843bf877906a201fc38a87071b465d4c3a18647000e1adc7ad802f050a099a03fc035231e01c403ac77f112501c614487c3016d00d601a8761001a42d400491b700a645a418e82ab07c20a3c038807503aa4c441af90f904fe093c35c80d480eb0f840344071806a014c38a8071019a46d2038c00d216a0aac00491b70c96014c8b48715262243e413f8981105e1fb4413883f1d8a006c03891ab2a1a49bc7e68037097a5762038d2cd11d20eec34d8070806b003485a800905560f8401a8fcd0d2a60cc27391b500ea19b403dc093012d01d68db8765087246cc7ea8d22806b003485a8009236e095441787ed104e223c01a82ab0d2a006c25e95d929ae46d426d91ab2aba1a64a6a4073801a42d4142827f1eb64dd487c40718e2e1c6490e400d801a04941b68256801b0024006406f8f0616ea036c36706c60fdca5d400d84ae551c03c8069262249b4a5b82590596209456a974f0cd2003c32a800d00da0b741ef86b52f561e74048406d84820b64182820d14ca35ea006c0690cde09640068825054a0b6c04b406980a6012c7148b6108d2014c04a404b80a638a416e804b020a1f0c029841d041a002400c806900c205b433f863280d3014c04a843880971994004801900d201b4025973d29761a8412684670b5a0a04a8e404b80a6002404a8e29009e012c21c805e80db014c173406980a6002433287c3083a0824714804f009600643ad83dd00d20a74b9e406980be2c2c233405f885a000a027d4b70012013c1d8835f025638a400981c70d1d013e0298e548097014c9628e29001211140fb8061122601fc19683670056040ca5780091ea23d247168e291e9e1d940de8013181900260048669112260ca004c00900a600842684049808a0182004c0490cca1ca415e80091cae24da024c0530042011e1c58060805309acafc94d880431cdc4488336800700841d887c3008e000c2c584f70ed9000e01083b1008e00a43e180bd0096000c02f804f0a361ef4c2988d10fee4f5c08580b1009230c202fc06d00e6))) (q (ReplayFast.packedGroup 6 0x1dec3bf80108017001c034800b001a1dec008c7bf00f50036024800b00a601ac25e804104ae0174026400b800e0124047805300d6007cae9825701221054083824524d614fc049400780a6008412b803d2ba601bc3bf8779001611b400387ff004a0e2c20a821f0a4a0a7cbc28086800f01bc01e80490d16002c3bc877f04ae01042c5800d0f56243c0038044801b11b408c400b807a01bc3bc877f00420124345800b078a0204256809e801700f4037840700de008401e801100921a2c25e87870ef21dfc3b095d304ae010400580cb01620d6400680c9300e1eac487800714fe53cc08b90cd01d21adc03c400780a6001a005c021007a01bc0088049097a1e1c12b8053001602e488b802503760362005c00b012e01bc01e80490ef2095c020858b006e035418a808d05a600ac79a804a806f00f403a806e8023008401e95d300de014c12b87ff010a0104012812b0f0e1de43bf8761009212f434580c90f56243c20a8011080e0d64274803700e2001e00397dc80e3002c3d5805300e2433486590730c92155c6df88831066022403c82bd0d6e54cc4a790bf0e2a0982038d7bd222e0c94249406f866e0102026c32d04fa10ac3c4403d80920134b10803d00421a3c0aa95ab163e01942b3807a80cb11a4020404d84ae014c01e802100d626d4026874d00ce1d4c04e8303001e00744af827100c50136af7803d80420104ab2803d097a017201ec77b127a0104ba680bc80430084029838b007a1b4c12b8071009a01bc8f4404d8082162c022403d84ae0134010838b0082162c029803d2fba0112026c9b700430084020804d01a210e2026d31100410116025804c80430104010804480bb02a402d404580821254022404b98ee149c02e404580a6095cbee803d0082162c63b804d00ba1a640e2404180a601840228077091e018ca2a80a700560194020804a80cb014c334828900fe0722022c04904ae0114032805323da000403f8073025e01ac0f395ab081602ac20a82130c520182039c05300ca011412b800123da01dcb0180530bb647b403f80730092034c33440778cde0e2c02280530115011603780450b750196032807706025e3417e805300925884035861080ef014c04d806080cb012402980650c6a588405a866880cb014c030809b060601941fd804480cb00241268288808f014c02340598c66018a02bc053041a4ba2028c04909b65b1a024c04904ca53a403b80990a6d01260298048808b014c0e440398d1e5d5c4e3402d8dd21dcc06380cc805700240298007005611140069547300e00b402284bd00ca00e40db827f00a201640f0805702a2061c35b86b90716026c82c9005091e282497340598476441202bc02d088a00340328045097a00e40db9547005609fc02886a5111a1f5cc0381e10e3605441d386b906d2000c9ba81d500da440201cc445001a01940159547300e00b402284bd219a3fd486481870072078438d811f02464ae417790c70d6e53b2015c0072a8e011425e8445177a003484e8063057a1a9444188330f8e00ac8c18059047660b4873917300ae09b4328847106d2114c05d917d00da499489a8115058d00b618392970ffd008e0168022803f007c04a4097803e025a02fc01f00bd035e00f84d48007007c0014099805a0262041c01f0105009e00f802681ab00b40b740d3803e05ca067c01f2b8d033600f814a8197007cc4140c9805a0f2a063c02d07c5031600f84268187007c1a640c1805a077a05ec02d03e902de016834a80ef00b403b40b5805a2dba059c02d0bb102c600f8606815f007c23240ad805a198a055c02d0ee9029e00f8ae0813f00b44f1409b803e3112049c01f1395024600f8c96811f007c559407d805a258203cc02d12a901a600f8af680cf00b406b4063803e0b7202ec01f1575015600f8af2809f00b43234043803e2a9201fc01f162900ee00f8af08067007c55b402d803e2482014d6d1138a401c31d86430869008e37889570445007e0298093003e018433780330e7a0f7a008c3c50599002e0048fe1007600b40058f870c9a10c401b802300863c1c0278029007e0a140088fd3105e5ae43f18f9500fa11b433787150681013e0048fe100163e1c19280548087132401dc009005a002c7c3803b1fba010c7e98471009e3de42a98c29111a20c47f087e10142014c11d86c680ab02447da404f8076028401d80431fa60af402e8fdd00163e1c7ca804f00a61b1a027c02d08e2002c7c395332e1220dc2b1856511163f6c61494170aa23f82021c03b00a660b4030403b80761d0401d8715009e010c783802d00163e1c3268fb500423f841928011105a237c11b80ae808712349728f7900ce3ed4010800b1f0e0c8c016864d086200dc0118fe10a62010c7ed404f9fa600ec0058f87004600b401087411fc23ed401f80071e0d00fe23980a6807709840058f8700463f4c337846d004212547f08f0700aa525c014c0531f69002e03c95471e0e00a404f802900123f840278fdb005a52dc7bc865900460b4c12c932f024a002c01f94ab1fa611cc1a283091f5100a60318f95296e3de47da802d011e0da401d80071e0e00a47e98657026e122c15d866c8077023cb68802d00463ed4a5b8f791f2a01a47d483270c9200ec7ee815b0e363c1c29892971fb603fc17892e6811f3e54055802d0046) (q (ReplayFast.packedGroup 5 0x11c22a9688800300140238003000e00040298e190b065024a8180a12a8e623c036400780c60014b108001000e100cc3094e3001200341c5400980a603140304007800600040038049000a56acc1980532eae02b4004800b045e100ca9a81f3160a0182005d62102ae056497f8e470cb500260028003000216b402d84030189001e00295ab136e000402980070f426162003c00105b2084c03e9506800b012400c805300021014974820d00921f040358003014a631400340018092000c002868b0002002c22f806708c200243e0800f016d002e06680008013035c00040058002035c03240038016000c03280012c425d5c0aa8039041a002400280410a464b2a002c00300160012004c00100a610743cf87c3004601ea001c00b2c42002c00a800b000614b4c19800901421114334805f01366184a31400d880601ea005c00b000e1e0c0068011002601243bf868b00a601ac308849b00c651541d685aa8027121401340118b5e0032007c6a700c5003600584050081002e0098007001616c4023400b8092015c029806b005a0f3c13e98a8800f0004029800680070124029806300064ecc0008007880a0722001c0032c420554347867d0ba1000e003800b009218042ff801b01b2018c9d9828900060dc411287bd14c22d5467d8c7b1a31001e0248007001a4ecc000400b8016003c12c8017009217fcb10800b00224bb48038053006a014c1b18004802f026c005c0490bfe58849738017003a010400f95470012002a00fc0a1003b01242ff8014802f01242ff80150092180402980828017012426d93c90bfe180427384e100a60d9c1f0800b002a017c51e8a1f0186033c0184015887216c2008c04909b617fcc19800f002e02ca006c04909b60fdcc664007809217fcb10860109b6001c0d493c88017012430085db0f765eb4057800b001a00446f58763007d0046008876300665f2c021401198925f2c5e5400d9b4e1d8c02a400b8c3a2334478871526ae1dc49bf87950daa0054aae803a800f1d740d792e700a21752002c0650082000406684550b62010403280010d2a0334242800508aa588403193b309fa14b426d8543000500160208001000a0332000c041066e001c053800700d2028c00580530022095c000879b0092001c034800b0022014c12b8001082a01ac0068021003e13a4014801d004900a6029800b000e01a4024825700d6007c274801100021054345800d004201fc027889f02be00960298001000e007c04981db083e00bc09a82d505a6044401494dd02f10086345807f009e0104006805300d603042449603137a148418a401180a602fc9ae91ec801b) (ReplayFast.packedGroup 1 0x8005066d00060028003000205dc10b80532b561a3c02c80608003014c03080030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36414 : (runProg 6 (evenMask 217) (s36414,get4 s36414 0) p36414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h48 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7057,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R Z4304 u86 86) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1536,(R Z5095 u106 106),Z1536,Z1536⟩,⟨Z2383,Z5988,Z2383,Z2383⟩⟩,⟨⟨Z180,Z3620,Z7196,Z180⟩,⟨Z973,(R Z4668 u106 106),Z973,Z973⟩,⟨Z1836,(R Z5233 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2738 113),(R Z6324 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z360,Z3866,(R Z7377 u104 104),Z360⟩,⟨Z1285,(R Z4869 u106 106),Z1285,Z1285⟩,⟨Z2029,(R Z5373 u86 86),Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z6716,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z576,(R Z4124 u84 84),(R Z7669 u104 104),Z576⟩,⟨Z1376,(R Z4977 u76 76),Z1376,Z1376⟩,⟨Z2236,Z5592,Z2236,Z2236⟩,⟨(R u118 Z3220 118),Z6906,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7102,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4358 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5154 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6068,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,Z7233,(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R (R Z4748 u76 76) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1894,(R Z5271 u84 84),Z1894,Z1894⟩,⟨(R u127 Z2847 127),Z6456,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u76 76),Z7439,(R u1 Z414 1)⟩,⟨Z1301,(R Z4912 u76 76),Z1301,Z1301⟩,⟨Z2095,(R (R Z5401 u86 86) u106 106),Z2095,Z2095⟩,⟨Z3094,Z6751,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z646 79),Z4172,Z7718,(R u79 Z646 79)⟩,⟨Z1409,(R Z5021 u76 76),Z1409,Z1409⟩,⟨Z2258,(R (R Z5690 u106 106) u120 120),Z2258,Z2258⟩,⟨(R u127 Z3250 127),Z6941,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,Z7123,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4412 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5177 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2537 113),(R Z6144 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z277,Z3735,Z7260,Z277⟩,⟨Z1142,(R Z4775 u84 84),Z1142,Z1142⟩,⟨Z1926,(R (R Z5296 u84 84) u106 106),Z1926,Z1926⟩,⟨(R u113 Z2943 113),Z6536,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z466,Z4028,Z7583,Z466⟩,⟨Z1321,(R (R Z4932 u76 76) u84 84),Z1321,Z1321⟩,⟨Z2142,(R Z5488 u106 106),Z2142,Z2142⟩,⟨(R u116 Z3117 116),Z6788,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z692,(R Z4224 u84 84),Z7762,Z692⟩,⟨Z1470,(R Z5045 u76 76),Z1470,Z1470⟩,⟨Z2304,Z5791,Z2304,Z2304⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6984,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7158,(R u65 Z126 65)⟩,⟨Z922,(R Z4580 u120 120),Z922,Z922⟩,⟨Z1809,(R (R Z5206 u84 84) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7331,(R u15 Z309 15)⟩,⟨Z1236,Z4818,Z1236,Z1236⟩,⟨(R u118 Z1967 118),(R Z5325 u86 86),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2988,Z6612,Z2988,Z2988⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4070 u76 76),Z7639,(R (R Z509 u76 76) u106 106)⟩,⟨Z1337,(R (R Z4951 u76 76) u86 86),Z1337,Z1337⟩,⟨Z2162,Z5557,Z2162,Z2162⟩,⟨Z3177,Z6844,Z3177,Z3177⟩⟩,⟨⟨Z713,(R Z4262 u86 86),Z7839,Z713⟩,⟨Z1500,(R Z5071 u84 84),Z1500,Z1500⟩,⟨(R u48 Z2351 48),(R Z5841 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3355,(R Z7021 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7063,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4314,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1545,(R Z5112 u120 120),Z1545,Z1545⟩,⟨(R (R Z2396 u106 106) u112 112),Z6008,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3637,Z7215,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4700 u120 120),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1848,(R Z5239 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2745 113),Z6348,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z375,Z3875,Z7388,Z375⟩,⟨Z1289,Z4877,Z1289,Z1289⟩,⟨(R u48 Z2038 48),(R (R Z5379 u86 86) u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3056 127),Z6726,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z585,Z4132,Z7681,Z585⟩,⟨(R Z1389 u95 95),(R (R Z4984 u76 76) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,(R Z5629 u120 120),Z2241,Z2241⟩,⟨Z3226,Z6911,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7109,Z35⟩,⟨(R u48 (R u15 Z765 15) 48),Z4370,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2513 49),Z6084,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨Z244,Z3684,Z7242,Z244⟩,⟨Z1075,(R Z4752 u86 86),Z1075,Z1075⟩,⟨Z1901,(R (R Z5278 u84 84) u106 106),Z1901,Z1901⟩,⟨(R Z2855 u120 120),Z6472,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3986 u86 86),(R Z7469 u104 104),(R u65 Z437 65)⟩,⟨Z1305,(R (R Z4918 u76 76) u120 120),Z1305,Z1305⟩,⟨Z2125,(R (R Z5409 u86 86) u120 120),Z2125,Z2125⟩,⟨(R u116 Z3099 116),Z6755,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4188,Z7736,(R u79 Z657 79)⟩,⟨(R Z1420 u32 32),(R Z5027 u76 76),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2262,Z5753,Z2262,Z2262⟩,⟨(R u127 Z3255 127),(R Z6964 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7131,(R u65 Z67 65)⟩,⟨Z877,Z4422,Z877,Z877⟩,⟨Z1765,(R Z5191 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z288,Z3756,(R Z7273 u104 104),Z288⟩,⟨(R Z1154 u24 24),(R (R Z4781 u84 84) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1933,(R Z5301 u84 84),Z1933,Z1933⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z475,Z4044,Z7592,Z475⟩,⟨Z1325,(R (R Z4937 u76 76) u86 86),Z1325,Z1325⟩,⟨Z2146,(R Z5493 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6818,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,(R Z4230 u84 84),Z7787,Z696⟩,⟨Z1480,(R (R Z5054 u76 76) u120 120),Z1480,Z1480⟩,⟨Z2330,(R (R Z5799 u106 106) u120 120),Z2330,Z2330⟩,⟨Z3319,Z6991,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,Z7166,(R u65 Z130 65)⟩,⟨Z940,Z4604,Z940,Z940⟩,⟨Z1815,(R (R Z5215 u84 84) u106 106),Z1815,Z1815⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),Z6252,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,Z7337,(R u79 Z328 79)⟩,⟨Z1259,Z4830,Z1259,Z1259⟩,⟨(R Z1972 u104 104),(R Z5332 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2992,(R Z6633 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),(R Z4086 u76 76),(R Z7645 u104 104),(R u15 Z518 15)⟩,⟨Z1341,(R (R Z4959 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2198,(R Z5566 u106 106),Z2198,Z2198⟩,⟨(R Z3199 u54 54),(R Z6864 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z717,(R Z4278 u86 86),Z717,Z717⟩,⟨Z1508,(R Z5075 u86 86),Z1508,Z1508⟩,⟨(R u48 Z2359 48),(R (R Z5850 u106 106) u120 120),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3373,Z7037,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7075 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4322,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,Z7223,(R u1 Z200 1)⟩,⟨Z1025,(R (R Z4734 u76 76) u84 84),Z1025,Z1025⟩,⟨(R u116 Z1858 116),(R Z5245 u84 84),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),Z6416,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R Z379 u24 24),Z3879,Z7422,(R Z379 u24 24)⟩,⟨Z1293,(R (R Z4886 u106 106) u120 120),Z1293,Z1293⟩,⟨(R u48 Z2044 48),(R Z5385 u86 86),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3063 127),Z6735,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z589,Z4140,Z7692,Z589⟩,⟨Z1394,(R Z4989 u76 76),Z1394,Z1394⟩,⟨Z2246,(R Z5637 u106 106),Z2246,Z2246⟩,⟨(R u63 Z3236 63),Z6917,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7113,(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4388,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1712,(R Z5165 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3704,Z7248,Z261⟩,⟨Z1093,(R Z4761 u106 106),Z1093,Z1093⟩,⟨Z1911,(R Z5283 u84 84),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u54 54),Z6496,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,Z7482,(R u65 Z447 65)⟩,⟨Z1311,(R (R Z4923 u76 76) u84 84),Z1311,Z1311⟩,⟨(R Z2133 u106 106),Z5418,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 Z3106 116),Z6763,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z669,(R Z4196 u84 84),(R Z7748 u104 104),Z669⟩,⟨(R u96 Z1433 96),(R Z5034 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5765 u120 120),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6972,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7140,(R u65 Z71 65)⟩,⟨Z887,Z4448,Z887,Z887⟩,⟨Z1788,(R (R Z5196 u84 84) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6188,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3761,Z7279,(R Z296 u86 86)⟩,⟨(R u88 Z1161 88),(R Z4789 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1942,(R (R Z5310 u84 84) u120 120),Z1942,Z1942⟩,⟨Z2961,Z6572,Z2961,Z2961⟩⟩,⟨⟨Z483,(R (R Z4054 u76 76) u84 84),(R Z7613 u104 104),Z483⟩,⟨Z1329,(R (R Z4942 u76 76) u86 86),Z1329,Z1329⟩,⟨Z2150,(R Z5525 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3153 127),Z6828,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,(R (R Z4242 u84 84) u120 120),Z7808,Z704⟩,⟨Z1491,(R Z5059 u84 84),Z1491,Z1491⟩,⟨Z2342,(R Z5808 u120 120),Z2342,Z2342⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3585,Z7177,Z159⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨Z1820,(R Z5222 u84 84),Z1820,Z1820⟩,⟨Z2700,Z6272,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3847,Z7344,(R u79 Z340 79)⟩,⟨Z1265,(R Z4842 u106 106),Z1265,Z1265⟩,⟨(R Z2001 u47 47),(R (R Z5345 u86 86) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3013 u114 114),Z6656,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),Z7651,(R u79 Z551 79)⟩,⟨Z1362,(R Z4967 u76 76),Z1362,Z1362⟩,⟨(R Z2212 u47 47),(R Z5571 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3203 u54 54),Z6873,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z721,(R (R Z4285 u86 86) u106 106),Z721,Z721⟩,⟨Z1518,(R Z5080 u86 86),Z1518,Z1518⟩,⟨(R u48 Z2363 48),Z5868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3392,Z7042,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7096,(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4344 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5131 u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6052,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,Z7229,(R u65 Z225 65)⟩,⟨Z1048,(R Z4742 u76 76),Z1048,Z1048⟩,⟨Z1871,(R (R Z5255 u84 84) u120 120),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6432,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3884,Z7429,(R u88 Z393 88)⟩,⟨Z1297,(R (R Z4904 u76 76) u84 84),Z1297,Z1297⟩,⟨Z2049,(R Z5396 u86 86),Z2049,Z2049⟩,⟨Z3084,Z6742,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z621 15),Z4160,Z7708,(R u15 Z621 15)⟩,⟨Z1402,(R (R Z4999 u76 76) u120 120),Z1402,Z1402⟩,⟨Z2252,(R Z5665 u106 106),Z2252,Z2252⟩,⟨(R u63 Z3245 63),Z6936,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z7119,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4396 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1736,(R Z5172 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2533 113),Z6128,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z269,Z3719,Z7252,Z269⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4768 u84 84) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1922,(R Z5290 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z6512,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4016,Z7573,Z459⟩,⟨Z1317,(R (R Z4928 u76 76) u84 84),Z1317,Z1317⟩,⟨Z2138,(R Z5447 u106 106),Z2138,Z2138⟩,⟨(R u116 Z3112 116),Z6775,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z688,(R Z4204 u84 84),Z7754,Z688⟩,⟨Z1453,(R (R Z5040 u76 76) u106 106),Z1453,Z1453⟩,⟨Z2295,(R Z5773 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3269 63),Z6978,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z7152 u104 104),(R u65 Z115 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4502 u120 120),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1798,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1798,Z1798⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6204,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z300,Z3765,Z7289,Z300⟩,⟨(R Z1181 u95 95),(R (R Z4796 u86 86) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1957,(R Z5314 u86 86),Z1957,Z1957⟩,⟨Z2981,Z6588,Z2981,Z2981⟩⟩,⟨⟨Z502,(R Z4062 u76 76),Z7626,Z502⟩,⟨Z1333,(R (R Z4946 u76 76) u86 86),Z1333,Z1333⟩,⟨Z2154,Z5546,Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R Z4254 u86 86),(R Z7823 u104 104),Z708⟩,⟨(R Z1495 u95 95),(R Z5065 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2347,(R Z5822 u106 106),Z2347,Z2347⟩,⟨Z3335,Z7012,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z163,Z3593,Z7190,Z163⟩,⟨(R Z966 u84 84),(R Z4652 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,(R (R Z5228 u84 84) u106 106),Z1827,Z1827⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6300,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R Z7355 u104 104),(R u79 Z346 79)⟩,⟨Z1277,(R Z4861 u106 106),Z1277,Z1277⟩,⟨(R Z2024 u104 104),(R Z5354 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4114 u76 76),Z7662,(R Z562 u76 76)⟩,⟨Z1369,(R (R Z4972 u76 76) u106 106),Z1369,Z1369⟩,⟨Z2224,Z5580,Z2224,Z2224⟩,⟨(R u118 Z3212 118),(R Z6894 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4290 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1529 96),(R (R Z5085 u86 86) u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2367,Z5964,Z2367,Z2367⟩,⟨Z3397,Z7048,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,Z7058,(R u1 Z6 1)⟩,⟨(R u15 Z736 15),(R Z4306 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u96 Z1538 96),Z5105,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2384,Z5992,Z2384,Z2384⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3632,Z7197,(R (R Z188 u76 76) u84 84)⟩,⟨Z978,(R Z4672 u106 106),Z978,Z978⟩,⟨(R Z1843 u52 52),(R Z5234 u84 84),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2739 113),Z6328,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3868,(R Z7378 u104 104),Z366⟩,⟨Z1286,Z4870,Z1286,Z1286⟩,⟨(R u48 Z2032 48),(R Z5374 u86 86),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3049 127),Z6719,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,(R Z4126 u86 86),(R Z7672 u104 104),Z579⟩,⟨Z1382,(R Z4978 u76 76),Z1382,Z1382⟩,⟨Z2237,(R Z5595 u120 120),Z2237,Z2237⟩,⟨(R u118 Z3221 118),Z6907,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7106,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4360 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5157,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6072,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7234,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R Z4749 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1896,(R (R Z5274 u84 84) u120 120),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6460,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,Z7440,(R u1 Z415 1)⟩,⟨Z1302,(R (R Z4914 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2107,(R (R Z5402 u86 86) u106 106),Z2107,Z2107⟩,⟨(R Z3095 u52 52),Z6752,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4178 u120 120),Z7723,(R u79 Z647 79)⟩,⟨Z1410,(R (R Z5022 u76 76) u106 106),Z1410,Z1410⟩,⟨(R u48 Z2259 48),(R Z5692 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3251 127),Z6942,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7124,(R u65 Z64 65)⟩,⟨Z864,Z4414,Z864,Z864⟩,⟨(R Z1761 u114 114),Z5178,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z282,Z3738,Z7267,Z282⟩,⟨Z1145,(R Z4776 u84 84),Z1145,Z1145⟩,⟨Z1928,(R (R Z5297 u84 84) u106 106),Z1928,Z1928⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z470,Z4032,Z7584,Z470⟩,⟨Z1322,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1322,Z1322⟩,⟨Z2143,(R Z5489 u106 106),Z2143,Z2143⟩,⟨Z3120,Z6789,Z3120,Z3120⟩⟩,⟨⟨Z693,(R (R Z4226 u84 84) u106 106),Z7765,Z693⟩,⟨Z1471,(R Z5046 u76 76),Z1471,Z1471⟩,⟨(R Z2318 u47 47),(R Z5793 u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6985 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7159,(R u65 Z127 65)⟩,⟨Z925,(R Z4594 u106 106),Z925,Z925⟩,⟨Z1812,(R (R Z5207 u84 84) u86 86),Z1812,Z1812⟩,⟨(R u113 Z2636 113),Z6232,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,Z7332,(R u15 Z314 15)⟩,⟨Z1241,(R Z4819 u106 106),Z1241,Z1241⟩,⟨Z1968,(R Z5327 u86 86),Z1968,Z1968⟩,⟨Z2989,Z6616,Z2989,Z2989⟩⟩,⟨⟨(R Z510 u106 106),(R Z4072 u76 76),Z7642,(R Z510 u106 106)⟩,⟨Z1338,(R Z4952 u76 76),Z1338,Z1338⟩,⟨Z2189,(R Z5559 u106 106),Z2189,Z2189⟩,⟨Z3183,Z6847,Z3183,Z3183⟩⟩,⟨⟨Z714,(R Z4266 u86 86),Z7845,Z714⟩,⟨Z1505,(R Z5072 u84 84),Z1505,Z1505⟩,⟨(R u48 Z2352 48),(R Z5842 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7067,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4316,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1551 u86 86),Z5113,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6012,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3639,Z7216,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4724 u120 120),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1852 116),(R (R Z5240 u84 84) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 Z2787 118),Z6404,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R Z376 u24 24),Z3876,Z7411,(R Z376 u24 24)⟩,⟨Z1290,(R Z4880 u120 120),Z1290,Z1290⟩,⟨(R u48 Z2039 48),(R Z5382 u86 86),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3057 127),Z6727,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z586,Z4134,Z7684,Z586⟩,⟨(R Z1390 u95 95),(R Z4985 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2242,(R Z5632 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3232 63),Z6912,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7110,(R u1 Z36 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4372,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5162 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6088,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z247,Z3686,Z7243,Z247⟩,⟨Z1081,Z4754,Z1081,Z1081⟩,⟨Z1905,(R Z5279 u84 84),Z1905,Z1905⟩,⟨(R (R Z2880 u52 52) u54 54),Z6476,(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u86 86),(R Z7470 u104 104),(R u65 Z440 65)⟩,⟨Z1306,(R Z4919 u76 76),Z1306,Z1306⟩,⟨Z2128,(R Z5411 u86 86),Z2128,Z2128⟩,⟨Z3100,(R Z6757 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4190 u84 84) u86 86),(R Z7741 u104 104),(R u79 Z658 79)⟩,⟨(R u96 Z1421 96),(R (R Z5029 u76 76) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2266,(R Z5754 u106 106),Z2266,Z2266⟩,⟨(R u127 Z3257 127),Z6966,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7132,(R u65 Z68 65)⟩,⟨Z881,Z4440,Z881,Z881⟩,⟨Z1782,(R (R Z5193 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z6172,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z291,Z3758,(R Z7274 u104 104),Z291⟩,⟨(R u88 Z1156 88),(R Z4782 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1935,(R (R Z5304 u84 84) u120 120),Z1935,Z1935⟩,⟨(R u113 Z2955 113),Z6552,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,Z4048,Z7596,Z478⟩,⟨Z1326,(R (R Z4938 u76 76) u86 86),Z1326,Z1326⟩,⟨Z2147,(R Z5514 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3140 63),(R Z6822 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,(R Z4231 u84 84),(R Z7798 u104 104),Z697⟩,⟨Z1481,(R (R Z5055 u76 76) u120 120),Z1481,Z1481⟩,⟨Z2338,(R Z5800 u106 106),Z2338,Z2338⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z7169,Z139⟩,⟨Z941,(R Z4612 u120 120),Z941,Z941⟩,⟨Z1817,(R Z5216 u84 84),Z1817,Z1817⟩,⟨(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),Z6256,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,Z7338,(R u79 Z331 79)⟩,⟨Z1260,(R Z4831 u106 106),Z1260,Z1260⟩,⟨Z1977,(R (R Z5333 u86 86) u106 106),Z1977,Z1977⟩,⟨Z2998,(R Z6636 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z519 15),(R Z4092 u76 76),Z7646,(R u15 Z519 15)⟩,⟨Z1343,(R Z4960 u76 76),Z1343,Z1343⟩,⟨Z2203,(R Z5567 u106 106),Z2203,Z2203⟩,⟨Z3200,(R Z6865 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z718,(R Z4280 u86 86),Z718,Z718⟩,⟨Z1509,(R Z5076 u86 86),Z1509,Z1509⟩,⟨(R u48 Z2360 48),(R (R Z5851 u106 106) u120 120),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7078,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4338,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5121,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6036,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,Z7226,(R u1 Z201 1)⟩,⟨Z1031,(R (R Z4735 u76 76) u86 86),Z1031,Z1031⟩,⟨(R u116 Z1860 116),(R Z5246 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 (R (R Z2804 u86 86) u114 114) 118),Z6420,(R u118 (R (R Z2804 u86 86) u114 114) 118),(R u118 (R (R Z2804 u86 86) u114 114) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3880,Z7423,(R u88 Z382 88)⟩,⟨Z1294,(R Z4887 u106 106),Z1294,Z1294⟩,⟨(R u48 Z2045 48),(R (R Z5387 u86 86) u120 120),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3068,Z6736,Z3068,Z3068⟩⟩,⟨⟨Z590,Z4142,Z7693,Z590⟩,⟨Z1396,(R Z4990 u76 76),Z1396,Z1396⟩,⟨(R u48 Z2247 48),(R Z5640 u120 120),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3237 63),Z6921,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7114,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4390,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1733,Z5167,Z1733,Z1733⟩,⟨(R u113 Z2530 113),Z6112,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z262,Z3710,Z7249,Z262⟩,⟨(R Z1097 u24 24),(R Z4765 u120 120),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1918,(R (R Z5285 u84 84) u106 106),Z1918,Z1918⟩,⟨(R (R Z2884 u24 24) u52 52),Z6500,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7567,(R u65 Z449 65)⟩,⟨Z1314,(R (R Z4924 u76 76) u84 84),Z1314,Z1314⟩,⟨(R Z2134 u106 106),(R Z5424 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 Z3108 116),Z6767,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z671,(R Z4198 u84 84),(R Z7749 u104 104),Z671⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5036 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5768 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3265 63),Z6974,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z7144,(R u1 Z91 1)⟩,⟨Z888,(R Z4460 u120 120),Z888,Z888⟩,⟨Z1789,(R (R Z5198 u84 84) u86 86),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6192,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z297 u86 86),Z3762,Z7282,(R Z297 u86 86)⟩,⟨(R u88 Z1162 88),(R Z4790 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1950 u54 54),(R (R Z5311 u84 84) u120 120),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2965,(R Z6576 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z484,(R (R Z4056 u76 76) u84 84),(R Z7617 u104 104),Z484⟩,⟨Z1330,(R (R Z4943 u76 76) u86 86),Z1330,Z1330⟩,⟨Z2151,Z5530,Z2151,Z2151⟩,⟨(R u127 Z3154 127),(R Z6832 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,(R (R Z4244 u84 84) u120 120),Z7811,Z705⟩,⟨Z1492,(R Z5060 u84 84),Z1492,Z1492⟩,⟨Z2343,(R Z5817 u106 106),Z2343,Z2343⟩,⟨Z3325,(R Z7002 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3587,(R Z7181 u104 104),Z160⟩,⟨Z962,(R Z4638 u120 120),Z962,Z962⟩,⟨Z1822,(R Z5223 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2712 49),Z6276,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,(R Z7346 u104 104),(R u79 Z341 79)⟩,⟨Z1267,Z4848,Z1267,Z1267⟩,⟨(R Z2002 u47 47),(R Z5346 u86 86),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3015 u106 106) u114 114),Z6660,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),(R Z7653 u104 104),(R u79 Z555 79)⟩,⟨Z1363,(R Z4969 u76 76),Z1363,Z1363⟩,⟨(R Z2214 u47 47),(R Z5574 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u118 Z3208 118),Z6884,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z722,(R (R Z4286 u86 86) u106 106),Z722,Z722⟩,⟨Z1519,(R (R Z5081 u86 86) u106 106),Z1519,Z1519⟩,⟨(R u48 Z2364 48),Z5922,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,Z7043,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7097,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),Z4346,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5148,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6056,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,Z7230,(R u65 Z226 65)⟩,⟨Z1063,(R Z4743 u76 76),Z1063,Z1063⟩,⟨Z1873,(R Z5256 u84 84),Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6436,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3885,Z7430,(R u88 Z396 88)⟩,⟨Z1298,(R (R Z4905 u76 76) u86 86),Z1298,Z1298⟩,⟨(R u48 Z2050 48),(R (R Z5397 u86 86) u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3087,Z6744,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z622 15),(R Z4161 u106 106),(R Z7713 u104 104),(R u15 Z622 15)⟩,⟨Z1403,(R (R Z5014 u76 76) u106 106),Z1403,Z1403⟩,⟨(R u48 Z2253 48),(R Z5673 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6938,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7120,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4400,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1737,(R Z5173 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z270,Z3722,Z7253,Z270⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4770 u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1923,(R (R Z5292 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6516,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,Z4018,Z7574,Z460⟩,⟨Z1318,(R (R Z4929 u76 76) u84 84),Z1318,Z1318⟩,⟨Z2139,(R Z5466 u106 106),Z2139,Z2139⟩,⟨Z3113,Z6781,Z3113,Z3113⟩⟩,⟨⟨Z689,(R Z4206 u84 84),Z7755,Z689⟩,⟨Z1456,(R (R Z5041 u76 76) u106 106),Z1456,Z1456⟩,⟨Z2300,Z5777,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6981,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R Z7153 u104 104),(R u65 Z116 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4504 u120 120),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1799,(R (R Z5202 u84 84) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R Z6208 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,Z7296,(R u15 Z302 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4797 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u118 Z1958 118),(R Z5319 u86 86),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2984,Z6600,Z2984,Z2984⟩⟩,⟨⟨(R Z506 u76 76),(R Z4064 u76 76),Z7629,(R Z506 u76 76)⟩,⟨Z1334,(R (R Z4947 u76 76) u86 86),Z1334,Z1334⟩,⟨Z2155,(R Z5548 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z6841 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,(R Z4256 u86 86),(R Z7826 u104 104),Z709⟩,⟨(R Z1496 u95 95),(R (R Z5066 u84 84) u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2348,Z5831,Z2348,Z2348⟩,⟨Z3351,(R Z7016 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3594,Z7191,Z164⟩,⟨(R Z967 u84 84),(R Z4656 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R Z5229 u84 84),Z1829,Z1829⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6308,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z353,Z3861,Z7356,Z353⟩,⟨Z1280,Z4863,Z1280,Z1280⟩,⟨(R Z2025 u104 104),(R Z5355 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R Z4116 u76 76),Z7663,Z567⟩,⟨Z1370,(R Z4973 u76 76),Z1370,Z1370⟩,⟨Z2225,(R Z5584 u120 120),Z2225,Z2225⟩,⟨(R u118 Z3214 118),Z6896,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4294 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1530 96),(R Z5086 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2368,Z5968,Z2368,Z2368⟩,⟨Z3399,Z7049,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R Z7061 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z738 15),(R Z4308 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u96 Z1539 96),Z5106,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2394,Z5996,Z2394,Z2394⟩⟩,⟨⟨(R Z189 u76 76),Z3633,Z7198,(R Z189 u76 76)⟩,⟨Z984,(R Z4684 u120 120),Z984,Z984⟩,⟨Z1846,(R Z5235 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2743 113),Z6332,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z368,Z3873,(R Z7382 u104 104),Z368⟩,⟨Z1287,(R Z4873 u120 120),Z1287,Z1287⟩,⟨(R u48 Z2035 48),(R (R Z5375 u86 86) u106 106),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3050 127),Z6720,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z580,(R Z4128 u86 86),Z7674,Z580⟩,⟨Z1383,(R Z4982 u76 76),Z1383,Z1383⟩,⟨Z2238,(R Z5618 u106 106),Z2238,Z2238⟩,⟨Z3222,Z6909,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7107,(R u65 Z32 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4362,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6076 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,Z7237,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4750 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1899,(R Z5275 u84 84),Z1899,Z1899⟩,⟨(R u127 Z2850 127),Z6464,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3982 u84 84),Z7443,(R u1 Z426 1)⟩,⟨Z1303,(R Z4915 u76 76),Z1303,Z1303⟩,⟨Z2108,(R (R Z5405 u86 86) u120 120),Z2108,Z2108⟩,⟨(R Z3096 u52 52),Z6753,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4180 u120 120),Z7726,(R u79 Z648 79)⟩,⟨Z1414,(R Z5023 u76 76),Z1414,Z1414⟩,⟨(R u48 Z2260 48),Z5701,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3253 127),Z6945,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7127,(R u65 Z65 65)⟩,⟨Z875,Z4416,Z875,Z875⟩,⟨(R (R Z1762 u106 106) u114 114),Z5186,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2539 113),Z6152,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z284,Z3739,Z7268,Z284⟩,⟨(R Z1151 u24 24),(R (R Z4777 u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1929,(R Z5298 u84 84),Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R Z6541 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z471,(R Z4038 u120 120),Z7587,Z471⟩,⟨Z1323,(R (R Z4935 u76 76) u84 84),Z1323,Z1323⟩,⟨Z2144,(R (R Z5491 u106 106) u120 120),Z2144,Z2144⟩,⟨Z3124,(R Z6811 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z694,(R (R Z4228 u84 84) u106 106),(R Z7777 u104 104),Z694⟩,⟨Z1478,(R (R Z5048 u76 76) u120 120),Z1478,Z1478⟩,⟨(R Z2319 u47 47),(R Z5796 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z7162,(R u65 Z128 65)⟩,⟨Z926,(R Z4596 u106 106),Z926,Z926⟩,⟨Z1813,(R Z5208 u84 84),Z1813,Z1813⟩,⟨(R u116 Z2681 116),Z6244,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u15 Z317 15),Z3828,Z7333,(R u15 Z317 15)⟩,⟨Z1247,(R Z4823 u120 120),Z1247,Z1247⟩,⟨(R u118 Z1969 118),(R Z5330 u86 86),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2990,Z6628,Z2990,Z2990⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4074 u76 76),Z7643,(R (R Z511 u76 76) u106 106)⟩,⟨Z1339,(R Z4953 u76 76),Z1339,Z1339⟩,⟨Z2191,(R Z5563 u120 120),Z2191,Z2191⟩,⟨Z3196,(R Z6849 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z715,(R Z4274 u86 86),Z715,Z715⟩,⟨Z1506,(R Z5073 u86 86),Z1506,Z1506⟩,⟨Z2355,(R (R Z5844 u106 106) u120 120),Z2355,Z2355⟩,⟨Z3359,Z7027,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7070,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4318,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5114,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u112 112),Z6016,(R Z2398 u112 112),(R Z2398 u112 112)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3641,(R Z7220 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4728 u120 120),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1853,(R Z5241 u84 84),Z1853,Z1853⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u120 120),Z6408,(R (R u118 (R Z2800 u114 114) 118) u120 120),(R (R u118 (R Z2800 u114 114) 118) u120 120)⟩⟩,⟨⟨(R Z377 u24 24),Z3877,Z7412,(R Z377 u24 24)⟩,⟨Z1291,(R Z4883 u106 106),Z1291,Z1291⟩,⟨Z2040,(R (R Z5383 u86 86) u106 106),Z2040,Z2040⟩,⟨(R u127 Z3061 127),Z6731,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z587,Z4136,Z7689,Z587⟩,⟨(R Z1392 u95 95),(R Z4986 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2243 48),(R Z5633 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3233 63),Z6913,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7111 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4374,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6100,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z255,Z3697,Z7244,Z255⟩,⟨Z1082,Z4759,Z1082,Z1082⟩,⟨Z1906,(R Z5280 u84 84),Z1906,Z1906⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),Z6480,(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3994,(R Z7473 u104 104),(R u65 Z441 65)⟩,⟨Z1307,(R Z4920 u76 76),Z1307,Z1307⟩,⟨(R Z2130 u106 106),(R (R Z5415 u86 86) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,Z6759,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4192 u84 84) u86 86),Z7743,(R u79 Z659 79)⟩,⟨Z1424,(R Z5030 u76 76),Z1424,Z1424⟩,⟨Z2276,(R Z5758 u120 120),Z2276,Z2276⟩,⟨(R u127 Z3258 127),Z6970,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7133,(R u65 Z69 65)⟩,⟨Z885,(R Z4442 u106 106),Z885,Z885⟩,⟨Z1783,(R (R Z5194 u84 84) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6176,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3759,(R Z7277 u104 104),(R Z294 u86 86)⟩,⟨(R u88 Z1158 88),(R Z4785 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1937,(R Z5305 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2956 113),Z6556,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z480,(R Z4050 u76 76),Z7604,Z480⟩,⟨Z1327,(R (R Z4939 u76 76) u86 86),Z1327,Z1327⟩,⟨Z2148,Z5515,Z2148,Z2148⟩,⟨(R u127 Z3151 127),Z6824,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,(R Z4232 u84 84),(R Z7799 u104 104),Z702⟩,⟨Z1482,(R Z5056 u76 76),Z1482,Z1482⟩,⟨Z2339,(R Z5801 u106 106),Z2339,Z2339⟩,⟨Z3321,(R Z6994 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7173,Z141⟩,⟨Z943,(R Z4624 u106 106),Z943,Z943⟩,⟨Z1818,(R (R Z5219 u84 84) u120 120),Z1818,Z1818⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),Z6264,(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,Z7339,(R u79 Z334 79)⟩,⟨Z1262,(R Z4835 u120 120),Z1262,Z1262⟩,⟨Z1978,(R (R Z5337 u86 86) u120 120),Z1978,Z1978⟩,⟨Z3004,(R Z6640 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4094 u76 76) u106 106),Z7647,(R u15 Z531 15)⟩,⟨Z1355,(R Z4964 u76 76),Z1355,Z1355⟩,⟨(R Z2210 u47 47),(R (R Z5569 u106 106) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3201 u54 54),(R Z6868 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z719,(R Z4282 u86 86),Z719,Z719⟩,⟨Z1510,(R Z5078 u86 86),Z1510,Z1510⟩,⟨(R u48 Z2361 48),Z5856,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,Z7040,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7081,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4340,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5124 u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u48 Z2465 48),Z6040,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,Z7227,(R u1 Z213 1)⟩,⟨Z1032,(R Z4737 u76 76),Z1032,Z1032⟩,⟨(R u116 Z1864 116),(R (R Z5251 u84 84) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),(R Z6424 u104 104),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z3881,Z7424,(R u88 Z385 88)⟩,⟨Z1295,(R Z4888 u106 106),Z1295,Z1295⟩,⟨(R u48 Z2047 48),(R (R Z5390 u86 86) u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨Z591,Z4152,Z7696,Z591⟩,⟨Z1397,(R Z4993 u76 76),Z1397,Z1397⟩,⟨(R u48 Z2248 48),Z5642,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3238 63),(R Z6925 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7117,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4392,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1734,(R Z5169 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z263,Z3716,(R Z7250 u104 104),Z263⟩,⟨(R (R Z1098 u24 24) u54 54),Z4766,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1919,(R Z5286 u84 84),Z1919,Z1919⟩,⟨(R (R (R Z2885 u24 24) u52 52) u54 54),Z6504,(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R (R Z2885 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4004,(R Z7571 u104 104),(R u65 Z450 65)⟩,⟨Z1315,(R (R Z4925 u76 76) u84 84),Z1315,Z1315⟩,⟨Z2135,Z5429,Z2135,Z2135⟩,⟨Z3109,(R Z6772 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z676,(R Z4200 u84 84),(R Z7750 u104 104),Z676⟩,⟨Z1447,(R (R Z5037 u76 76) u106 106),Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5771 u106 106) u120 120),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3266 63),(R Z6975 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,Z7147,(R u1 Z92 1)⟩,⟨Z889,Z4468,Z889,Z889⟩,⟨Z1796,(R (R Z5199 u84 84) u86 86),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6196,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z298 u86 86),Z3763,Z7283,(R Z298 u86 86)⟩,⟨(R u88 Z1165 88),(R Z4791 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1955,(R Z5312 u84 84),Z1955,Z1955⟩,⟨Z2977,Z6580,Z2977,Z2977⟩⟩,⟨⟨Z485,(R (R Z4058 u76 76) u86 86),Z7622,Z485⟩,⟨Z1331,(R (R Z4944 u76 76) u86 86),Z1331,Z1331⟩,⟨Z2152,Z5543,Z2152,Z2152⟩,⟨(R u127 Z3162 127),Z6834,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R Z4246 u84 84),(R Z7818 u104 104),Z706⟩,⟨Z1493,(R Z5061 u84 84),Z1493,Z1493⟩,⟨Z2344,(R Z5818 u106 106),Z2344,Z2344⟩,⟨Z3326,(R Z7009 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3589,Z7183,Z161⟩,⟨(R Z964 u84 84),(R Z4640 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R Z5225 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2717 49),Z6280,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,Z7348,(R u79 Z343 79)⟩,⟨Z1268,Z4859,Z1268,Z1268⟩,⟨Z2015,(R (R Z5349 u86 86) u120 120),Z2015,Z2015⟩,⟨(R (R Z3016 u106 106) u114 114),Z6672,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4104 u76 76),Z7655,(R u79 Z556 79)⟩,⟨Z1364,(R Z4970 u76 76),Z1364,Z1364⟩,⟨Z2217,Z5575,Z2217,Z2217⟩,⟨Z3210,Z6889,Z3210,Z3210⟩⟩,⟨⟨Z723,(R (R Z4287 u86 86) u106 106),Z723,Z723⟩,⟨Z1520,(R Z5082 u86 86),Z1520,Z1520⟩,⟨Z2365,Z5938,Z2365,Z2365⟩,⟨Z3394,(R Z7046 u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7100 u104 104),(R u65 Z28 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4348,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5150 u106 106),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6060,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R Z7231 u104 104),(R u65 Z227 65)⟩,⟨Z1064,(R (R Z4744 u76 76) u106 106),Z1064,Z1064⟩,⟨Z1885,(R Z5269 u84 84),Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6448,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3886,Z7433,(R Z401 u104 104)⟩,⟨Z1299,(R Z4907 u76 76),Z1299,Z1299⟩,⟨Z2083,(R (R Z5398 u86 86) u106 106),Z2083,Z2083⟩,⟨(R Z3092 u52 52),Z6747,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4164 u106 106),(R Z7714 u104 104),(R u15 Z634 15)⟩,⟨Z1404,(R Z5015 u76 76),Z1404,Z1404⟩,⟨(R u48 Z2254 48),(R Z5687 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3248 127),(R Z6939 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R Z7121 u104 104),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4404,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1751,(R (R Z5175 u106 106) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2535 113),Z6136,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z272,Z3726,Z7256,Z272⟩,⟨Z1129,(R Z4771 u84 84),Z1129,Z1129⟩,⟨Z1924,(R (R Z5293 u84 84) u106 106),Z1924,Z1924⟩,⟨(R u49 Z2932 49),Z6520,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z462,Z4020,Z7577,Z462⟩,⟨Z1319,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1319,Z1319⟩,⟨Z2140,(R Z5474 u106 106),Z2140,Z2140⟩,⟨(R u116 Z3114 116),Z6782,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z690,(R Z4218 u84 84),Z7758,Z690⟩,⟨Z1465,(R Z5042 u76 76),Z1465,Z1465⟩,⟨Z2301,(R Z5789 u106 106),Z2301,Z2301⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6982,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,(R Z7154 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z915 u86 86) u114 114),Z4506,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1800,(R (R Z5203 u84 84) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z6212,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,Z7320,(R u15 Z305 15)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4813,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1959,(R (R Z5320 u86 86) u106 106),Z1959,Z1959⟩,⟨Z2986,(R Z6604 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4066 u76 76),(R Z7636 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1335,(R (R (R Z4949 u76 76) u86 86) u120 120),Z1335,Z1335⟩,⟨Z2156,Z5549,Z2156,Z2156⟩,⟨(R u127 Z3166 127),Z6842,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R Z4258 u86 86),Z7833,Z710⟩,⟨(R Z1497 u95 95),(R Z5068 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 Z2349 48),(R Z5838 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R Z7017 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3595,Z7192,Z165⟩,⟨Z969,(R (R Z4662 u106 106) u120 120),Z969,Z969⟩,⟨Z1831,(R Z5230 u84 84),Z1831,Z1831⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6312,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z354,Z3863,Z7357,Z354⟩,⟨Z1282,(R Z4865 u120 120),Z1282,Z1282⟩,⟨(R Z2027 u104 104),(R (R Z5356 u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z568,(R Z4120 u76 76),(R Z7667 u104 104),Z568⟩,⟨Z1371,(R Z4974 u76 76),Z1371,Z1371⟩,⟨Z2230,Z5586,Z2230,Z2230⟩,⟨(R u118 Z3217 118),Z6900,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4296 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1532,(R Z5087 u86 86),Z1532,Z1532⟩,⟨Z2373,Z5980,Z2373,Z2373⟩,⟨Z3412,Z7052,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z7062,(R u1 Z9 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4312 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u96 Z1542 96),(R Z5108 u106 106),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6004 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R Z190 u84 84),Z3635,Z7201,(R Z190 u84 84)⟩,⟨(R Z991 u24 24),Z4686,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u116 Z1847 116),(R Z5237 u84 84),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3874,Z7387,(R Z374 u24 24)⟩,⟨Z1288,(R Z4876 u106 106),Z1288,Z1288⟩,⟨Z2036,(R Z5376 u86 86),Z2036,Z2036⟩,⟨(R u127 Z3051 127),(R Z6724 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z581,Z4130,Z7677,Z581⟩,⟨(R Z1388 u95 95),(R Z4983 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2240,(R Z5625 u106 106),Z2240,Z2240⟩,⟨(R u118 Z3223 118),(R Z6910 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7108,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4366,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6080,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R Z7241 u104 104),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z4751 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1900,(R Z5277 u84 84),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R Z6468 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u84 84),(R Z7446 u104 104),(R u65 Z434 65)⟩,⟨Z1304,(R Z4916 u76 76),Z1304,Z1304⟩,⟨Z2121,(R Z5406 u86 86),Z2121,Z2121⟩,⟨(R Z3097 u52 52),Z6754,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),Z4182,(R Z7734 u104 104),(R u79 Z656 79)⟩,⟨(R Z1417 u32 32),(R (R Z5026 u76 76) u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u48 Z2261 48),(R Z5706 u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3254 127),Z6959,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R Z7130 u104 104),(R u65 Z66 65)⟩,⟨Z876,Z4420,Z876,Z876⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5190 u120 120),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6156,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨Z286,Z3745,(R Z7272 u104 104),Z286⟩,⟨(R Z1153 u24 24),(R Z4778 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,(R (R Z5300 u84 84) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R Z6544 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R Z4040 u120 120),(R Z7590 u104 104),Z472⟩,⟨Z1324,(R (R Z4936 u76 76) u84 84),Z1324,Z1324⟩,⟨Z2145,(R Z5492 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6817,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,(R Z4229 u84 84),(R Z7781 u104 104),Z695⟩,⟨Z1479,(R Z5050 u76 76),Z1479,Z1479⟩,⟨Z2326,(R Z5797 u106 106),Z2326,Z2326⟩,⟨Z3318,Z6988,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7163,(R u65 Z129 65)⟩,⟨Z938,Z4600,Z938,Z938⟩,⟨Z1814,(R Z5209 u84 84),Z1814,Z1814⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),Z6248,(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R Z7336 u104 104),(R u15 Z320 15)⟩,⟨Z1248,Z4824,Z1248,Z1248⟩,⟨(R u118 Z1970 118),(R Z5331 u86 86),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2991,(R Z6632 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z512,(R Z4076 u76 76),Z7644,Z512⟩,⟨Z1340,(R Z4957 u76 76),Z1340,Z1340⟩,⟨Z2197,Z5564,Z2197,Z2197⟩,⟨(R Z3198 u54 54),Z6851,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z716,(R Z4276 u86 86),Z716,Z716⟩,⟨Z1507,(R Z5074 u86 86),Z1507,Z1507⟩,⟨Z2358,(R Z5846 u106 106),Z2358,Z2358⟩,⟨Z3372,Z7030,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7071,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4320,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5118,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z194,Z3642,Z7222,Z194⟩,⟨Z1023,(R Z4733 u76 76),Z1023,Z1023⟩,⟨(R u116 Z1854 116),(R (R Z5244 u84 84) u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),Z6412,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R Z378 u24 24),Z3878,(R Z7416 u104 104),(R Z378 u24 24)⟩,⟨Z1292,(R Z4884 u106 106),Z1292,Z1292⟩,⟨(R u48 Z2041 48),(R Z5384 u86 86),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3062 127),Z6733,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z588,Z4138,(R Z7690 u104 104),Z588⟩,⟨(R Z1393 u95 95),(R (R Z4988 u76 76) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2245,(R (R Z5635 u106 106) u120 120),Z2245,Z2245⟩,⟨(R u63 Z3234 63),Z6916,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7112,(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4386,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6104,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z259,Z3703,Z7247,Z259⟩,⟨Z1084,Z4760,Z1084,Z1084⟩,⟨Z1907,(R (R Z5282 u84 84) u120 120),Z1907,Z1907⟩,⟨(R (R (R Z2882 u24 24) u52 52) u54 54),Z6492,(R (R (R Z2882 u24 24) u52 52) u54 54),(R (R (R Z2882 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z3996,Z7479,(R u65 Z446 65)⟩,⟨Z1308,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1308,Z1308⟩,⟨(R Z2131 u106 106),(R (R Z5416 u86 86) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3105 116),Z6760,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4194 u84 84),Z7744,(R u79 Z660 79)⟩,⟨(R u96 Z1427 96),(R (R Z5033 u76 76) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5761 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z6971,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z7136,(R u65 Z70 65)⟩,⟨Z886,(R Z4444 u106 106),Z886,Z886⟩,⟨Z1786,(R (R Z5195 u84 84) u86 86),Z1786,Z1786⟩,⟨Z2594,Z6184,Z2594,Z2594⟩⟩,⟨⟨Z295,Z3760,Z7278,Z295⟩,⟨(R u88 Z1159 88),(R Z4786 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1939,(R Z5306 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2958 113),Z6568,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z482,(R Z4052 u76 76),Z7611,Z482⟩,⟨Z1328,(R (R Z4940 u76 76) u86 86),Z1328,Z1328⟩,⟨Z2149,(R Z5518 u120 120),Z2149,Z2149⟩,⟨(R u127 Z3152 127),Z6825,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R Z4236 u84 84),Z7803,Z703⟩,⟨Z1490,(R (R Z5057 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2340,Z5802,Z2340,Z2340⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3582,Z7176,Z158⟩,⟨Z960,Z4628,Z960,Z960⟩,⟨Z1819,(R Z5220 u84 84),Z1819,Z1819⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),(R Z6268 u104 104),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3842,Z7342,(R u79 Z335 79)⟩,⟨Z1264,Z4836,Z1264,Z1264⟩,⟨Z1990,(R Z5338 u86 86),Z1990,Z1990⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6652 u104 104),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4096 u76 76) u106 106),Z7648,(R u79 Z550 79)⟩,⟨Z1356,(R Z4966 u76 76),Z1356,Z1356⟩,⟨(R Z2211 u47 47),(R Z5570 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3202 u54 54),Z6870,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z720,(R Z4284 u86 86),Z720,Z720⟩,⟨Z1517,(R Z5079 u86 86),Z1517,Z1517⟩,⟨(R u48 Z2362 48),(R Z5867 u120 120),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,Z7041,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z7095,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4342 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5129,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u48 Z2471 48),Z6044,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,Z7228,(R u65 Z221 65)⟩,⟨Z1046,(R Z4738 u76 76),Z1046,Z1046⟩,⟨(R Z1866 u104 104),(R Z5252 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z3883,(R Z7427 u104 104),(R u88 Z391 88)⟩,⟨Z1296,Z4897,Z1296,Z1296⟩,⟨(R u48 Z2048 48),(R (R Z5394 u86 86) u120 120),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,Z6738,Z3075,Z3075⟩⟩,⟨⟨Z618,Z4154,Z7707,Z618⟩,⟨Z1398,(R (R Z4995 u76 76) u106 106),Z1398,Z1398⟩,⟨(R u48 Z2249 48),(R Z5650 u120 120),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3241 63),Z6934,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7118,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4394 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1735,Z5170,Z1735,Z1735⟩,⟨(R u113 Z2532 113),Z6124,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z267,Z3718,Z7251,Z267⟩,⟨(R (R Z1099 u24 24) u54 54),Z4767,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1920,(R (R Z5289 u84 84) u120 120),Z1920,Z1920⟩,⟨Z2912,(R Z6508 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4012,Z7572,(R u65 Z452 65)⟩,⟨Z1316,(R (R Z4927 u76 76) u84 84),Z1316,Z1316⟩,⟨Z2137,Z5441,Z2137,Z2137⟩,⟨(R u116 Z3111 116),Z6774,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z684,(R Z4202 u84 84),(R Z7753 u104 104),Z684⟩,⟨Z1452,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1452,Z1452⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5772 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6977,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,Z7151,(R u1 Z104 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z4478,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1797,(R (R Z5200 u84 84) u86 86),Z1797,Z1797⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6200,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z299 u86 86),Z3764,Z7286,(R Z299 u86 86)⟩,⟨Z1171,(R (R Z4792 u86 86) u106 106),Z1171,Z1171⟩,⟨(R u118 Z1956 118),(R Z5313 u86 86),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2978,Z6584,Z2978,Z2978⟩⟩,⟨⟨Z491,(R (R Z4060 u76 76) u86 86),Z7623,Z491⟩,⟨Z1332,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1332,Z1332⟩,⟨Z2153,(R Z5544 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z6835,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,(R Z4252 u84 84),(R Z7819 u104 104),Z707⟩,⟨(R Z1494 u95 95),(R Z5064 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2345,(R (R Z5820 u106 106) u120 120),Z2345,Z2345⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z162,Z3591,Z7184,Z162⟩,⟨(R Z965 u84 84),Z4648,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1825,(R Z5227 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,Z7349,(R u79 Z344 79)⟩,⟨Z1274,Z4860,Z1274,Z1274⟩,⟨Z2019,(R Z5350 u86 86),Z2019,Z2019⟩,⟨(R (R Z3017 u106 106) u114 114),Z6676,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4112 u76 76) u120 120),(R Z7660 u104 104),(R u79 Z557 79)⟩,⟨Z1366,(R Z4971 u76 76),Z1366,Z1366⟩,⟨Z2219,Z5579,Z2219,Z2219⟩,⟨(R u118 Z3211 118),Z6890,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4288 u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1527 96),(R Z5083 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2366,Z5960,Z2366,Z2366⟩,⟨Z3395,Z7047,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7101,(R u65 Z29 65)⟩,⟨Z758,Z4350,Z758,Z758⟩,⟨Z1659,Z5152,Z1659,Z1659⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6064,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7232,(R u65 Z232 65)⟩,⟨Z1065,(R Z4745 u76 76),Z1065,Z1065⟩,⟨Z1886,(R (R Z5270 u84 84) u106 106),Z1886,Z1886⟩,⟨(R u127 Z2846 127),Z6452,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3915,(R Z7437 u104 104),Z406⟩,⟨Z1300,(R Z4908 u76 76),Z1300,Z1300⟩,⟨Z2084,(R (R (R Z5400 u86 86) u106 106) u120 120),Z2084,Z2084⟩,⟨(R Z3093 u52 52),Z6749,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R Z7717 u104 104),(R u79 Z645 79)⟩,⟨Z1408,(R Z5019 u76 76),Z1408,Z1408⟩,⟨(R u48 Z2255 48),(R Z5688 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3249 127),Z6940,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7122,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4410 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5176 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,Z3733,(R Z7258 u104 104),Z275⟩,⟨Z1141,(R Z4774 u84 84),Z1141,Z1141⟩,⟨Z1925,(R (R (R Z5295 u84 84) u106 106) u120 120),Z1925,Z1925⟩,⟨(R u113 Z2940 113),Z6532,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z463,(R Z4024 u106 106),(R Z7581 u104 104),Z463⟩,⟨Z1320,(R (R Z4931 u76 76) u84 84),Z1320,Z1320⟩,⟨Z2141,(R Z5481 u106 106),Z2141,Z2141⟩,⟨(R u116 Z3115 116),(R Z6786 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z691,(R Z4222 u84 84),Z7759,Z691⟩,⟨Z1468,(R (R Z5044 u76 76) u120 120),Z1468,Z1468⟩,⟨Z2303,Z5790,Z2303,Z2303⟩,⟨(R u127 Z3291 127),Z6983,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R Z7157 u104 104),(R u65 Z118 65)⟩,⟨Z917,Z4560,Z917,Z917⟩,⟨Z1808,(R (R (R Z5205 u84 84) u86 86) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6216,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7321,(R u15 Z308 15)⟩,⟨Z1235,Z4816,Z1235,Z1235⟩,⟨(R u118 Z1960 118),(R (R Z5324 u86 86) u120 120),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2987,Z6608,Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4068 u76 76),Z7638,(R (R Z508 u76 76) u106 106)⟩,⟨Z1336,(R (R Z4950 u76 76) u86 86),Z1336,Z1336⟩,⟨Z2159,(R Z5552 u106 106),Z2159,Z2159⟩,⟨Z3175,Z6843,Z3175,Z3175⟩⟩,⟨⟨Z711,(R Z4260 u86 86),Z7836,Z711⟩,⟨(R Z1499 u95 95),(R (R Z5070 u84 84) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2350 48),(R (R Z5840 u106 106) u120 120),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3353,(R Z7018 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3613,(R Z7195 u104 104),Z174⟩,⟨Z972,(R (R Z4664 u106 106) u120 120),Z972,Z972⟩,⟨Z1833,(R (R Z5232 u84 84) u120 120),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6320,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z357,Z3864,Z7361,Z357⟩,⟨Z1283,Z4868,Z1283,Z1283⟩,⟨(R Z2028 u104 104),(R (R Z5360 u86 86) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z6714,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z569,(R Z4122 u84 84),(R Z7668 u104 104),Z569⟩,⟨Z1375,(R (R Z4976 u76 76) u120 120),Z1375,Z1375⟩,⟨Z2231,(R Z5591 u106 106),Z2231,Z2231⟩,⟨(R u118 Z3218 118),Z6901,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4302 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1533,Z5093,Z1533,Z1533⟩,⟨Z2382,Z5984,Z2382,Z2382⟩,⟨Z3413,Z7056,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36414 ok36414)
